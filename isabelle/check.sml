(* Runs the checker generated from PageClasses.thy on a list of packed class states.
   Settings come from the environment: PC_PODS PC_SLOTS PC_PAGES PC_WIPE PC_SCRUB PC_ALL PC_FILE.
   Only this glue is not proven: it passes the settings and the list through unchanged. *)
fun env k = case OS.Process.getEnv k of SOME v => v | NONE => raise Fail ("missing " ^ k);
fun num k = valOf (IntInf.fromString (env k));
fun flag k = env k = "1";
fun readInts file =
  let val ins = TextIO.openIn file
      fun loop acc = case TextIO.inputLine ins of
          NONE => rev acc
        | SOME l => (case IntInf.fromString l of SOME n => loop (n :: acc) | NONE => loop acc)
  in loop [] before TextIO.closeIn ins end;
(* PC_SYM=1: the list is reduced by symmetry. *)
val sym = OS.Process.getEnv "PC_SYM" = SOME "1";
val xs = readInts (env "PC_FILE");
val t0 = Time.now ();
val ok = (if sym then PageClasses.check_sym_packed else PageClasses.check_packed) (num "PC_PODS") (num "PC_SLOTS") (num "PC_PAGES")
           (flag "PC_WIPE") (flag "PC_SCRUB") (flag "PC_ALL") xs;
val ms = Time.toMilliseconds (Time.- (Time.now (), t0));
val _ = print ((if ok then "ACCEPTED" else "REJECTED") ^ " " ^ Int.toString (length xs) ^ " states in "
               ^ LargeInt.toString ms ^ " ms\n");
val _ = OS.Process.exit (if ok then OS.Process.success else OS.Process.failure);
