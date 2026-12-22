(* Runs one part of a check generated from Checks.thy. Settings come from the environment:
   QS_NAME (the check), QS_FILE (one key per line, two for pairs, in hexadecimal),
   QS_PARTS and QS_PART. Only this glue and run.sh are not proven: they pass the name, the
   part and the list through unchanged. *)
fun env k = case OS.Process.getEnv k of SOME v => v | NONE => raise Fail ("missing " ^ k);
fun num k = valOf (IntInf.fromString (env k));
(* Reads one key per line, or two separated by a space; builds no intermediate lists of words. *)
fun hexs ss = case StringCvt.scanString (IntInf.scan StringCvt.HEX) (Substring.string ss) of
    SOME n => n | NONE => raise Fail ("bad key " ^ Substring.string ss);
fun rows file =
  let val ins = TextIO.openIn file
      fun loop ones twos = case TextIO.inputLine ins of
          NONE => (rev ones, rev twos)
        | SOME l =>
            let val ss = Substring.dropr Char.isSpace (Substring.full l)
                val (a, b) = Substring.splitl (not o Char.isSpace) ss
            in if Substring.isEmpty ss then loop ones twos
               else if Substring.isEmpty b then loop (hexs a :: ones) twos
               else loop ones ((hexs a, hexs (Substring.dropl Char.isSpace b)) :: twos)
            end
  in loop [] [] before TextIO.closeIn ins end;
val (ones, twos) = rows (env "QS_FILE");
val _ = if not (null ones) andalso not (null twos) then raise Fail "mixed lines" else ();
val t0 = Time.now ();
val ok = if null twos then Checks.check1 (env "QS_NAME") (num "QS_PARTS") (num "QS_PART") ones
         else Checks.check2 (env "QS_NAME") (num "QS_PARTS") (num "QS_PART") twos;
val ms = Time.toMilliseconds (Time.- (Time.now (), t0));
val _ = print ((if ok then "ACCEPTED " else "REJECTED ") ^ env "QS_NAME" ^ " part " ^ env "QS_PART" ^ ": "
               ^ Int.toString (length ones + length twos) ^ " states, " ^ LargeInt.toString ms ^ " ms\n");
val _ = OS.Process.exit (if ok then OS.Process.success else OS.Process.failure);
