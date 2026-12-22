(* Testing the port only: prints the successors of each key in QS_FILE as Vmid.thy computes them. *)
fun hex s = valOf (StringCvt.scanString (IntInf.scan StringCvt.HEX) s);
fun tohex n = IntInf.fmt StringCvt.HEX n;
val ins = TextIO.openIn (valOf (OS.Process.getEnv "QS_FILE"));
fun loop () = case TextIO.inputLine ins of NONE => () | SOME l =>
  (case String.tokens Char.isSpace l of [] => () | (w :: _) =>
     print (String.concatWith " " (w :: map tohex (Checks.succ_keys (hex w))) ^ "\n"); loop ());
val _ = loop ();
