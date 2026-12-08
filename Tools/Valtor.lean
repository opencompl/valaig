module

import Valaig.External.Btor2
import Valaig.External.Btor2.Writer

open Valaig

public def main (args : List String) : IO Unit := do
  match args with
  | [fn] =>
    let file ← IO.FS.Handle.mk fn .read
    let contents ← file.readBinToEnd
    match Btor2.parse contents with
    | .error msg => IO.eprintln s!"Error: {msg}"
    | .ok b => b.write (←IO.getStdout)
  | _ => IO.eprintln "Error: Expected exactly one filename argument"
