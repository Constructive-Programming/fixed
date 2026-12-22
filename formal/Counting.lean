import Fixed.Counting.Parse
import Fixed.Counting.Check

/-- Checks the counted code in the files named. -/
def main (args : List String) : IO UInt32 := do
  let mut bad := 0
  let mut fns := 0
  let mut programs := 0
  for path in args do
    match Fixed.Counting.Parse.read (← IO.FS.readFile path) with
    | .error e => IO.eprintln s!"{path}: {e}"; return 2
    | .ok ps =>
      for p in ps do
        programs := programs + 1
        fns := fns + p.fns.length
        for e in Fixed.Counting.program p do
          bad := bad + 1
          println! "{p.name}: {e}"
  println! "{programs} programs, {fns} functions, {bad} problems"
  return if bad = 0 then 0 else 1
