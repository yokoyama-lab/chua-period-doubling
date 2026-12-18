import TabulatedMatrixExp

open Chua.DyadicMatrixExp

private def parseInts (line : String) : IO (Array Int) :=
  (line.splitOn " ").toArray.mapM fun field =>
    match field.toInt? with
    | some value => pure value
    | none => throw (IO.userError s!"invalid integer: {field}")

private def replay (row : Array Int) : IO Unit := do
  let n := row[0]!.toNat
  let degree := row[1]!.toNat
  let s₀ := row[2]!.toNat
  let s₁ := row[3]!.toNat
  unless 0 < n && row.size == 6 + 2 * n * n do
    throw (IO.userError "invalid matrix case dimensions")
  let time := (row[4]!, row[5]!)
  let B : IntervalMatrix (Fin n) := fun i j =>
    let k := 6 + 2 * (i.val * n + j.val)
    (row[k]!, row[k + 1]!)
  let C := tabulatedCenteredExpBox B time s₀ s₁ degree
  let endpoints := (List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap fun j =>
      let entry := C i j
      [toString entry.1, toString entry.2]
  IO.println (String.intercalate " " endpoints)

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected one matrix-case file")
  for line in (← IO.FS.readFile file).splitOn "\n" do
    unless line.isEmpty do replay (← parseInts line)
