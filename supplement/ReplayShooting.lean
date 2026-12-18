import DyadicShooting

open Chua.DyadicMatrixExp

private def parseInts (line : String) : IO (Array Int) :=
  (line.splitOn " ").toArray.mapM fun field =>
    match field.toInt? with
    | some value => pure value
    | none => throw (IO.userError s!"invalid integer: {field}")

private def endpoint (row : Array Int) (k : Nat) : Interval := (row[k]!, row[k + 1]!)

private def replaySegment (row : Array Int) : IO (Array Interval) := do
  unless row.size == 61 do throw (IO.userError "invalid segment row length")
  let degree := row[0]!.toNat
  let s₀ := row[1]!.toNat
  let s₁ := row[2]!.toNat
  let I := endpoint row 3
  let B : IntervalMatrix (Fin 4) := fun i j => endpoint row (5 + 2 * (4 * i.val + j.val))
  let current : Fin 4 → Interval := fun i => endpoint row (37 + 2 * i.val)
  let next : Fin 4 → Interval := fun i => endpoint row (45 + 2 * i.val)
  let guard : Fin 4 → Interval := fun i => endpoint row (53 + 2 * i.val)
  let transition := tabulatedCenteredExpBox B I s₀ s₁ degree
  return (List.finRange 4).toArray.map (segmentResidualBox transition current next guard)

private def printEndpoints (values : Array Interval) : IO Unit :=
  IO.println <| String.intercalate " " <| values.toList.flatMap fun r =>
    [toString r.1, toString r.2]

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected one shooting-case file")
  let rows ← ((← IO.FS.readFile file).splitOn "\n").filter (! ·.isEmpty) |>.mapM parseInts
  let inverse :: segments := rows | throw (IO.userError "shooting case is empty")
  let residual ← segments.foldlM (fun result row => do pure (result ++ (← replaySegment row))) #[]
  let n := residual.size
  unless 0 < n && inverse.size == 2 * n * n do
    throw (IO.userError "invalid preconditioner dimensions")
  let preconditioned := (List.finRange n).toArray.map fun i =>
    intervalDot (fun j : Fin n => endpoint inverse (2 * (i.val * n + j.val)))
      (fun j : Fin n => residual[j.val]!)
  printEndpoints residual
  printEndpoints preconditioned
  IO.println <| preconditioned.foldl (fun bound row => max bound (intervalAbsBound row)) 0
