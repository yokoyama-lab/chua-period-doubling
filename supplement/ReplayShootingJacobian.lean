import DyadicShootingJacobian

open Chua.Dyadic Chua.DyadicMatrixExp

private def parseInts (line : String) : IO (Array Int) :=
  (line.splitOn " ").toArray.mapM fun field =>
    match field.toInt? with
    | some value => pure value
    | none => throw (IO.userError s!"invalid integer: {field}")

private def endpoint (row : Array Int) (k : Nat) : Interval := (row[k]!, row[k + 1]!)

private structure Segment where
  transition : EndpointTable 4
  speed : Vector Interval 4
  guard : Vector Interval 4
  deriving Inhabited

private def replaySegment (row : Array Int) : IO Segment := do
  unless row.size == 61 do throw (IO.userError "invalid segment row length")
  let I := endpoint row 3
  let B : IntervalMatrix (Fin 4) := fun i j => endpoint row (5 + 2 * (4 * i.val + j.val))
  let current : Fin 4 → Interval := fun i => endpoint row (37 + 2 * i.val)
  let guard : Fin 4 → Interval := fun i => endpoint row (53 + 2 * i.val)
  let transition := tabulate (tabulatedCenteredExpBox B I row[1]!.toNat row[2]!.toNat row[0]!.toNat)
  let endState := Vector.ofFn fun j : Fin 4 => intervalDot (matrixOfTable transition j) current
  let speed := Vector.ofFn fun j : Fin 4 => intervalDot (B j) (fun k : Fin 4 => endState[k.val]'k.isLt)
  return ⟨transition, speed, Vector.ofFn guard⟩

private def zero : Interval := (0, 0)

private def jacobian (segments : Array Segment) (i j : Nat) : Interval := Id.run do
  let current := i / 4
  let next := (current + 1) % segments.size
  let row : Fin 4 := ⟨i % 4, Nat.mod_lt _ (by decide)⟩
  let col : Fin 4 := ⟨j % 4, Nat.mod_lt _ (by decide)⟩
  let segment := segments[current]!
  if row.val < 3 then
    if j / 4 == current then
      if col.val == 3 then return segment.speed[row.val]'row.isLt
      return matrixOfTable segment.transition row col
    if j / 4 == next && row == col then return (-scale, -scale)
  else if j / 4 == next && col.val < 3 then
    return segment.guard[col.val]'col.isLt
  return zero

private def printEndpoints (entries : List Interval) : IO Unit :=
  IO.println <| String.intercalate " " <| entries.flatMap fun r => [toString r.1, toString r.2]

private def decodeSegment (row : Array Int) : IO Segment := do
  unless row.size == 48 do throw (IO.userError "invalid enclosed segment row length")
  return ⟨tabulate (fun i j => endpoint row (2 * (4 * i.val + j.val))),
    Vector.ofFn (fun i => endpoint row (32 + 2 * i.val)),
    Vector.ofFn (fun i => endpoint row (40 + 2 * i.val))⟩

def main (args : List String) : IO Unit := do
  let [mode, file] := args | throw (IO.userError "expected a mode and an input file")
  let rows ← ((← IO.FS.readFile file).splitOn "\n").filter (! ·.isEmpty) |>.mapM parseInts
  if mode == "segments" then
    for input in rows do
      let segment ← replaySegment input
      printEndpoints (segment.transition.toList.flatMap Vector.toList ++
        segment.speed.toList ++ segment.guard.toList)
    return ()
  unless mode == "jacobian" do throw (IO.userError s!"invalid mode: {mode}")
  let inverse :: inputs := rows | throw (IO.userError "shooting case is empty")
  let segments ← inputs.toArray.mapM decodeSegment
  let n := 4 * segments.size
  unless 1 < segments.size && inverse.size == 2 * n * n do
    throw (IO.userError "invalid preconditioner dimensions")
  let jac : EndpointTable n := tabulate fun i j => jacobian segments i.val j.val
  let R : IntervalMatrix (Fin n) := fun i j => endpoint inverse (2 * (i.val * n + j.val))
  let error := tabulate (jacobianErrorBox R (matrixOfTable jac))
  let contraction := error.toArray.foldl (fun bound row =>
    max bound (row.toArray.foldl (fun sum r => sum + intervalAbsBound r) 0)) 0
  printEndpoints (jac.toList.flatMap Vector.toList)
  printEndpoints (error.toList.flatMap Vector.toList)
  IO.println contraction
