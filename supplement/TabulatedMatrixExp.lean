import CenteredMatrixExp

namespace Chua.DyadicMatrixExp

/-- A materialized endpoint matrix. Matrix operations reuse the stored entries. -/
abbrev EndpointTable (n : ℕ) := Vector (Vector Interval n) n

def tabulate {n : ℕ} (B : IntervalMatrix (Fin n)) : EndpointTable n :=
  Vector.ofFn (fun i : Fin n => Vector.ofFn (B i))

def matrixOfTable {n : ℕ} (rows : EndpointTable n) : IntervalMatrix (Fin n) :=
  fun i j => (rows[i.val]'i.isLt)[j.val]'j.isLt

@[simp] theorem matrix_of_table_tabulate {n : ℕ} (B : IntervalMatrix (Fin n)) :
    matrixOfTable (tabulate B) = B := by
  funext i j
  simp [tabulate, matrixOfTable]

def tabulatedTaylorLoop {n : ℕ} (B : EndpointTable n) :
    ℕ → EndpointTable n × EndpointTable n
  | 0 => (tabulate matrixOne, tabulate matrixOne)
  | d + 1 =>
    let prev := tabulatedTaylorLoop B d
    let term := tabulate (matrixDivNat (matrixMul (matrixOfTable prev.2) (matrixOfTable B)) (d + 1))
    (tabulate (matrixAdd (matrixOfTable prev.1) (matrixOfTable term)), term)

theorem tabulated_taylor_loop_eq {n : ℕ} (B : EndpointTable n) (d : ℕ) :
    matrixOfTable (tabulatedTaylorLoop B d).1 = (taylorLoop (matrixOfTable B) d).1 ∧
    matrixOfTable (tabulatedTaylorLoop B d).2 = (taylorLoop (matrixOfTable B) d).2 := by
  induction d with
  | zero => simp [tabulatedTaylorLoop, taylorLoop]
  | succ d ih => simp [tabulatedTaylorLoop, taylorLoop, ih.1, ih.2]

def tabulatedSquareLoop {n : ℕ} (B : EndpointTable n) : ℕ → EndpointTable n
  | 0 => B
  | s + 1 =>
    let prev := matrixOfTable (tabulatedSquareLoop B s)
    tabulate (matrixMul prev prev)

@[simp] theorem tabulated_square_loop_eq {n : ℕ} (B : EndpointTable n) (s : ℕ) :
    matrixOfTable (tabulatedSquareLoop B s) = squareLoop (matrixOfTable B) s := by
  induction s with
  | zero => rfl
  | succ s ih => simp [tabulatedSquareLoop, squareLoop, ih]

def tabulatedExpSeriesBox {n : ℕ} (B : IntervalMatrix (Fin n)) (s d : ℕ) :
    IntervalMatrix (Fin n) :=
  let scaled := tabulate (scaleLoop B s)
  let taylor := matrixOfTable (tabulatedTaylorLoop scaled d).1
  let padded := tabulate (matrixPad taylor (tailUnits (d + 1)))
  matrixOfTable (tabulatedSquareLoop padded s)

@[simp] theorem tabulated_exp_series_eq {n : ℕ} (B : IntervalMatrix (Fin n)) (s d : ℕ) :
    tabulatedExpSeriesBox B s d = expSeriesBox B s d := by
  simp [tabulatedExpSeriesBox, expSeriesBox, (tabulated_taylor_loop_eq _ d).1]

def tabulatedCenteredExpBox {n : ℕ} (B : IntervalMatrix (Fin n)) (I : Interval) (s₀ s₁ d : ℕ) :
    IntervalMatrix (Fin n) :=
  let base := tabulatedExpSeriesBox (matrixScale B (centerBox I)) s₀ d
  if I.1 = I.2 then base else
    matrixMul base (tabulatedExpSeriesBox (matrixScale B (offsetBox I)) s₁ d)

theorem tabulated_centered_exp_eq {n : ℕ} (B : IntervalMatrix (Fin n)) (I : Interval) (s₀ s₁ d : ℕ) :
    tabulatedCenteredExpBox B I s₀ s₁ d = centeredExpBox B I s₀ s₁ d := by
  simp [tabulatedCenteredExpBox, centeredExpBox]

#print axioms tabulated_centered_exp_eq

end Chua.DyadicMatrixExp
