import ScaledMatrixExp

open scoped BigOperators Matrix.Norms.Operator

namespace Chua.DyadicMatrixExp

open Chua.Dyadic Chua.MatrixExpBounds NormedSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def matrixScale (B : IntervalMatrix ι) (I : Interval) : IntervalMatrix ι :=
  fun i j => intervalMul (B i j) I

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem contains_matrix_scale {B : IntervalMatrix ι} {M : Matrix ι ι ℝ}
    (hB : ContainsMatrix B M) {I : Interval} {t : ℝ} (hI : Contains I t) :
    ContainsMatrix (matrixScale B I) (t • M) := by
  intro i j
  simpa [matrixScale, Matrix.smul_apply, smul_eq_mul, mul_comm] using contains_mul (hB i j) hI

def centerUnits (I : Interval) : ℤ := (I.1 + I.2) / 2

def centerBox (I : Interval) : Interval := (centerUnits I, centerUnits I)

def offsetBox (I : Interval) : Interval := (I.1 - centerUnits I, I.2 - centerUnits I)

theorem contains_offset {I : Interval} {t : ℝ} (hI : Contains I t) :
    Contains (offsetBox I) (t - (centerUnits I : ℝ) / scale) := by
  unfold Contains offsetBox
  push_cast
  simp only [sub_div]
  exact ⟨sub_le_sub_right hI.1 _, sub_le_sub_right hI.2 _⟩

theorem eq_center_of_point {I : Interval} {t : ℝ} (hI : Contains I t)
    (hpoint : I.1 = I.2) : t = (centerUnits I : ℝ) / scale := by
  have hC : centerUnits I = I.1 := by
    unfold centerUnits
    omega
  rw [hC]
  exact le_antisymm (hpoint ▸ hI.2) hI.1

def expSeriesBox (B : IntervalMatrix ι) (s d : ℕ) : IntervalMatrix ι :=
  squareLoop (matrixPad (taylorLoop (scaleLoop B s) d).1 (tailUnits (d + 1))) s

def RowsSufficientlySmall (B : IntervalMatrix ι) : Prop :=
  ∀ i, (∑ j, intervalAbsBound (B i j)) ≤ scale / 2

/-- The model for `dyadic.matrix_exp` takes the two scaling loop counts as witnesses. -/
def centeredExpBox (B : IntervalMatrix ι) (I : Interval) (s₀ s₁ d : ℕ) : IntervalMatrix ι :=
  let base := expSeriesBox (matrixScale B (centerBox I)) s₀ d
  if I.1 = I.2 then base else
    matrixMul base (expSeriesBox (matrixScale B (offsetBox I)) s₁ d)

/-- A centered interval computation encloses the exponential at every admissible time.
The row checks are the two stopping tests made by the interval exponential routine. -/
theorem contains_centered_exp {B : IntervalMatrix ι} {M : Matrix ι ι ℝ}
    (hB : ContainsMatrix B M) {I : Interval} {t : ℝ} (hI : Contains I t)
    (s₀ s₁ d : ℕ)
    (h₀ : RowsSufficientlySmall (scaleLoop (matrixScale B (centerBox I)) s₀))
    (h₁ : I.1 ≠ I.2 → RowsSufficientlySmall (scaleLoop (matrixScale B (offsetBox I)) s₁)) :
    ContainsMatrix (centeredExpBox B I s₀ s₁ d) (exp (t • M)) := by
  have hCenter : Contains (centerBox I) ((centerUnits I : ℝ) / scale) := ⟨le_rfl, le_rfl⟩
  have hBase := contains_exp_series (contains_matrix_scale hB hCenter) s₀ d h₀
  by_cases h : I.1 = I.2
  · rw [centeredExpBox, if_pos h, eq_center_of_point hI h]
    exact hBase
  · let c : ℝ := (centerUnits I : ℝ) / scale
    have hSplit : exp (t • M) = exp (c • M) * exp ((t - c) • M) := exp_center M t c
    rw [centeredExpBox, if_neg h, hSplit]
    have hOff := contains_exp_series (contains_matrix_scale hB (contains_offset hI)) s₁ d (h₁ h)
    exact contains_matrix_mul hBase hOff

#print axioms contains_centered_exp

end Chua.DyadicMatrixExp
