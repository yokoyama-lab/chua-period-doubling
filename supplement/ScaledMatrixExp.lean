import DyadicMatrixExp

open scoped BigOperators Matrix.Norms.Operator

namespace Chua.DyadicMatrixExp

open Chua.Dyadic Chua.MatrixExpBounds NormedSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def intervalAbsBound (I : Interval) : ℤ := max |I.1| |I.2|

private theorem norm_le_absBound {I : Interval} {x : ℝ} (hx : Contains I x) :
    ‖x‖ ≤ (intervalAbsBound I : ℝ) / scale := by
  have hs : 0 ≤ (scale : ℝ) := by norm_num [scale]
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · rw [← neg_div]
    refine (div_le_div_of_nonneg_right ?_ hs).trans hx.1
    have h : -intervalAbsBound I ≤ I.1 :=
      (neg_le_neg (le_max_left |I.1| |I.2|)).trans (neg_abs_le I.1)
    exact_mod_cast h
  · refine hx.2.trans (div_le_div_of_nonneg_right ?_ hs)
    exact_mod_cast (le_abs_self I.2).trans (le_max_right |I.1| |I.2|)

omit [Nonempty ι] in
/-- The integer stopping test in `dyadic.exp_series` controls the true matrix norm. -/
theorem norm_le_half_of_rows {B : IntervalMatrix ι} {M : Matrix ι ι ℝ}
    (hB : ContainsMatrix B M) (hrows : ∀ i, (∑ j, intervalAbsBound (B i j)) ≤ scale / 2) :
    ‖M‖ ≤ 1 / 2 := by
  have hs : 0 < (scale : ℝ) := by norm_num [scale]
  have hr i : (∑ j, ‖M i j‖) ≤ 1 / 2 := by
    calc
      _ ≤ ∑ j, (intervalAbsBound (B i j) : ℝ) / scale :=
        Finset.sum_le_sum (fun j _ => norm_le_absBound (hB i j))
      _ = ((∑ j, intervalAbsBound (B i j) : ℤ) : ℝ) / scale := by
        simp only [Int.cast_sum, Finset.sum_div]
      _ ≤ 1 / 2 := by
        apply (div_le_iff₀ hs).2
        exact (Int.cast_le.mpr (hrows i)).trans (by norm_num [scale])
  rw [Matrix.linfty_opNorm_def]
  have h : (Finset.univ : Finset ι).sup (fun i => ∑ j : ι, ‖M i j‖₊)
      ≤ (⟨(1 : ℝ) / 2, by norm_num⟩ : NNReal) := by
    apply Finset.sup_le
    intro i _
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_sum]
    exact hr i
  exact NNReal.coe_le_coe.mpr h

def scaleLoop (B : IntervalMatrix ι) : ℕ → IntervalMatrix ι
  | 0 => B
  | k + 1 => matrixDivNat (scaleLoop B k) 2

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem contains_scale_loop {B : IntervalMatrix ι} {M : Matrix ι ι ℝ}
    (hB : ContainsMatrix B M) (s : ℕ) :
    ContainsMatrix (scaleLoop B s) ((((2 ^ s : ℕ) : ℝ)⁻¹) • M) := by
  induction s with
  | zero => simpa [scaleLoop] using hB
  | succ s ih =>
    have h := contains_matrix_div_nat ih (d := 2) (by decide)
    simpa [scaleLoop, smul_smul, pow_succ, mul_inv_rev] using h

def squareLoop (B : IntervalMatrix ι) : ℕ → IntervalMatrix ι
  | 0 => B
  | k + 1 => matrixMul (squareLoop B k) (squareLoop B k)

omit [Nonempty ι] in
theorem contains_square_loop {B : IntervalMatrix ι} {M : Matrix ι ι ℝ}
    (hB : ContainsMatrix B M) (s : ℕ) :
    ContainsMatrix (squareLoop B s) (M ^ (2 ^ s)) := by
  induction s with
  | zero => simpa [squareLoop] using hB
  | succ s ih =>
    rw [squareLoop, pow_succ (2 : ℕ), pow_mul, pow_two]
    exact contains_matrix_mul ih ih

/-- Given the number of halvings and a successful row test, the loop encloses the
matrix exponential, including interval Taylor terms, tail padding and squaring. -/
theorem contains_exp_series {B : IntervalMatrix ι} {M : Matrix ι ι ℝ}
    (hB : ContainsMatrix B M) (s d : ℕ)
    (hrows : ∀ i, (∑ j, intervalAbsBound (scaleLoop B s i j)) ≤ scale / 2) :
    ContainsMatrix (squareLoop (matrixPad (taylorLoop (scaleLoop B s) d).1 (tailUnits (d + 1))) s)
      (exp M) := by
  have hS := contains_scale_loop hB s
  have hE := contains_exp_scaled hS (norm_le_half_of_rows hS hrows) d
  have hpow : exp M = (exp ((((2 ^ s : ℕ) : ℝ)⁻¹) • M)) ^ (2 ^ s) :=
    exp_scale_pow M s
  rw [hpow]
  exact contains_square_loop hE s

#print axioms norm_le_half_of_rows
#print axioms contains_exp_series

end Chua.DyadicMatrixExp
