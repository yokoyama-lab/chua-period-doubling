import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
An analytic bound for the scaling-and-squaring implementation in `dyadic.py`.
The degree-`d` polynomial has `d + 1` terms; the first omitted index is `d + 1`.
-/

open scoped BigOperators
open NormedSpace

namespace Chua.MatrixExpBounds

noncomputable def taylor {A : Type*} [Ring A] [Module ℝ A]
    (x : A) (m : ℕ) : A :=
  ∑ k ∈ Finset.range m, ((k.factorial : ℝ)⁻¹) • x ^ k

private theorem term_bound {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormOneClass A] (x : A) (r : ℝ) (hx : ‖x‖ ≤ r) (hr : r ≤ 1 / 2)
    (m i : ℕ) :
    ‖(((m+i).factorial : ℝ)⁻¹) • x ^ (m+i)‖ ≤
      r ^ m / (m.factorial : ℝ) * (1 / 2 : ℝ) ^ i := by
  have h0 : 0 ≤ r := (norm_nonneg x).trans hx
  have hfac : (m.factorial : ℝ) ≤ ((m+i).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_add_right m i)
  have hpos : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (((m+i).factorial : ℝ)⁻¹))]
  rw [mul_comm, ← div_eq_mul_inv]
  calc
    _ ≤ r ^ (m+i) / ((m+i).factorial : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hx _)
    _ ≤ r ^ (m+i) / (m.factorial : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hpos hfac
    _ = (r ^ m / (m.factorial : ℝ)) * r ^ i := by rw [pow_add, mul_div_right_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hr _) (by positivity)

/-- Remainder bound for the first omitted index `m`, when the norm bound is at most `1/2`. -/
theorem norm_exp_sub_taylor_le {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormOneClass A] [CompleteSpace A] (x : A) (r : ℝ) (m : ℕ)
    (hx : ‖x‖ ≤ r) (hr : r ≤ 1 / 2) :
    ‖exp x - taylor x m‖ ≤ 2 * r ^ m / (m.factorial : ℝ) := by
  let f : ℕ → A := fun k => ((k.factorial : ℝ)⁻¹) • x ^ k
  have hf : Summable f := NormedSpace.expSeries_summable' (𝕂 := ℝ) x
  have hf_norm : Summable (fun i : ℕ => ‖f (i + m)‖) :=
    (summable_nat_add_iff m).2 (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) x)
  have hgeo : HasSum (fun i : ℕ => (1 / 2 : ℝ) ^ i) 2 := by
    have h : ((1 : ℝ) - 1 / 2)⁻¹ = 2 := by norm_num
    have hf' := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    rwa [h] at hf'
  have hmajor := hgeo.mul_left (r ^ m / (m.factorial : ℝ))
  have hsplit : exp x - taylor x m = ∑' i : ℕ, f (i + m) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    change (∑' i, f i) - (∑ k ∈ Finset.range m, f k) = _
    rw [← hf.sum_add_tsum_nat_add m, add_sub_cancel_left]
  rw [hsplit]
  calc
    _ ≤ ∑' i : ℕ, ‖f (i + m)‖ := norm_tsum_le_tsum_norm hf_norm
    _ ≤ ∑' i : ℕ, (r ^ m / (m.factorial : ℝ)) * (1 / 2 : ℝ) ^ i :=
      hf_norm.tsum_le_tsum
        (fun i => by simpa [f, Nat.add_comm] using term_bound x r hx hr m i)
        hmajor.summable
    _ = 2 * r ^ m / (m.factorial : ℝ) := by rw [hmajor.tsum_eq]; ring


/-- Undo division by `2^s` with `s` squarings. -/
theorem exp_scale_pow {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAlgebra ℚ A] [CompleteSpace A] (x : A) (s : ℕ) :
    exp x = (exp ((((2 ^ s : ℕ) : ℝ)⁻¹) • x)) ^ (2 ^ s) := by
  have h : (2 ^ s : ℕ) • ((((2 ^ s : ℕ) : ℝ)⁻¹) • x) = x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  rw [← NormedSpace.exp_nsmul, h]

/-- Split time into a center and an offset, as in `dyadic.matrix_exp`. -/
theorem exp_center {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAlgebra ℚ A] [CompleteSpace A] (x : A) (t c : ℝ) :
    exp (t • x) = exp (c • x) * exp ((t - c) • x) := by
  have hs : c + (t - c) = t := by ring
  rw [← NormedSpace.exp_add_of_commute (((Commute.refl x).smul_left c).smul_right (t-c)),
    ← add_smul, hs]

section Matrix

open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Nonempty ι] in
private theorem abs_entry_le_norm (M : Matrix ι ι ℝ) (i j : ι) : |M i j| ≤ ‖M‖ := by
  have h₁ : ‖M i j‖₊ ≤ ∑ k : ι, ‖M i k‖₊ := by
    exact Finset.single_le_sum (f := fun k : ι => ‖M i k‖₊) (fun _ _ => zero_le) (Finset.mem_univ j)
  have h₂ : (∑ k : ι, ‖M i k‖₊) ≤ (Finset.univ : Finset ι).sup (fun a => ∑ k : ι, ‖M a k‖₊) :=
    Finset.le_sup (f := fun a : ι => ∑ k : ι, ‖M a k‖₊) (Finset.mem_univ i)
  rw [Matrix.linfty_opNorm_def, ← Real.norm_eq_abs]
  exact_mod_cast h₁.trans h₂

/-- The remainder bound for each entry of a real matrix in maximum absolute row-sum norm. -/
theorem abs_exp_sub_taylor_entry_le (M : Matrix ι ι ℝ) (r : ℝ) (m : ℕ)
    (hM : ‖M‖ ≤ r) (hr : r ≤ 1 / 2) (i j : ι) :
    |exp M i j - taylor M m i j| ≤ 2 * r ^ m / (m.factorial : ℝ) := by
  letI : NormOneClass (Matrix ι ι ℝ) := ⟨by
    change ‖Matrix.diagonal (fun _ : ι => (1 : ℝ))‖ = _
    simp⟩
  exact (abs_entry_le_norm (exp M - taylor M m) i j).trans
    (norm_exp_sub_taylor_le M r m hM hr)

end Matrix

#print axioms norm_exp_sub_taylor_le
#print axioms exp_scale_pow
#print axioms exp_center
#print axioms abs_exp_sub_taylor_entry_le

end Chua.MatrixExpBounds
