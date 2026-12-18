import DyadicShooting
import Mathlib.Analysis.SpecialFunctions.Exponential

open scoped BigOperators Matrix.Norms.Operator NNReal

namespace Chua.DyadicMatrixExp

open Chua.Dyadic NormedSpace

/-- The derivative of the branch endpoint with respect to its duration. -/
theorem hasDerivAt_branch_endpoint (M : Matrix (Fin 4) (Fin 4) ℝ)
    (v : Fin 4 → ℝ) (t : ℝ) (j : Fin 4) :
    HasDerivAt (fun u : ℝ => ((exp (u • M)).mulVec v) j)
      ((M.mulVec ((exp (t • M)).mulVec v)) j) t := by
  let endpoint : Matrix (Fin 4) (Fin 4) ℝ →L[ℝ] (Fin 4 → ℝ) :=
    ((Matrix.mulVecBilin ℝ ℝ).flip v).mkContinuous ‖v‖ (fun A => by
      change ‖A.mulVec v‖ ≤ ‖v‖ * ‖A‖
      rw [mul_comm]
      exact Matrix.linfty_opNorm_mulVec A v)
  let L : Matrix (Fin 4) (Fin 4) ℝ →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp endpoint
  have hexp := hasDerivAt_exp_smul_const' M t
  have h := (L.hasFDerivAt.comp t hexp.hasFDerivAt).hasDerivAt
  rw [Matrix.mulVec_mulVec]
  change HasDerivAt (fun u : ℝ => L (exp (u • M))) (L (M * exp (t • M))) t
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h
  convert! h using 1

/-- Time column of a branch's matching equations. For `E = exp (t • M)`,
the derivative with respect to duration uses the first three entries of `M * E * current`. -/
theorem contains_speed_column {B E : IntervalMatrix (Fin 4)}
    {M T : Matrix (Fin 4) (Fin 4) ℝ} {V : Fin 4 → Interval} {v : Fin 4 → ℝ}
    (hB : ContainsMatrix B M) (hE : ContainsMatrix E T) (hV : ContainsVector V v) :
    ContainsVector (fun i => intervalDot (B i) (fun j => intervalDot (E j) V))
      (M.mulVec (T.mulVec v)) :=
  contains_preconditioned hB (contains_preconditioned hE hV)

def jacobianErrorBox {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P B : IntervalMatrix ι) : IntervalMatrix ι := fun i j =>
  intervalAdd (matrixOne i j) (intervalNeg (intervalDot (P i) (fun k => B k j)))

theorem contains_jacobian_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P B : IntervalMatrix ι} {R J : Matrix ι ι ℝ}
    (hP : ContainsMatrix P R) (hB : ContainsMatrix B J) :
    ContainsMatrix (jacobianErrorBox P B) (1 - R * J) := by
  intro i j
  change Contains (jacobianErrorBox P B i j) ((1 : Matrix ι ι ℝ) i j - (R * J) i j)
  rw [sub_eq_add_neg, Matrix.mul_apply]
  exact contains_add (contains_matrix_one i j) (contains_neg (contains_dot (hP i) (fun k => hB k j)))

theorem norm_le_of_interval_rows {ι : Type*} [Fintype ι] {B : IntervalMatrix ι}
    {M : Matrix ι ι ℝ} (hB : ContainsMatrix B M) {D : ℤ} (hD : 0 ≤ D)
    (hrows : ∀ i, (∑ j, intervalAbsBound (B i j)) ≤ D) : ‖M‖ ≤ (D : ℝ) / scale := by
  have hs : 0 ≤ (scale : ℝ) := by norm_num [scale]
  have hD' : 0 ≤ (D : ℝ) / scale := div_nonneg (by exact_mod_cast hD) hs
  have hentry (i j : ι) : ‖M i j‖ ≤ (intervalAbsBound (B i j) : ℝ) / scale := by
    have hnonneg : 0 ≤ intervalAbsBound (B i j) :=
      (abs_nonneg (B i j).1).trans (le_max_left _ _)
    have h := norm_le_of_interval_endpoints (ι := Unit)
      (W := fun _ => B i j) (w := fun _ => M i j) (fun _ => hB i j) hnonneg (fun _ => le_rfl)
    exact (norm_le_pi_norm _ ()).trans h
  have h : (Finset.univ : Finset ι).sup (fun i => ∑ j : ι, ‖M i j‖₊)
      ≤ (⟨(D : ℝ) / scale, hD'⟩ : ℝ≥0) := by
    apply Finset.sup_le
    intro i _
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_sum]
    refine (Finset.sum_le_sum fun j _ => hentry i j).trans ?_
    rw [← Finset.sum_div, ← Int.cast_sum]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hrows i) hs
  rw [Matrix.linfty_opNorm_def]
  exact NNReal.coe_le_coe.mpr h

theorem nnnorm_le_of_interval_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : IntervalMatrix ι} {L : (ι → ℝ) →L[ℝ] (ι → ℝ)}
    (hB : ContainsMatrix B (LinearMap.toMatrix' L.toLinearMap)) {D : ℤ} (hD : 0 ≤ D)
    (hrows : ∀ i, (∑ j, intervalAbsBound (B i j)) ≤ D) (K : ℝ≥0)
    (hK : (D : ℝ) / scale ≤ K) : ‖L‖₊ ≤ K := by
  have h := (norm_le_of_interval_rows hB hD hrows).trans hK
  rw [Matrix.linfty_opNorm_toMatrix] at h
  exact h

#print axioms contains_speed_column
#print axioms hasDerivAt_branch_endpoint
#print axioms contains_jacobian_error
#print axioms nnnorm_le_of_interval_rows

end Chua.DyadicMatrixExp
