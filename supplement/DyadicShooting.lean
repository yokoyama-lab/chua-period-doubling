import Shooting
import TabulatedMatrixExp

open scoped BigOperators Matrix.Norms.Operator NNReal

namespace Chua.DyadicMatrixExp

open Chua.Dyadic Function Metric NormedSpace

def ContainsVector {ι : Type*} (V : ι → Interval) (v : ι → ℝ) : Prop :=
  ∀ i, Contains (V i) (v i)

def intervalNeg (I : Interval) : Interval := (-I.2, -I.1)

theorem contains_neg {I : Interval} {x : ℝ} (h : Contains I x) :
    Contains (intervalNeg I) (-x) := by
  unfold Contains intervalNeg
  push_cast
  rw [neg_div, neg_div]
  exact ⟨neg_le_neg h.2, neg_le_neg h.1⟩

def intervalDot {ι : Type*} [Fintype ι] (A B : ι → Interval) : Interval :=
  (∑ k, (intervalMul (A k) (B k)).1, ∑ k, (intervalMul (A k) (B k)).2)

theorem contains_dot {ι : Type*} [Fintype ι] {A B : ι → Interval} {a b : ι → ℝ}
    (hA : ContainsVector A a) (hB : ContainsVector B b) :
    Contains (intervalDot A B) (∑ k, a k * b k) := by
  unfold Contains intervalDot
  push_cast
  simp only [Finset.sum_div]
  exact ⟨Finset.sum_le_sum (fun k _ => (contains_mul (hA k) (hB k)).1),
    Finset.sum_le_sum (fun k _ => (contains_mul (hA k) (hB k)).2)⟩

/-- The first three coordinates match the projected flow to the next state.
The final coordinate evaluates the terminal guard at the next homogeneous state. -/
noncomputable def segmentResidual (M : Matrix (Fin 4) (Fin 4) ℝ) (t : ℝ)
    (current next guard : Fin 4 → ℝ) (j : Fin 4) : ℝ :=
  if j.val < 3 then (∑ k, exp (t • M) j k * current k) - next j
  else ∑ k, guard k * next k

def segmentResidualBox (transition : IntervalMatrix (Fin 4))
    (current next guard : Fin 4 → Interval) (j : Fin 4) : Interval :=
  if j.val < 3 then intervalAdd (intervalDot (transition j) current) (intervalNeg (next j))
  else intervalDot guard next

/-- A fixed branch's three matching equations and one guard equation are enclosed
by the same operations used in the finite shooting replay. -/
theorem contains_segment_residual {B : IntervalMatrix (Fin 4)}
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hB : ContainsMatrix B M)
    {I : Interval} {t : ℝ} (hI : Contains I t) (s₀ s₁ d : ℕ)
    (h₀ : RowsSufficientlySmall (scaleLoop (matrixScale B (centerBox I)) s₀))
    (h₁ : I.1 ≠ I.2 → RowsSufficientlySmall (scaleLoop (matrixScale B (offsetBox I)) s₁))
    {currentBox nextBox guardBox : Fin 4 → Interval} {current next guard : Fin 4 → ℝ}
    (hcurrent : ContainsVector currentBox current) (hnext : ContainsVector nextBox next)
    (hguard : ContainsVector guardBox guard) :
    ContainsVector (segmentResidualBox (tabulatedCenteredExpBox B I s₀ s₁ d)
      currentBox nextBox guardBox) (segmentResidual M t current next guard) := by
  have hExp := contains_centered_exp hB hI s₀ s₁ d h₀ h₁
  rw [← tabulated_centered_exp_eq] at hExp
  intro j
  by_cases hj : j.val < 3
  · simp only [segmentResidualBox, segmentResidual, if_pos hj, sub_eq_add_neg]
    exact contains_add (contains_dot (hExp j) hcurrent) (contains_neg (hnext j))
  · simp only [segmentResidualBox, segmentResidual, if_neg hj]
    exact contains_dot hguard hnext

theorem contains_preconditioned {ι : Type*} [Fintype ι]
    {P : IntervalMatrix ι} {R : Matrix ι ι ℝ} (hP : ContainsMatrix P R)
    {F : ι → Interval} {f : ι → ℝ} (hF : ContainsVector F f) :
    ContainsVector (fun i => intervalDot (P i) F) (R.mulVec f) := by
  intro i
  simpa only [Matrix.mulVec, dotProduct] using contains_dot (hP i) hF

theorem norm_le_of_interval_endpoints {ι : Type*} [Fintype ι] {W : ι → Interval}
    {w : ι → ℝ} (hW : ContainsVector W w) {D : ℤ} (hD : 0 ≤ D)
    (hbound : ∀ i, intervalAbsBound (W i) ≤ D) : ‖w‖ ≤ (D : ℝ) / scale := by
  have hs : 0 ≤ (scale : ℝ) := by norm_num [scale]
  rw [pi_norm_le_iff_of_nonneg (div_nonneg (by exact_mod_cast hD) hs)]
  intro i
  rw [Real.norm_eq_abs, abs_le, ← neg_div]
  constructor
  · have hlow : -D ≤ (W i).1 :=
      (neg_le_neg ((le_max_left _ _).trans (hbound i))).trans (neg_abs_le _)
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hlow) hs).trans (hW i).1
  · have hhigh : (W i).2 ≤ D := (le_abs_self _).trans ((le_max_right _ _).trans (hbound i))
    exact (hW i).2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hhigh) hs)

/-- The fixed-center defect can be supplied in integer endpoint units to the
shooting theorem. The derivative bound is still a hypothesis. -/
theorem exists_unique_shooting_zero_of_interval_defect {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → ι → ℝ) (f' : (ι → ℝ) → (ι → ℝ) →L[ℝ] (ι → ℝ))
    (R : (ι → ℝ) →L[ℝ] (ι → ℝ)) (center : ι → ℝ)
    {radius : ℝ} (hradius : 0 ≤ radius) {K : ℝ≥0} (hK : K < 1)
    (hf : ∀ x ∈ closedBall center radius, HasFDerivAt f (f' x) x)
    (hbound : ∀ x ∈ closedBall center radius,
      ‖ContinuousLinearMap.id ℝ (ι → ℝ) - R.comp (f' x)‖₊ ≤ K)
    {W : ι → Interval} (hW : ContainsVector W (R (f center)))
    {D : ℤ} (hD : 0 ≤ D) (hrows : ∀ i, intervalAbsBound (W i) ≤ D)
    (hcheck : (D : ℝ) / scale + (K : ℝ) * radius ≤ radius) :
    ∃! x, x ∈ closedBall center radius ∧ f x = 0 := by
  have hnorm := lt_of_le_of_lt (hbound center (mem_closedBall_self hradius)) hK
  have hR := Chua.preconditioner_injective_of_norm R (f' center) (by exact_mod_cast hnorm)
  exact Chua.exists_unique_shooting_zero_of_fderiv f f' R hR center hradius hK hf hbound
    ((add_le_add (norm_le_of_interval_endpoints hW hD hrows) le_rfl).trans hcheck)

#print axioms contains_segment_residual
#print axioms contains_preconditioned
#print axioms exists_unique_shooting_zero_of_interval_defect

end Chua.DyadicMatrixExp
