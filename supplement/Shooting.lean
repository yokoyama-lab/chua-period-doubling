import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.MetricSpace.Contracting

namespace Chua

open Set Metric Function
open scoped NNReal

/-- A preconditioned shooting residual has a unique zero in a closed ball
    if the proposed iteration contracts and the defect fits in the ball. -/
theorem exists_unique_shooting_zero
    {E F : Type*} [NormedAddCommGroup E] [CompleteSpace E] [Zero F]
    (f : E → F) (precondition : F → E)
    (hzero : ∀ w, precondition w = 0 ↔ w = 0)
    (center : E) {radius : ℝ} (hradius : 0 ≤ radius)
    {K : ℝ≥0} (hK : K < 1)
    (hLip : LipschitzOnWith K (fun x => x - precondition (f x)) (closedBall center radius))
    (hdefect : ‖precondition (f center)‖ + (K : ℝ) * radius ≤ radius) :
    ∃! x, x ∈ closedBall center radius ∧ f x = 0 := by
  let G : E → E := fun x => x - precondition (f x)
  have hc : center ∈ closedBall center radius := mem_closedBall_self hradius
  have hGc : dist (G center) center = ‖precondition (f center)‖ := by
    rw [dist_eq_norm]
    change ‖center - precondition (f center) - center‖ = _
    rw [sub_sub_cancel_left, norm_neg]
  have hdist := lipschitzOnWith_iff_dist_le_mul.mp hLip
  have hmaps : MapsTo G (closedBall center radius) (closedBall center radius) := by
    intro x hx
    apply mem_closedBall.mpr
    calc
      dist (G x) center ≤ dist (G x) (G center) + dist (G center) center :=
        dist_triangle _ _ _
      _ ≤ (K : ℝ) * radius + ‖precondition (f center)‖ := by
        rw [hGc]
        exact add_le_add ((hdist x hx center hc).trans
          (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) K.coe_nonneg)) le_rfl
      _ ≤ radius := by simpa [add_comm] using hdefect
  have hcontract : ContractingWith K (hmaps.restrict G _ _) :=
    ⟨hK, hLip.mapsToRestrict hmaps⟩
  have hfixed (x : E) : IsFixedPt G x ↔ f x = 0 := by
    change x - precondition (f x) = x ↔ _
    rw [sub_eq_self, hzero]
  obtain ⟨x, hx, hfx, -⟩ :=
    ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hmaps hcontract
      hc (edist_ne_top _ _)
  refine ⟨x, ⟨hx, (hfixed x).mp hfx⟩, ?_⟩
  intro y hy
  have hx' : IsFixedPt (hmaps.restrict G _ _) ⟨x, hx⟩ := Subtype.ext hfx
  have hy' : IsFixedPt (hmaps.restrict G _ _) ⟨y, hy.1⟩ :=
    Subtype.ext ((hfixed y).mpr hy.2)
  exact congrArg Subtype.val (hcontract.fixedPoint_unique' hy' hx')

/-- The norm bounds checked for the shooting equations furnish the Lipschitz
    bound on the whole ball via the mean-value inequality. -/
theorem exists_unique_shooting_zero_of_fderiv
    {E F : Type*} [NormedAddCommGroup E] [CompleteSpace E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (f' : E → E →L[ℝ] F) (R : F →L[ℝ] E) (hR : Injective R)
    (center : E) {radius : ℝ} (hradius : 0 ≤ radius) {K : ℝ≥0} (hK : K < 1)
    (hf : ∀ x ∈ closedBall center radius, HasFDerivAt f (f' x) x)
    (hbound : ∀ x ∈ closedBall center radius,
      ‖ContinuousLinearMap.id ℝ E - R.comp (f' x)‖₊ ≤ K)
    (hdefect : ‖R (f center)‖ + (K : ℝ) * radius ≤ radius) :
    ∃! x, x ∈ closedBall center radius ∧ f x = 0 := by
  apply exists_unique_shooting_zero f R _ center hradius hK _ hdefect
  · intro w
    constructor
    · intro hw
      exact hR (hw.trans R.map_zero.symm)
    · rintro rfl
      exact R.map_zero
  · apply (convex_closedBall center radius).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fun x => ContinuousLinearMap.id ℝ E - R.comp (f' x)) _ hbound
    intro x hx
    exact ((hasFDerivAt_id x).sub (R.hasFDerivAt.comp x (hf x hx))).hasFDerivWithinAt

#print axioms exists_unique_shooting_zero_of_fderiv

/-- A strict defect bound for a square derivative also certifies the
injectivity of its preconditioner. -/
theorem preconditioner_injective_of_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (R J : E →L[ℝ] E) (h : ‖ContinuousLinearMap.id ℝ E - R.comp J‖ < 1) :
    Injective R := by
  have hprod : Injective (R.comp J) := by
    intro x y hxy
    by_contra hne
    have hn : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hzero : (R.comp J) (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hnorm := (ContinuousLinearMap.id ℝ E - R.comp J).le_opNorm (x - y)
    have heq : (ContinuousLinearMap.id ℝ E - R.comp J) (x - y) = x - y := by
      simp [hzero]
    rw [heq] at hnorm
    exact (not_lt_of_ge hnorm) (by simpa using mul_lt_mul_of_pos_right h hn)
  have hJ : Injective J := fun _ _ hxy => hprod (congrArg R hxy)
  have hsurj : Surjective J :=
    (LinearMap.injective_iff_surjective (f := J.toLinearMap)).mp hJ
  intro x y hxy
  obtain ⟨u, rfl⟩ := hsurj x
  obtain ⟨v, rfl⟩ := hsurj y
  exact congrArg J (hprod hxy)

#print axioms preconditioner_injective_of_norm

end Chua
