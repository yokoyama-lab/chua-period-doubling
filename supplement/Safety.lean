import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Chua

/-- Equations (8), (13), and (14) with the cubic coefficient set to zero. -/
def zRhs (b gain boundary y z : ℝ) : ℝ :=
  -b * y + max 0 (b * y - gain * (z - boundary))

theorem zRhs_eq_max (b gain boundary y z : ℝ) :
    zRhs b gain boundary y z = max (-b * y) (-gain * (z - boundary)) := by
  unfold zRhs
  rw [add_max, add_zero]
  congr 1
  ring

/-- The integrating factor yields the bound for any forward solution of the
    z equation, so the other coordinates may have any trajectories. -/
theorem safety_margin {b gain boundary : ℝ} {y z : ℝ → ℝ}
    (hz : ∀ t ≥ 0, HasDerivAt z (zRhs b gain boundary (y t) (z t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-(gain * t)) * (z 0 - boundary) ≤ z t - boundary := by
  let F : ℝ → ℝ := fun s => Real.exp (gain * s) * (z s - boundary)
  have hF (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt F
        (Real.exp (gain * s) * (gain * (z s - boundary) +
          zRhs b gain boundary (y s) (z s))) s := by
    have hslope : HasDerivAt (fun r : ℝ => gain * r) gain s := by
      simpa using (hasDerivAt_id s).const_mul gain
    have hExp : HasDerivAt (fun r => Real.exp (gain * r)) (Real.exp (gain * s) * gain) s :=
      hslope.exp
    change HasDerivAt (fun r => Real.exp (gain * r) * (z r - boundary)) _ s
    simpa only [Pi.mul_def, mul_add, mul_assoc] using hExp.mul ((hz s hs).sub_const boundary)
  have hmono : MonotoneOn F (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun s hs => (hF s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hF s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hF s (interior_subset hs)).deriv]
      apply mul_nonneg (Real.exp_pos _).le
      have h := le_max_right (-b * y s) (-gain * (z s - boundary))
      rw [← zRhs_eq_max] at h
      linarith
  have hle : z 0 - boundary ≤ Real.exp (gain * t) * (z t - boundary) := by
    simpa [F] using hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr ht) ht
  calc
    _ ≤ Real.exp (-(gain * t)) * (Real.exp (gain * t) * (z t - boundary)) :=
      mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = z t - boundary := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

theorem forward_invariant {b gain boundary : ℝ} {y z : ℝ → ℝ}
    (hz : ∀ t ≥ 0, HasDerivAt z (zRhs b gain boundary (y t) (z t)) t)
    (hinit : boundary ≤ z 0) {t : ℝ} (ht : 0 ≤ t) : boundary ≤ z t := by
  exact sub_nonneg.mp ((mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hinit)).trans
    (safety_margin hz ht))

theorem periodic_forward_invariant {b gain boundary T : ℝ} {y z : ℝ → ℝ}
    (hg : 0 < gain) (hT : 0 < T)
    (hz : ∀ t ≥ 0, HasDerivAt z (zRhs b gain boundary (y t) (z t)) t)
    (hperiod : z T = z 0) {t : ℝ} (ht : 0 ≤ t) :
    boundary ≤ z t := by
  apply forward_invariant hz _ ht
  have hmargin := safety_margin hz hT.le
  rw [hperiod] at hmargin
  by_contra! hneg
  have hfactor : Real.exp (-(gain * T)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hg hT))
  have hchange := mul_lt_mul_of_neg_right hfactor (sub_neg.mpr hneg)
  rw [one_mul] at hchange
  exact (not_lt_of_ge hmargin) hchange

#print axioms periodic_forward_invariant

/-- The Figure 6 initial state and boundary, with the linear gain allowed to vary. -/
theorem fixed_boundary_margin {gain : ℝ} {y z : ℝ → ℝ}
    (hz : ∀ t ≥ 0, HasDerivAt z (zRhs (100 / 7) gain (-(317 / 100)) (y t) (z t)) t)
    (hinit : z 0 = -(5 / 2)) {t : ℝ} (ht : 0 ≤ t) :
    (67 / 100) * Real.exp (-(gain * t)) ≤ z t + 317 / 100 := by
  have h := safety_margin hz ht
  rw [hinit] at h
  convert h using 1 <;> ring

theorem fig6_margin {y z : ℝ → ℝ}
    (hz : ∀ t ≥ 0, HasDerivAt z (zRhs (100 / 7) 15 (-(317 / 100)) (y t) (z t)) t)
    (hinit : z 0 = -(5 / 2)) {t : ℝ} (ht : 0 ≤ t) :
    (67 / 100) * Real.exp (-(15 * t)) ≤ z t + 317 / 100 :=
  fixed_boundary_margin hz hinit ht

/-- The diode law in equation (9) at the Figure 6 parameter values. -/
noncomputable def diode (x : ℝ) : ℝ := (2 / 7) * x - (3 / 14) * (|x + 1| - |x - 1|)

inductive DiodeRegion
  | left
  | middle
  | right

def DiodeRegion.contains (region : DiodeRegion) (x : ℝ) : Prop :=
  match region with
  | .left => x ≤ -1
  | .middle => -1 ≤ x ∧ x ≤ 1
  | .right => 1 ≤ x

noncomputable def DiodeRegion.xVelocity (region : DiodeRegion) (x y : ℝ) : ℝ :=
  match region with
  | .left => -(18 / 7) * x + 9 * y - 27 / 7
  | .middle => (9 / 7) * x + 9 * y
  | .right => -(18 / 7) * x + 9 * y + 27 / 7

theorem DiodeRegion.xVelocity_eq (region : DiodeRegion) {x y : ℝ}
    (hx : region.contains x) : region.xVelocity x y = 9 * (y - diode x) := by
  cases region with
  | left =>
    change x ≤ -1 at hx
    simp only [xVelocity, diode, abs_of_nonpos (by linarith : x + 1 ≤ 0),
      abs_of_nonpos (by linarith : x - 1 ≤ 0)]
    ring
  | middle =>
    change -1 ≤ x ∧ x ≤ 1 at hx
    simp only [xVelocity, diode, abs_of_nonneg (by linarith [hx.1] : 0 ≤ x + 1),
      abs_of_nonpos (by linarith [hx.2] : x - 1 ≤ 0)]
    ring
  | right =>
    change 1 ≤ x at hx
    simp only [xVelocity, diode, abs_of_nonneg (by linarith : 0 ≤ x + 1),
      abs_of_nonneg (by linarith : 0 ≤ x - 1)]
    ring

noncomputable def filterGuardAt (gain y z : ℝ) : ℝ :=
  (100 / 7) * y - gain * (z - (-(317 / 100)))

/-- The controlled vector field at the Figure 6 boundary and an arbitrary gain. -/
noncomputable def controlledRhs (gain x y z : ℝ) : ℝ × ℝ × ℝ :=
  (9 * (y - diode x), x - y + z, zRhs (100 / 7) gain (-(317 / 100)) y z)

theorem controlledRhs_off (region : DiodeRegion) {gain x y z : ℝ}
    (hx : region.contains x) (hguard : filterGuardAt gain y z ≤ 0) :
    controlledRhs gain x y z = (region.xVelocity x y, x - y + z, -(100 / 7) * y) := by
  unfold filterGuardAt at hguard
  simp only [controlledRhs, region.xVelocity_eq hx, zRhs, max_eq_left hguard, add_zero]

theorem controlledRhs_on (region : DiodeRegion) {gain x y z : ℝ}
    (hx : region.contains x) (hguard : 0 ≤ filterGuardAt gain y z) :
    controlledRhs gain x y z =
      (region.xVelocity x y, x - y + z, -gain * z + gain * (-(317 / 100))) := by
  unfold filterGuardAt at hguard
  simp only [controlledRhs, region.xVelocity_eq hx, zRhs, max_eq_right hguard,
    Prod.mk.injEq, true_and]
  ring

noncomputable def filterGuard (y z : ℝ) : ℝ := (100 / 7) * y - 15 * z - 951 / 20

/-- The Figure 6 vector field, used to interpret the affine shooting pieces. -/
noncomputable def fig6Rhs (x y z : ℝ) : ℝ × ℝ × ℝ := controlledRhs 15 x y z

theorem filterGuard_eq (y z : ℝ) : filterGuardAt 15 y z = filterGuard y z := by
  unfold filterGuardAt filterGuard
  ring

theorem fig6Rhs_off (region : DiodeRegion) {x y z : ℝ}
    (hx : region.contains x) (hguard : filterGuard y z ≤ 0) :
    fig6Rhs x y z = (region.xVelocity x y, x - y + z, -(100 / 7) * y) := by
  exact controlledRhs_off region hx ((filterGuard_eq y z).symm ▸ hguard)

theorem fig6Rhs_on (region : DiodeRegion) {x y z : ℝ}
    (hx : region.contains x) (hguard : 0 ≤ filterGuard y z) :
    fig6Rhs x y z = (region.xVelocity x y, x - y + z, -15 * z - 951 / 20) := by
  rw [fig6Rhs, controlledRhs_on region hx ((filterGuard_eq y z).symm ▸ hguard)]
  simp only [Prod.mk.injEq, true_and]
  ring

#print axioms fixed_boundary_margin
#print axioms controlledRhs_on
#print axioms controlledRhs_off
#print axioms fig6_margin
#print axioms fig6Rhs_on
#print axioms fig6Rhs_off

end Chua
