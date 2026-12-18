import Safety

namespace Chua

/-- Equilibria of the circuit with linear barrier gain. -/
def IsEquilibrium (gain boundary x y z : ℝ) : Prop :=
  9 * (y - diode x) = 0 ∧ x - y + z = 0 ∧ zRhs (100 / 7) gain boundary y z = 0

private theorem diode_left (x : ℝ) (hx : x ≤ -1) :
    diode x = 2 / 7 * x + 3 / 7 := by
  unfold diode
  rw [abs_of_nonpos (by linarith : x + 1 ≤ 0), abs_of_nonpos (by linarith : x - 1 ≤ 0)]
  ring

private theorem diode_middle (x : ℝ) (hl : -1 ≤ x) (hr : x ≤ 1) :
    diode x = -(1 / 7) * x := by
  unfold diode
  rw [abs_of_nonneg (by linarith : 0 ≤ x + 1), abs_of_nonpos (by linarith : x - 1 ≤ 0)]
  ring

private theorem diode_right (x : ℝ) (hx : 1 ≤ x) :
    diode x = 2 / 7 * x - 3 / 7 := by
  unfold diode
  rw [abs_of_nonneg (by linarith : 0 ≤ x + 1), abs_of_nonneg (by linarith : 0 ≤ x - 1)]
  ring

private theorem diode_zero {x : ℝ} (h : diode x = 0) :
    x = -(3 / 2) ∨ x = 0 ∨ x = 3 / 2 := by
  by_cases hl : x ≤ -1
  · rw [diode_left x hl] at h
    left
    linarith
  · by_cases hr : x ≤ 1
    · rw [diode_middle x (by linarith) hr] at h
      right
      left
      linarith
    · rw [diode_right x (by linarith)] at h
      right
      right
      linarith

private theorem z_equilibrium_iff {gain boundary y z : ℝ} (hg : 0 < gain) :
    zRhs (100 / 7) gain boundary y z = 0 ↔
      0 ≤ y ∧ boundary ≤ z ∧ (y = 0 ∨ z = boundary) := by
  rw [zRhs_eq_max]
  constructor
  · intro h
    have hy := le_max_left (-(100 / 7 : ℝ) * y) (-gain * (z - boundary))
    have hz := le_max_right (-(100 / 7 : ℝ) * y) (-gain * (z - boundary))
    rw [h] at hy hz
    have hz' : boundary ≤ z := by
      by_contra! hlt
      exact (not_lt_of_ge hz) (mul_pos_of_neg_of_neg (neg_neg_of_pos hg) (sub_neg.mpr hlt))
    refine ⟨by linarith, hz', ?_⟩
    rcases le_total (-(100 / 7 : ℝ) * y) (-gain * (z - boundary)) with ht | ht
    · rw [max_eq_right ht] at h
      rcases mul_eq_zero.mp h with hz0 | hz0
      · exact (hg.ne' (neg_eq_zero.mp hz0)).elim
      · exact Or.inr (sub_eq_zero.mp hz0)
    · rw [max_eq_left ht] at h
      exact Or.inl (by linarith)
  · rintro ⟨hy, hz, hzero⟩
    have hy' : -(100 / 7 : ℝ) * y ≤ 0 := by linarith
    have hz' : -gain * (z - boundary) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg.le) (sub_nonneg.mpr hz)
    refine le_antisymm (max_le hy' hz') ?_
    rcases hzero with rfl | rfl
    · simpa only [mul_zero] using le_max_left (-(100 / 7 : ℝ) * 0) (-gain * (z - boundary))
    · simpa only [sub_self, mul_zero] using le_max_right (-(100 / 7 : ℝ) * y) (-gain * (z - z))

/-- Classification for every positive gain and safety boundary below -3/2. -/
theorem equilibrium_iff {gain boundary x y z : ℝ} (hg : 0 < gain) (hb : boundary < -(3 / 2)) :
    IsEquilibrium gain boundary x y z ↔
      (x = -(3 / 2) ∧ y = 0 ∧ z = 3 / 2) ∨
      (x = 0 ∧ y = 0 ∧ z = 0) ∨
      (x = 3 / 2 ∧ y = 0 ∧ z = -(3 / 2)) ∨
      (x = -(7 * boundary + 3) / 5 ∧ y = -(2 * boundary + 3) / 5 ∧ z = boundary) := by
  unfold IsEquilibrium
  simp only [z_equilibrium_iff hg]
  constructor
  · rintro ⟨hx, hxy, _, _, hcases⟩
    have heq : y = diode x := by linarith
    rcases hcases with hzero | hon
    · have hn : diode x = 0 := by
        rw [hzero] at heq
        exact heq.symm
      rcases diode_zero hn with h | h | h
      · exact Or.inl ⟨h, hzero, by linarith⟩
      · exact Or.inr (Or.inl ⟨h, hzero, by linarith⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h, hzero, by linarith⟩))
    · have hr : 1 ≤ x := by
        by_contra! h
        by_cases hl : x ≤ -1
        · rw [diode_left x hl] at heq
          linarith
        · rw [diode_middle x (by linarith) h.le] at heq
          linarith
      rw [diode_right x hr] at heq
      exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, hon⟩))
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · rw [diode_left _ (by norm_num)]
      exact ⟨by norm_num, by norm_num, by norm_num, by linarith, Or.inl rfl⟩
    · rw [diode_middle _ (by norm_num) (by norm_num)]
      exact ⟨by norm_num, by norm_num, by norm_num, by linarith, Or.inl rfl⟩
    · rw [diode_right _ (by norm_num)]
      exact ⟨by norm_num, by norm_num, by norm_num, by linarith, Or.inl rfl⟩
    · rw [diode_right _ (by linarith)]
      exact ⟨by linarith, by linarith, by linarith, le_rfl, Or.inr rfl⟩

#print axioms equilibrium_iff

/-- The affine pieces give these six cases, including their common endpoints. -/
theorem equilibrium_general_iff {gain boundary x y z : ℝ} (hg : 0 < gain) :
    IsEquilibrium gain boundary x y z ↔
      (boundary ≤ 3 / 2 ∧ x = -(3 / 2) ∧ y = 0 ∧ z = 3 / 2) ∨
      (boundary ≤ 0 ∧ x = 0 ∧ y = 0 ∧ z = 0) ∨
      (boundary ≤ -(3 / 2) ∧ x = 3 / 2 ∧ y = 0 ∧ z = -(3 / 2)) ∨
      (8 / 7 ≤ boundary ∧ boundary ≤ 3 / 2 ∧
        x = (3 - 7 * boundary) / 5 ∧ y = (3 - 2 * boundary) / 5 ∧ z = boundary) ∨
      (0 ≤ boundary ∧ boundary ≤ 8 / 7 ∧
        x = -7 * boundary / 8 ∧ y = boundary / 8 ∧ z = boundary) ∨
      (boundary ≤ -(3 / 2) ∧
        x = -(7 * boundary + 3) / 5 ∧ y = -(2 * boundary + 3) / 5 ∧ z = boundary) := by
  unfold IsEquilibrium
  simp only [z_equilibrium_iff hg]
  constructor
  · rintro ⟨hx, hxy, hy, hz, hzero | hon⟩
    · have hn : diode x = 0 := by linarith
      rcases diode_zero hn with h | h | h
      · exact Or.inl ⟨by linarith, h, hzero, by linarith⟩
      · exact Or.inr (Or.inl ⟨by linarith, h, hzero, by linarith⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by linarith, h, hzero, by linarith⟩))
    · have heq : y = diode x := by linarith
      right
      right
      right
      by_cases hl : x ≤ -1
      · rw [diode_left x hl] at heq
        exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith, hon⟩
      · by_cases hr : x ≤ 1
        · rw [diode_middle x (by linarith) hr] at heq
          exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, by linarith, hon⟩)
        · rw [diode_right x (by linarith)] at heq
          exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, hon⟩)
  · rintro (⟨hb, rfl, rfl, rfl⟩ | ⟨hb, rfl, rfl, rfl⟩ | ⟨hb, rfl, rfl, rfl⟩ |
      ⟨hl, hr, rfl, rfl, rfl⟩ | ⟨hl, hr, rfl, rfl, rfl⟩ | ⟨hb, rfl, rfl, rfl⟩)
    · rw [diode_left _ (by norm_num)]
      exact ⟨by norm_num, by norm_num, by norm_num, hb, Or.inl rfl⟩
    · rw [diode_middle _ (by norm_num) (by norm_num)]
      exact ⟨by norm_num, by norm_num, by norm_num, hb, Or.inl rfl⟩
    · rw [diode_right _ (by norm_num)]
      exact ⟨by norm_num, by norm_num, by norm_num, hb, Or.inl rfl⟩
    · rw [diode_left _ (by linarith)]
      exact ⟨by linarith, by linarith, by linarith, le_rfl, Or.inr rfl⟩
    · rw [diode_middle _ (by linarith) (by linarith)]
      exact ⟨by linarith, by linarith, by linarith, le_rfl, Or.inr rfl⟩
    · rw [diode_right _ (by linarith)]
      exact ⟨by linarith, by linarith, by linarith, le_rfl, Or.inr rfl⟩

#print axioms equilibrium_general_iff

end Chua
