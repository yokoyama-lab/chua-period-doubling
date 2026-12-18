import Mathlib.Data.Int.DivMod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Chua.Dyadic

/-- Floor division of a scaled numerator by a positive denominator. -/
def roundDown (n d : ℤ) : ℤ := n / d

/-- Ceiling division used by the interval verifier. -/
def roundUp (n d : ℤ) : ℤ := -((-n) / d)

theorem roundDown_mul_le (n : ℤ) {d : ℤ} (hd : 0 < d) :
    roundDown n d * d ≤ n :=
  n.ediv_mul_le hd.ne'

theorem le_roundUp_mul (n : ℤ) {d : ℤ} (hd : 0 < d) :
    n ≤ roundUp n d * d := by
  have h := roundDown_mul_le (-n) hd
  unfold roundUp
  rw [neg_mul]
  simpa [roundDown] using neg_le_neg h

theorem enclosure (n : ℤ) {d : ℤ} (hd : 0 < d) :
    (roundDown n d : ℝ) ≤ (n : ℝ) / d ∧
    (n : ℝ) / d ≤ (roundUp n d : ℝ) := by
  have hpos : 0 < (d : ℝ) := by exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ hpos).2
    exact_mod_cast roundDown_mul_le n hd
  · apply (div_le_iff₀ hpos).2
    exact_mod_cast le_roundUp_mul n hd

/-- The fixed scale used in the Python verifier. -/
def scale : ℤ := 2 ^ 192

theorem enclosure_scaled_product (a b : ℤ) :
    (roundDown (a * b) scale : ℝ) / scale ≤ ((a : ℝ) / scale) * ((b : ℝ) / scale) ∧
    ((a : ℝ) / scale) * ((b : ℝ) / scale) ≤ (roundUp (a * b) scale : ℝ) / scale := by
  have hs : 0 < scale := by norm_num [scale]
  have hsR : 0 < (scale : ℝ) := by exact_mod_cast hs
  obtain ⟨below, above⟩ := enclosure (a * b) hs
  push_cast at below above
  rw [div_mul_div_comm, ← div_div]
  exact ⟨div_le_div_of_nonneg_right below hsR.le,
    div_le_div_of_nonneg_right above hsR.le⟩

private theorem fixed_mul_bounds {a b x : ℝ} (c : ℝ) (ha : a ≤ x) (hb : x ≤ b) :
    min (a * c) (b * c) ≤ x * c ∧ x * c ≤ max (a * c) (b * c) := by
  by_cases hc : 0 ≤ c
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right ha hc),
      (mul_le_mul_of_nonneg_right hb hc).trans (le_max_right _ _)⟩
  · have hc' : c ≤ 0 := le_of_lt (lt_of_not_ge hc)
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hb hc'),
      (mul_le_mul_of_nonpos_right ha hc').trans (le_max_left _ _)⟩

private theorem product_bounds {a b c d x y lo hi : ℝ}
    (ha : a ≤ x) (hb : x ≤ b) (hc : c ≤ y) (hd : y ≤ d)
    (hlac : lo ≤ a * c) (hlbc : lo ≤ b * c)
    (hlad : lo ≤ a * d) (hlbd : lo ≤ b * d)
    (huac : a * c ≤ hi) (hubc : b * c ≤ hi)
    (huad : a * d ≤ hi) (hubd : b * d ≤ hi) :
    lo ≤ x * y ∧ x * y ≤ hi := by
  obtain ⟨lc, uc⟩ := fixed_mul_bounds c ha hb
  obtain ⟨ld, ud⟩ := fixed_mul_bounds d ha hb
  obtain ⟨l, u⟩ := fixed_mul_bounds x hc hd
  rw [mul_comm c x, mul_comm d x, mul_comm y x] at l u
  exact ⟨(le_min ((le_min hlac hlbc).trans lc) ((le_min hlad hlbd).trans ld)).trans l,
    u.trans (max_le (uc.trans (max_le huac hubc)) (ud.trans (max_le huad hubd)))⟩

/-- Soundness of the interval product using the four endpoint numerators. -/
theorem enclosure_interval_product (a b c d : ℤ) {x y : ℝ}
    (ha : (a : ℝ) / scale ≤ x) (hb : x ≤ (b : ℝ) / scale)
    (hc : (c : ℝ) / scale ≤ y) (hd : y ≤ (d : ℝ) / scale) :
    let lo := roundDown (min (min (a*c) (b*c)) (min (a*d) (b*d))) scale
    let hi := roundUp (max (max (a*c) (b*c)) (max (a*d) (b*d))) scale
    (lo : ℝ) / scale ≤ x*y ∧ x*y ≤ (hi : ℝ) / scale := by
  let lower : ℤ := min (min (a*c) (b*c)) (min (a*d) (b*d))
  let upper : ℤ := max (max (a*c) (b*c)) (max (a*d) (b*d))
  have hs : 0 < scale := by norm_num [scale]
  have hsR : 0 < (scale : ℝ) := by exact_mod_cast hs
  have forward (e f : ℤ) (h : lower ≤ e*f) :
      (roundDown lower scale : ℝ) / scale ≤ ((e : ℝ) / scale) * ((f : ℝ) / scale) := by
    have h' : (lower : ℝ) ≤ (e : ℝ) * (f : ℝ) := by exact_mod_cast h
    rw [div_mul_div_comm, ← div_div]
    apply div_le_div_of_nonneg_right _ hsR.le
    exact (enclosure lower hs).1.trans (div_le_div_of_nonneg_right h' hsR.le)
  have backward (e f : ℤ) (h : e*f ≤ upper) :
      ((e : ℝ) / scale) * ((f : ℝ) / scale) ≤ (roundUp upper scale : ℝ) / scale := by
    have h' : (e : ℝ) * (f : ℝ) ≤ upper := by exact_mod_cast h
    rw [div_mul_div_comm, ← div_div]
    apply div_le_div_of_nonneg_right _ hsR.le
    exact (div_le_div_of_nonneg_right h' hsR.le).trans (enclosure upper hs).2
  exact product_bounds ha hb hc hd
    (forward a c ((min_le_left _ _).trans (min_le_left _ _)))
    (forward b c ((min_le_left _ _).trans (min_le_right _ _)))
    (forward a d ((min_le_right _ _).trans (min_le_left _ _)))
    (forward b d ((min_le_right _ _).trans (min_le_right _ _)))
    (backward a c ((le_max_left _ _).trans (le_max_left _ _)))
    (backward b c ((le_max_right _ _).trans (le_max_left _ _)))
    (backward a d ((le_max_left _ _).trans (le_max_right _ _)))
    (backward b d ((le_max_right _ _).trans (le_max_right _ _)))

#print axioms enclosure_interval_product

end Chua.Dyadic
