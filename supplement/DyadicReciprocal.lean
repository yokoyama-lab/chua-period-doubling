import DyadicMatrixExp
import Mathlib.Tactic.FieldSimp

namespace Chua.DyadicMatrixExp

open Chua.Dyadic

/-- Floor division with Python's convention when the divisor is negative. -/
def signedFloor (n d : ℤ) : ℤ :=
  if d < 0 then roundDown (-n) (-d) else roundDown n d

def signedCeil (n d : ℤ) : ℤ :=
  if d < 0 then roundUp (-n) (-d) else roundUp n d

theorem enclosure_signed (n d : ℤ) (hd : d ≠ 0) :
    (signedFloor n d : ℝ) ≤ (n : ℝ) / d ∧
    (n : ℝ) / d ≤ (signedCeil n d : ℝ) := by
  by_cases h : d < 0
  · simpa [signedFloor, signedCeil, h, Int.cast_neg, neg_div_neg_eq] using
      enclosure (-n) (d := -d) (neg_pos.mpr h)
  · have hp : 0 < d := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hd)
    simpa [signedFloor, signedCeil, h] using enclosure n hp

/-- Endpoints used by `Interval.reciprocal` in `dyadic.py` away from zero. -/
def intervalReciprocal (I : Interval) : Interval :=
  (signedFloor (scale ^ 2) I.2, signedCeil (scale ^ 2) I.1)

theorem contains_reciprocal {I : Interval} {x : ℝ}
    (hx : Contains I x) (hsign : 0 < I.1 ∨ I.2 < 0) :
    Contains (intervalReciprocal I) x⁻¹ := by
  have hscale : 0 < (scale : ℝ) := by norm_num [scale]
  have hsigns : (I.2 : ℝ) / scale ≠ 0 ∧ (I.1 : ℝ) / scale ≠ 0 ∧
      ((I.2 : ℝ) / scale)⁻¹ ≤ x⁻¹ ∧ x⁻¹ ≤ ((I.1 : ℝ) / scale)⁻¹ := by
    rcases hsign with hpos | hneg
    · have hL : 0 < (I.1 : ℝ) / scale := div_pos (by exact_mod_cast hpos) hscale
      have hX : 0 < x := hL.trans_le hx.1
      have hU : 0 < (I.2 : ℝ) / scale := hX.trans_le hx.2
      exact ⟨hU.ne', hL.ne', inv_anti₀ hX hx.2, inv_anti₀ hL hx.1⟩
    · have hU : (I.2 : ℝ) / scale < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hneg) hscale
      have hX : x < 0 := hx.2.trans_lt hU
      have hL : (I.1 : ℝ) / scale < 0 := hx.1.trans_lt hX
      exact ⟨hU.ne, hL.ne, (inv_le_inv_of_neg hU hX).mpr hx.2, (inv_le_inv_of_neg hX hL).mpr hx.1⟩
  obtain ⟨hU, hL, hlow, hhigh⟩ := hsigns
  have hUnz : I.2 ≠ 0 := by
    intro h
    exact hU (by simp [h])
  have hLnz : I.1 ≠ 0 := by
    intro h
    exact hL (by simp [h])
  have hdivide (n : ℤ) (hn : n ≠ 0) : ((scale ^ 2 : ℤ) : ℝ) / (n : ℝ) / scale =
      ((n : ℝ) / scale)⁻¹ := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [inv_div, Int.cast_pow]
    field_simp
  have hfloor := div_le_div_of_nonneg_right (enclosure_signed (scale ^ 2) I.2 hUnz).1 hscale.le
  have hceil := div_le_div_of_nonneg_right (enclosure_signed (scale ^ 2) I.1 hLnz).2 hscale.le
  rw [hdivide I.2 hUnz] at hfloor
  rw [hdivide I.1 hLnz] at hceil
  exact ⟨hfloor.trans hlow, hhigh.trans hceil⟩

#print axioms enclosure_signed
#print axioms contains_reciprocal

end Chua.DyadicMatrixExp
