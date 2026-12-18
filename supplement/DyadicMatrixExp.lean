import Dyadic
import MatrixExpBounds
import Mathlib.Tactic.Linarith

open scoped BigOperators Matrix.Norms.Operator

namespace Chua.DyadicMatrixExp

open Chua.Dyadic Chua.MatrixExpBounds NormedSpace

abbrev Interval := ℤ × ℤ
abbrev IntervalMatrix (ι : Type*) := Matrix ι ι Interval

def Contains (I : Interval) (x : ℝ) : Prop :=
  (I.1 : ℝ) / scale ≤ x ∧ x ≤ (I.2 : ℝ) / scale

def ContainsMatrix {ι : Type*} (B : IntervalMatrix ι) (M : Matrix ι ι ℝ) : Prop :=
  ∀ i j, Contains (B i j) (M i j)

private theorem scale_pos : 0 < (scale : ℝ) := by norm_num [scale]

def intervalAdd (P Q : Interval) : Interval := (P.1 + Q.1, P.2 + Q.2)

def intervalMul (P Q : Interval) : Interval :=
  (roundDown (min (min (P.1 * Q.1) (P.2 * Q.1)) (min (P.1 * Q.2) (P.2 * Q.2))) scale,
   roundUp (max (max (P.1 * Q.1) (P.2 * Q.1)) (max (P.1 * Q.2) (P.2 * Q.2))) scale)

def intervalDivNat (P : Interval) (d : ℕ) : Interval :=
  (roundDown P.1 d, roundUp P.2 d)

theorem contains_add {P Q : Interval} {x y : ℝ} (hx : Contains P x) (hy : Contains Q y) :
    Contains (intervalAdd P Q) (x + y) := by
  unfold Contains intervalAdd
  push_cast
  rw [add_div, add_div]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem contains_mul {P Q : Interval} {x y : ℝ} (hx : Contains P x) (hy : Contains Q y) :
    Contains (intervalMul P Q) (x * y) :=
  enclosure_interval_product P.1 P.2 Q.1 Q.2 hx.1 hx.2 hy.1 hy.2

theorem contains_div_nat {P : Interval} {x : ℝ} (hx : Contains P x) {d : ℕ} (hd : 0 < d) :
    Contains (intervalDivNat P d) ((d : ℝ)⁻¹ * x) := by
  have hdI : (0 : ℤ) < d := by exact_mod_cast hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlo := (enclosure P.1 hdI).1
  have hhi := (enclosure P.2 hdI).2
  push_cast at hlo hhi
  unfold Contains intervalDivNat
  rw [mul_comm, ← div_eq_mul_inv]
  have hleft := div_le_div_of_nonneg_right hlo scale_pos.le
  have hright := div_le_div_of_nonneg_right hhi scale_pos.le
  rw [div_right_comm (P.1 : ℝ)] at hleft
  rw [div_right_comm (P.2 : ℝ)] at hright
  exact ⟨hleft.trans (div_le_div_of_nonneg_right hx.1 hdR.le),
    (div_le_div_of_nonneg_right hx.2 hdR.le).trans hright⟩

section Square

variable {ι : Type*}

def matrixOne [DecidableEq ι] : IntervalMatrix ι :=
  fun i j => if i = j then (scale, scale) else (0, 0)

def matrixAdd (B C : IntervalMatrix ι) : IntervalMatrix ι :=
  fun i j => intervalAdd (B i j) (C i j)

def matrixMul [Fintype ι] (B C : IntervalMatrix ι) : IntervalMatrix ι :=
  fun i j => (∑ k, (intervalMul (B i k) (C k j)).1,
    ∑ k, (intervalMul (B i k) (C k j)).2)

def matrixDivNat (B : IntervalMatrix ι) (d : ℕ) : IntervalMatrix ι :=
  fun i j => intervalDivNat (B i j) d

theorem contains_matrix_one [DecidableEq ι] : ContainsMatrix (matrixOne : IntervalMatrix ι) 1 := by
  intro i j
  by_cases h : i = j
  · simp [Contains, matrixOne, Matrix.one_apply, h, scale_pos.ne']
  · simp [Contains, matrixOne, h]

theorem contains_matrix_add {B C : IntervalMatrix ι} {M N : Matrix ι ι ℝ}
    (hB : ContainsMatrix B M) (hC : ContainsMatrix C N) :
    ContainsMatrix (matrixAdd B C) (M + N) :=
  fun i j => contains_add (hB i j) (hC i j)

theorem contains_matrix_mul [Fintype ι] {B C : IntervalMatrix ι} {M N : Matrix ι ι ℝ}
    (hB : ContainsMatrix B M) (hC : ContainsMatrix C N) :
    ContainsMatrix (matrixMul B C) (M * N) := by
  intro i j
  unfold Contains matrixMul
  rw [Matrix.mul_apply]
  push_cast
  simp only [Finset.sum_div]
  exact ⟨Finset.sum_le_sum (fun k _ => (contains_mul (hB i k) (hC k j)).1),
    Finset.sum_le_sum (fun k _ => (contains_mul (hB i k) (hC k j)).2)⟩

theorem contains_matrix_div_nat {B : IntervalMatrix ι} {M : Matrix ι ι ℝ}
    (hB : ContainsMatrix B M) {d : ℕ} (hd : 0 < d) :
    ContainsMatrix (matrixDivNat B d) ((d : ℝ)⁻¹ • M) :=
  fun i j => contains_div_nat (hB i j) hd

/-- Identical initial values and recurrence to the polynomial loop in `dyadic.exp_series`.
The pair records the sum and the most recently added term. -/
def taylorLoop [Fintype ι] [DecidableEq ι] (B : IntervalMatrix ι) : ℕ → IntervalMatrix ι × IntervalMatrix ι
  | 0 => (matrixOne, matrixOne)
  | d + 1 =>
    let prev := taylorLoop B d
    let term := matrixDivNat (matrixMul prev.2 B) (d + 1)
    (matrixAdd prev.1 term, term)

theorem contains_taylor_loop [Fintype ι] [DecidableEq ι] {B : IntervalMatrix ι} {M : Matrix ι ι ℝ}
    (hB : ContainsMatrix B M) (d : ℕ) :
    ContainsMatrix (taylorLoop B d).1 (taylor M (d + 1)) ∧
    ContainsMatrix (taylorLoop B d).2 (((d.factorial : ℝ)⁻¹) • M ^ d) := by
  induction d with
  | zero =>
    have h := contains_matrix_one (ι := ι)
    exact ⟨by simpa [taylorLoop, taylor] using h, by simpa [taylorLoop] using h⟩
  | succ d ih =>
    have hnext := contains_matrix_div_nat (contains_matrix_mul ih.2 hB) (Nat.succ_pos d)
    have hrecur :
        ((d.succ : ℕ) : ℝ)⁻¹ • (((d.factorial : ℝ)⁻¹ • M ^ d) * M) =
          (((d.succ.factorial : ℕ) : ℝ)⁻¹) • M ^ d.succ := by
      rw [smul_mul_assoc, smul_smul, pow_succ, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
      rw [mul_comm (↑d.succ : ℝ)⁻¹]
    rw [hrecur] at hnext
    exact ⟨by
      simpa only [taylorLoop, taylor, Nat.succ_eq_add_one, Finset.sum_range_succ] using
        contains_matrix_add ih.1 hnext,
      by simpa only [taylorLoop, Nat.succ_eq_add_one] using hnext⟩

/-- The Python padding is the ceiling of the analytic tail in units of `scale⁻¹`. -/
def tailUnits (m : ℕ) : ℤ := roundUp (2 * scale) ((2 : ℤ) ^ m * m.factorial)

theorem tail_le_padded (m : ℕ) :
    2 * (1 / 2 : ℝ) ^ m / (m.factorial : ℝ) ≤ (tailUnits m : ℝ) / scale := by
  have hd : (0 : ℤ) < (2 : ℤ) ^ m * m.factorial := by positivity
  have h := (enclosure (2 * scale) hd).2
  push_cast at h
  unfold tailUnits
  apply (le_div_iff₀ scale_pos).2
  calc
    _ = (2 * (scale : ℝ)) / (2 ^ m * (m.factorial : ℝ)) := by
      rw [div_pow, one_pow, mul_one_div, div_div, div_mul_eq_mul_div]
    _ ≤ _ := h

def matrixPad (B : IntervalMatrix ι) (r : ℤ) : IntervalMatrix ι :=
  fun i j => ((B i j).1 - r, (B i j).2 + r)

theorem contains_exp_scaled [Fintype ι] [DecidableEq ι] [Nonempty ι] {B : IntervalMatrix ι} {M : Matrix ι ι ℝ}
    (hB : ContainsMatrix B M) (hM : ‖M‖ ≤ 1 / 2) (d : ℕ) :
    ContainsMatrix (matrixPad (taylorLoop B d).1 (tailUnits (d + 1))) (exp M) := by
  intro i j
  have hT := (contains_taylor_loop hB d).1 i j
  have hbound := (abs_exp_sub_taylor_entry_le M (1/2) (d+1) hM le_rfl i j).trans
    (tail_le_padded (d+1))
  unfold Contains matrixPad
  push_cast
  rw [sub_div, add_div]
  have hTlo := hT.1
  have hThi := hT.2
  obtain ⟨hlo, hhi⟩ := abs_le.mp hbound
  exact ⟨by linarith only [hTlo, hlo], by linarith only [hThi, hhi]⟩

end Square

#print axioms contains_exp_scaled

end Chua.DyadicMatrixExp
