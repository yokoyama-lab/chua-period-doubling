import CenteredMatrixExp

open scoped BigOperators

namespace Chua.DyadicMatrixExp

open Chua.Dyadic

private theorem interval_abs_bound_halve (I : Interval) (m : ℤ)
    (hm : intervalAbsBound I ≤ m) :
    intervalAbsBound (intervalDivNat I 2) ≤ (m + 1) / 2 := by
  have hlo : |I.1| ≤ m := (le_max_left _ _).trans hm
  have hhi : |I.2| ≤ m := (le_max_right _ _).trans hm
  obtain ⟨hl₁, hl₂⟩ := abs_le.mp hlo
  obtain ⟨hh₁, hh₂⟩ := abs_le.mp hhi
  change max (|I.1 / 2|) (|-(-I.2 / 2)|) ≤ (m + 1) / 2
  apply max_le <;> apply abs_le.mpr <;> constructor <;> omega

private theorem scaled_entry_bound {ι : Type*} {B : IntervalMatrix ι} (m s : ℕ)
    (hB : ∀ i j, intervalAbsBound (B i j) ≤ (m : ℤ) + 1) :
    ∀ i j, intervalAbsBound (scaleLoop B s i j) ≤ ((m - s : ℕ) : ℤ) + 1 := by
  induction s with
  | zero => simpa [scaleLoop] using hB
  | succ s ih =>
    intro i j
    have hh := interval_abs_bound_halve (scaleLoop B s i j) _ (ih i j)
    change intervalAbsBound (intervalDivNat (scaleLoop B s i j) 2) ≤ _
    refine hh.trans ?_
    omega

/-- Repeated outward-rounded halvings reach the stopping test whenever the row
length is at most the integer row threshold. This includes the matrices in the verifier. -/
theorem exists_small_scaled_rows {ι : Type*} [Fintype ι] (B : IntervalMatrix ι)
    (hcard : (Fintype.card ι : ℤ) ≤ scale / 2) :
    ∃ s, RowsSufficientlySmall (scaleLoop B s) := by
  let m : ℕ := ∑ i : ι, ∑ j : ι, (intervalAbsBound (B i j)).natAbs
  have hB i j : intervalAbsBound (B i j) ≤ (m : ℤ) + 1 := by
    have h₁ : (intervalAbsBound (B i j)).natAbs ≤
        ∑ k : ι, (intervalAbsBound (B i k)).natAbs :=
      Finset.single_le_sum (f := fun k : ι => (intervalAbsBound (B i k)).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h₂ : (∑ k : ι, (intervalAbsBound (B i k)).natAbs) ≤ m :=
      Finset.single_le_sum (f := fun l : ι => ∑ k : ι, (intervalAbsBound (B l k)).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hnonneg : 0 ≤ intervalAbsBound (B i j) := (abs_nonneg _).trans (le_max_left _ _)
    have h : ((intervalAbsBound (B i j)).natAbs : ℤ) ≤ (m : ℤ) := by
      exact_mod_cast h₁.trans h₂
    rw [Int.natAbs_of_nonneg hnonneg] at h
    linarith only [h]
  refine ⟨m, ?_⟩
  intro i
  calc
    _ ≤ ∑ _j : ι, (1 : ℤ) := Finset.sum_le_sum (fun j _ => by
      simpa using scaled_entry_bound m m hB i j)
    _ = (Fintype.card ι : ℤ) := by simp
    _ ≤ _ := hcard

#print axioms exists_small_scaled_rows

end Chua.DyadicMatrixExp
