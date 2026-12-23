module
public import GalesNimThresholdBoundaryOrdinary
public import GalesNimThresholdBoundaryNeighbor
public import GalesNimThresholdBoundaryPet

@[expose] public section
namespace GalesNim.Threshold.Boundary
open Finset

/-- Include all stopping positions and intermediate positions. Zero padding
does not affect membership. -/
def AtMost (n : Nat) (xs : List Nat) : Prop := positiveCount xs ≤ n

theorem atMost_closed (n : Nat) : ∀ xs, AtMost n xs → ∀ ys ∈ reductions xs, AtMost n ys :=
  fun _ hx _ step => (reductions_positive_count_le step).trans hx

private theorem hard_le_count (xs : List Nat) : hardCount xs ≤ positiveCount xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [hardCount,positiveCount]
    split_ifs <;> omega

theorem pet_small {r n : Nat} (small : n≤r+1) : PetOn r (AtMost n) :=
  fun xs h => g_one_swap_near ((hard_le_count xs).trans (Nat.le_trans h small))

theorem ordinary_tame (n : Nat) : TameOn 0 (AtMost n) := by
  intro xs _
  rw [g_one_ordinary,grundy_ordinary_xor]
  split <;> simp

theorem ordinary_pet (n : Nat) : PetOn 0 (AtMost n) ↔ n≤1 := by
  refine ⟨?_,pet_small⟩
  intro h
  by_contra! big
  exact swap_fails_two_extra.2 (h [2,2] big)

theorem three_pet : PetOn 1 (AtMost 3) := by
  apply (pet_iff (atMost_closed _)).mpr
  intro xs hx zero other
  unfold AtMost at hx
  by_cases small : positiveCount xs ≤ 1+1
  · have cap := (hard_le_count xs).trans small
    rw [g_one_swap_near cap,zero] at other
    contradiction
  have size : positiveCount xs = 1+2 := by omega
  have lo := (slack_two_zero size).mp zero
  have hi := (misere_one (by omega : 1≤positiveCount xs)).mp other
  have h := residual_parity xs
  omega

theorem four_split : grundy 1 [2,3,4,5] = 11 ∧ g 1 1 [2,3,4,5] = 0 := by
  rw [(GalesNim.Threshold.seed_verified 1 [2,3,4,5] (by decide) (by decide) (by decide)).1,
    misere_one (by decide : 1 ≤ positiveCount [2,3,4,5])]
  decide +kernel

theorem four_two_split : grundy 2 [2,4,5,7] = 0 ∧ g 1 2 [2,4,5,7] = 8 := by
  rw [(GalesNim.Threshold.seed_verified 2 [2,4,5,7] (by decide) (by decide) (by decide)).1,
    (seed_verified 2 [2,4,5,7] (by decide) (by decide) (by decide)).1]
  decide +kernel

theorem classify_one (n : Nat) :
    (PetOn 1 (AtMost n) ↔ n ≤ 3) ∧
    (TameOn 1 (AtMost n) ↔ n ≤ 3) ∧
    (DomesticOn 1 (AtMost n) ↔ n ≤ 3) := by
  have sufficient : n≤3 → PetOn 1 (AtMost n) := fun h xs hx => three_pet xs (Nat.le_trans hx h)
  have necessary : DomesticOn 1 (AtMost n) → n≤3 := by
    intro ok
    by_contra! big
    have h := (ok [2,3,4,5] big).2 four_split.2
    rw [four_split.1] at h
    contradiction
  exact ⟨⟨fun p => necessary p.tame.domestic,sufficient⟩,
    ⟨fun p => necessary p.domestic,fun h => (sufficient h).tame⟩,
    ⟨necessary,fun h => (sufficient h).tame.domestic⟩⟩

theorem classify_two (n : Nat) :
    (PetOn 2 (AtMost n) ↔ n ≤ 3) ∧
    (TameOn 2 (AtMost n) ↔ n ≤ 3) ∧
    (DomesticOn 2 (AtMost n) ↔ n ≤ 3) := by
  have sufficient : n≤3 → PetOn 2 (AtMost n) := pet_small
  have necessary : DomesticOn 2 (AtMost n) → n≤3 := by
    intro ok
    by_contra! big
    have h := (ok [2,4,5,7] big).1 four_two_split.1
    rw [four_two_split.2] at h
    contradiction
  exact ⟨⟨fun p => necessary p.tame.domestic,sufficient⟩,
    ⟨fun p => necessary p.domestic,fun h => (sufficient h).tame⟩,
    ⟨necessary,fun h => (sufficient h).tame.domestic⟩⟩

#print axioms pet_small
#print axioms ordinary_tame
#print axioms ordinary_pet
#print axioms three_pet
#print axioms four_split
#print axioms four_two_split
#print axioms classify_one
#print axioms classify_two
end GalesNim.Threshold.Boundary
