module

public import Mathlib.Data.Finset.Max

@[expose] public section
namespace GalesNim.Threshold

open Finset

theorem mex_range_nonempty (options : Finset Nat) :
    ((range (options.card + 1)) \ options).Nonempty := by
  by_contra h
  have sub : range (options.card + 1) ⊆ options := by
    intro x hx
    by_contra hn
    exact h ⟨x, mem_sdiff.mpr ⟨hx, hn⟩⟩
  have bound := card_le_card sub
  rw [card_range] at bound
  omega

def mex (options : Finset Nat) : Nat :=
  ((range (options.card + 1)) \ options).min' (mex_range_nonempty options)

theorem mex_not_mem (options : Finset Nat) : mex options ∉ options :=
  (mem_sdiff.mp (min'_mem _ _)).2

theorem mex_le_card (options : Finset Nat) : mex options ≤ options.card :=
  Nat.le_of_lt_succ (mem_range.mp (mem_sdiff.mp (min'_mem _ _)).1)

theorem mem_of_lt_mex {options : Finset Nat} {x : Nat} (h : x < mex options) :
    x ∈ options := by
  by_contra hn
  have small : x < options.card + 1 := by have := mex_le_card options; omega
  exact (Nat.not_le_of_gt h) (min'_le _ _ (mem_sdiff.mpr ⟨mem_range.mpr small, hn⟩))

theorem mex_eq_iff {options : Finset Nat} {x : Nat} :
    mex options = x ↔ x ∉ options ∧ ∀ z < x, z ∈ options := by
  constructor
  · rintro rfl
    exact ⟨mex_not_mem _, fun _ h => mem_of_lt_mex h⟩
  · intro ⟨miss, below⟩
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun h => miss (mem_of_lt_mex h))
    · exact Nat.le_of_not_gt (fun h => mex_not_mem _ (below _ h))

theorem mex_eq_zero_iff (options : Finset Nat) : mex options = 0 ↔ 0 ∉ options := by
  simp [mex_eq_iff]

#print axioms mex_eq_iff

end GalesNim.Threshold
