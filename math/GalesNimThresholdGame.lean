module

public import GalesNimThresholdMex
public import Mathlib.Data.List.Basic

@[expose] public section
namespace GalesNim.Threshold

/-- Zero entries record emptied heaps. The threshold counts positive heaps. -/
def positiveCount : List Nat → Nat
  | [] => 0
  | x :: xs => positiveCount xs + if x = 0 then 0 else 1

/-- All outcomes of reducing exactly one heap, before testing the stop rule. -/
def reductions : List Nat → List (List Nat)
  | [] => []
  | x :: xs =>
    ((List.range x).map fun y => y :: xs) ++ ((reductions xs).map fun ys => x :: ys)

theorem reductions_sum_lt {xs ys : List Nat} (h : ys ∈ reductions xs) :
    ys.sum < xs.sum := by
  induction xs generalizing ys with
  | nil => simp [reductions] at h
  | cons x xs ih =>
    simp only [reductions, List.mem_append, List.mem_map, List.mem_range] at h
    rcases h with ⟨y, small, rfl⟩ | ⟨zs, step, rfl⟩
    · simpa using Nat.add_lt_add_right small xs.sum
    · simpa using Nat.add_lt_add_left (ih step) x

theorem reductions_positive_count_ge {xs ys : List Nat} (h : ys ∈ reductions xs) :
    positiveCount xs ≤ positiveCount ys + 1 := by
  induction xs generalizing ys with
  | nil => simp [reductions] at h
  | cons x xs ih =>
    simp only [reductions, List.mem_append, List.mem_map, List.mem_range] at h
    rcases h with ⟨y, _, rfl⟩ | ⟨zs, step, rfl⟩
    · simp only [positiveCount]
      split <;> split <;> omega
    · have bound := ih step
      simp only [positiveCount]
      omega

/-- The Sprague–Grundy value of the game ending with at most r positive heaps. -/
def grundy (r : Nat) (xs : List Nat) : Nat :=
  if positiveCount xs ≤ r then 0
  else mex (((reductions xs).attach.map fun ⟨ys, _⟩ => grundy r ys).toFinset)
termination_by xs.sum
decreasing_by exact reductions_sum_lt ‹_›

/-- The numerical options after a legal turn. -/
def optionValues (r : Nat) (xs : List Nat) : Finset Nat :=
  ((reductions xs).map (grundy r)).toFinset

theorem grundy_at_terminal {r : Nat} {xs : List Nat} (stop : positiveCount xs ≤ r) :
    grundy r xs = 0 := by
  rw [grundy, ite_eq_left stop]

theorem grundy_at_live {r : Nat} {xs : List Nat} (live : r < positiveCount xs) :
    grundy r xs = mex (optionValues r xs) := by
  rw [grundy, ite_eq_right (Nat.not_le_of_gt live)]
  simp [optionValues]

theorem mem_optionValues {r v : Nat} {xs : List Nat} :
    v ∈ optionValues r xs ↔ ∃ ys ∈ reductions xs, grundy r ys = v := by
  simp [optionValues, List.mem_map]

theorem grundy_zero_iff {r : Nat} {xs : List Nat} (live : r < positiveCount xs) :
    grundy r xs = 0 ↔ ∀ ys ∈ reductions xs, grundy r ys ≠ 0 := by
  rw [grundy_at_live live, mex_eq_zero_iff, mem_optionValues]
  simp

/-- The losing completion is the Grundy value before adding that heap.
The complete board and the board without that heap use the same threshold. -/
theorem losing_completion_iff (r : Nat) (xs : List Nat) (y : Nat)
    (legal : r ≤ positiveCount xs) :
    grundy r (y :: xs) = 0 ↔ y = grundy r xs := by
  by_cases stop : positiveCount xs = r
  · rw [grundy_at_terminal stop.le]
    by_cases zero : y = 0
    · subst y
      simp [grundy_at_terminal (xs := 0 :: xs) (r := r)
        (by simpa [positiveCount] using stop.le)]
    · have live : r < positiveCount (y :: xs) := by simp [positiveCount, stop, zero]
      rw [grundy_zero_iff live]
      refine ⟨fun h => False.elim (h (0 :: xs) ?_ ?_), fun h => (zero h).elim⟩
      · simp [reductions, show 0 < y by omega]
      · exact grundy_at_terminal (by simpa [positiveCount] using stop.le)
  have live : r < positiveCount xs := by omega
  have headLive : r < positiveCount (y :: xs) := by
    simp only [positiveCount]
    omega
  rw [grundy_zero_iff headLive]
  constructor
  · intro avoid
    by_contra mismatch
    rcases lt_or_gt_of_ne mismatch with small | large
    · have read : y ∈ optionValues r xs := by
        rw [grundy_at_live live] at small
        exact mem_of_lt_mex small
      obtain ⟨zs, move, value⟩ := mem_optionValues.mp read
      have valid : r ≤ positiveCount zs := by
        have := reductions_positive_count_ge move
        omega
      exact avoid (y :: zs) (by simp [reductions, move])
        ((losing_completion_iff r zs y valid).mpr value.symm)
    · let z := grundy r xs
      exact avoid (z :: xs) (by simp [reductions, show z < y from large])
        ((losing_completion_iff r xs z legal).mpr rfl)
  · intro same zs move loses
    simp only [reductions, List.mem_append, List.mem_map, List.mem_range] at move
    rcases move with ⟨v, smaller, rfl⟩ | ⟨ws, move, rfl⟩
    · exact (Nat.ne_of_lt smaller) (((losing_completion_iff r xs v legal).mp loses).trans same.symm)
    · have valid : r ≤ positiveCount ws := by
        have := reductions_positive_count_ge move
        omega
      have read := (losing_completion_iff r ws y valid).mp loses
      have mem : grundy r xs ∈ optionValues r xs :=
        mem_optionValues.mpr ⟨ws, move, read.symm.trans same⟩
      exact mex_not_mem _ (grundy_at_live live ▸ mem)
termination_by xs.sum + y
decreasing_by
  all_goals first | (have := reductions_sum_lt ‹_›; omega) | omega

/-- For a live board the only winning reduction of its displayed heap, if
legal, is to the Grundy value of the remaining board. -/
theorem winning_head_iff {r x y : Nat} {xs : List Nat}
    (live : r < positiveCount (x :: xs)) :
    (y < x ∧ grundy r (y :: xs) = 0) ↔ y < x ∧ y = grundy r xs := by
  have valid : r ≤ positiveCount xs := by
    simp only [positiveCount] at live
    split at live <;> omega
  rw [losing_completion_iff r xs y valid]

#print axioms grundy
#print axioms losing_completion_iff
#print axioms winning_head_iff

end GalesNim.Threshold
