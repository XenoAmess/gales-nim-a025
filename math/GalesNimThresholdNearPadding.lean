module

public import GalesNimThresholdCompression

@[expose] public section
namespace GalesNim.Threshold

open Finset

private theorem exists_clear {xs : List Nat} (live : 0 < positiveCount xs) :
    ∃ ys ∈ reductions xs, positiveCount ys + 1 = positiveCount xs := by
  induction xs with
  | nil => simp [positiveCount] at live
  | cons x xs ih =>
    by_cases zero : x = 0
    · subst x
      obtain ⟨ys, move, count⟩ := ih (by simpa [positiveCount] using live)
      exact ⟨0 :: ys, by simp [reductions, move], by simpa [positiveCount] using count⟩
    · exact ⟨0 :: xs, by simp [reductions, show 0<x by omega], by simp [positiveCount, zero]⟩

/-- A terminal threshold may leave room for one nonunit heap fewer than
the core contains. In the only live case without a unit to clear, every
clear already goes to a terminal. -/
theorem grundy_pad_unit_near (r : Nat) (xs : List Nat) (cap : hardCount xs ≤ r+1) :
    grundy (r+1) (1 :: xs) = grundy r xs := by
  have cx : positiveCount (1 :: xs) = positiveCount xs + 1 := by simp [positiveCount]
  by_cases stop : positiveCount xs ≤ r
  · rw [grundy_at_terminal stop, grundy_at_terminal (by omega : positiveCount (1 :: xs) ≤ r+1)]
  rw [grundy_at_live (by omega : r+1 < positiveCount (1 :: xs)), grundy_at_live (by omega)]
  congr 1
  ext v
  simp only [mem_optionValues]
  have transport (ys : List Nat) (step : ys ∈ reductions xs) :
      grundy (r+1) (1 :: ys) = grundy r ys := by
    have smaller := reductions_sum_lt step
    exact grundy_pad_unit_near r ys ((reductions_hardCount_le step).trans cap)
  constructor
  · rintro ⟨ys, step, rfl⟩
    simp only [reductions, List.range_one, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.mem_map] at step
    rcases step with rfl | ⟨ys, step, rfl⟩
    · by_cases boundary : positiveCount xs ≤ r+1
      · obtain ⟨ys, step, drop⟩ := exists_clear (by omega : 0 < positiveCount xs)
        exact ⟨ys, step, (grundy_at_terminal (by omega : positiveCount ys ≤ r)).trans
          ((grundy_at_terminal (by simpa [positiveCount] using boundary))).symm⟩
      · have extra : ∃ ws, xs.Perm (1 :: ws) := by
          have room : hardCount xs < positiveCount xs := by omega
          clear transport cx stop boundary cap
          induction xs with
          | nil => simp [hardCount, positiveCount] at room
          | cons x xs ih =>
            by_cases one : x = 1
            · subst x
              exact ⟨xs, .rfl⟩
            · have small : hardCount xs < positiveCount xs := by
                simp only [hardCount, positiveCount] at room
                split at room <;> split at room <;> omega
              obtain ⟨ws, p⟩ := ih small
              exact ⟨x :: ws, (List.Perm.cons x p).trans (.swap _ _ _)⟩
        obtain ⟨ws, p⟩ := extra
        have cut : 0 :: ws ∈ reductions (1 :: ws) := by simp [reductions]
        obtain ⟨zs, step, q⟩ := reductions_perm p.symm _ cut
        refine ⟨zs, step, ?_⟩
        rw [←transport zs step, grundy_perm _ _ _ (List.Perm.cons 1 q.symm),
          grundy_perm _ _ _ (List.Perm.swap 0 1 ws),
          grundy_perm _ _ _ (List.Perm.cons 0 p.symm)]
    · exact ⟨ys, step, (transport ys step).symm⟩
  · rintro ⟨ys, step, rfl⟩
    exact ⟨1 :: ys, by simp [reductions, step], transport ys step⟩
termination_by xs.sum
decreasing_by assumption

/-- Holding the number of deletions fixed, threshold padding preserves
a whole row even with an arbitrarily large free heap. -/
theorem grundy_pad_whole_row (r : Nat) (xs : List Nat) (cap : hardCount xs ≤ r) :
    ∀ x, grundy (r+1) (1 :: x :: xs) = grundy r (x :: xs) :=
  fun x => grundy_pad_unit_near r (x :: xs) (by simp only [hardCount]; split <;> omega)

theorem grundy_pad_units_near (r t : Nat) (xs : List Nat) (cap : hardCount xs ≤ r+1) :
    grundy (r+t) (List.replicate t 1 ++ xs) = grundy r xs := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ, List.cons_append, Nat.add_succ,
      grundy_pad_unit_near (r+t) _ (by rw [hardCount_unit_prefix]; omega), ih]

theorem grundy_pad_whole_row_many (r t : Nat) (xs : List Nat) (cap : hardCount xs ≤ r) :
    ∀ x, grundy (r+t) (List.replicate t 1 ++ x :: xs) = grundy r (x :: xs) :=
  fun x => grundy_pad_units_near r t (x :: xs) (by simp only [hardCount]; split <;> omega)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32768 in
/-- The allowance of one further nonunit heap is optimal in general. -/
theorem two_excess_hard_heaps_padding_failure :
    grundy 1 [2,2,2] = 2 ∧ grundy 2 [1,2,2,2] = 3 := by
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32768 in
/-- Fixed-threshold padding can change a complete row already at the
first legal cut with a single fixed nonunit heap. -/
theorem fixed_threshold_row_initial_failure :
    grundy 1 [2,3] = 4 ∧ grundy 1 [1,1,2,3] = 0 := by
  decide +kernel

#print axioms grundy_pad_unit_near
#print axioms grundy_pad_whole_row_many
#print axioms two_excess_hard_heaps_padding_failure
#print axioms fixed_threshold_row_initial_failure

end GalesNim.Threshold
