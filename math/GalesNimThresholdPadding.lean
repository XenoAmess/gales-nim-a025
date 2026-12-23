module

public import GalesNimThresholdUnitParity

@[expose] public section
namespace GalesNim.Threshold

open Finset

def hardCount : List Nat → Nat
  | [] => 0
  | x :: xs => hardCount xs + if 1 < x then 1 else 0

theorem hardCount_perm {xs ys : List Nat} (p : xs.Perm ys) : hardCount xs = hardCount ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [hardCount, ih]
  | swap => simp only [hardCount]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem reductions_hardCount_le {xs ys : List Nat} (step : ys ∈ reductions xs) :
    hardCount ys ≤ hardCount xs := by
  induction xs generalizing ys with
  | nil => simp [reductions] at step
  | cons x xs ih =>
    simp only [reductions, List.mem_append, List.mem_map, List.mem_range] at step
    rcases step with ⟨z, lt, rfl⟩ | ⟨zs, next, rfl⟩
    · simp only [hardCount]
      split <;> split <;> omega
    · have le := ih next
      simp only [hardCount]; omega

private theorem unit_heap_exists {xs : List Nat} (room : hardCount xs < positiveCount xs) :
    ∃ ws, xs.Perm (1 :: ws) := by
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

/-- Increase the stopping threshold and insert a unit heap together.
Once the threshold can already hold all nonunit heaps, this preserves SG. -/
theorem grundy_pad_unit (r : Nat) (xs : List Nat) (cap : hardCount xs ≤ r) :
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
    exact grundy_pad_unit r ys ((reductions_hardCount_le step).trans cap)
  constructor
  · rintro ⟨ys, step, rfl⟩
    simp only [reductions, List.range_one, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.mem_map] at step
    rcases step with rfl | ⟨ys, step, rfl⟩
    · obtain ⟨ws, p⟩ := unit_heap_exists (by omega : hardCount xs < positiveCount xs)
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

theorem hardCount_unit_prefix (t : Nat) (xs : List Nat) :
    hardCount (List.replicate t 1 ++ xs) = hardCount xs := by
  induction t with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, hardCount, ih]

theorem grundy_pad_units (r t : Nat) (xs : List Nat) (cap : hardCount xs ≤ r) :
    grundy (r+t) (List.replicate t 1 ++ xs) = grundy r xs := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have bound := hardCount_unit_prefix t xs
    rw [List.replicate_succ, List.cons_append, Nat.add_succ,
      grundy_pad_unit (r+t) _ (by omega), ih]

#print axioms grundy_pad_unit
#print axioms grundy_pad_units

end GalesNim.Threshold
