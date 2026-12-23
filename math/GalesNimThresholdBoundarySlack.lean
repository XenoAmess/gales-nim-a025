module
public import GalesNimThresholdBoundaryClass
import all GalesNimThresholdSectionBoundary

@[expose] public section
namespace GalesNim.Threshold.Boundary

/-- Remove a single stone from each positive heap, leaving zero heaps in place. -/
def residual (xs : List Nat) : Nat := heapXor (shiftHeaps xs)

theorem slack_one {r : Nat} {xs : List Nat} (size : positiveCount xs = r+1) :
    grundy r xs = residual xs + 1 :=
  (grundy_last_deletion r xs size).trans (Nat.add_comm _ _)

/-- A constant terminal label deletes precisely that label from the increasing
enumeration of values in the last live layer. -/
theorem g_slack_one (c : Nat) {r : Nat} {xs : List Nat} (size : positiveCount xs = r+1) :
    g c r xs = if residual xs < c then residual xs else residual xs + 1 := by
  rw [g_at_live c (by omega), mex_eq_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_gOptions]
    rintro ⟨ys, move, eq⟩
    rcases reductions_shift_or_clear move with clear | ⟨count, step⟩
    · rw [g_at_terminal c (by omega)] at eq
      split at eq <;> omega
    · have ne : residual ys ≠ residual xs := reductions_xor_ne step
      rw [g_slack_one c (count.trans size)] at eq
      split_ifs at eq <;> omega
  · intro v below
    rw [mem_gOptions]
    by_cases same : v = c
    · obtain ⟨ys, move, clear⟩ := has_clearing_reduction (by omega : 0 < positiveCount xs)
      exact ⟨ys, move, (g_at_terminal c (by omega)).trans same.symm⟩
    · let t := if v < c then v else v-1
      have lt : t < residual xs := by
        unfold t
        split at below <;> split <;> omega
      obtain ⟨zs, step, eq⟩ := reductions_xor_covers (xs := shiftHeaps xs) lt
      obtain ⟨ys, move, count, lift⟩ := reductions_shift_lift step
      have ey : residual ys = t := by rw [residual, lift, eq]
      refine ⟨ys, move, ?_⟩
      rw [g_slack_one c (count.trans size), ey]
      unfold t
      split_ifs <;> omega
termination_by xs.sum
decreasing_by all_goals exact reductions_sum_lt move

/-- A clearing move from slack two never leads to ordinary value zero.
All other moves are precisely the reductions of the shifted position. -/
theorem slack_two_zero {r : Nat} {xs : List Nat} (size : positiveCount xs = r+2) :
    grundy r xs = 0 ↔ residual xs = 0 := by
  rw [grundy_zero_iff (by omega : r < positiveCount xs)]
  constructor
  · intro lose
    by_contra h
    have low : 0 < heapXor (shiftHeaps xs) := Nat.pos_of_ne_zero h
    obtain ⟨zs, step, eq⟩ := reductions_xor_covers low
    obtain ⟨ys, move, count, lift⟩ := reductions_shift_lift step
    have lower := slack_two_zero (count.trans size)
    exact lose ys move (lower.mpr (by rw [residual, lift, eq]))
  · intro eq ys move
    rcases reductions_shift_or_clear move with clear | ⟨count, step⟩
    · rw [slack_one (r := r) (xs := ys) (by omega)]
      omega
    · have same := slack_two_zero (count.trans size)
      intro zero
      exact reductions_xor_ne step ((same.mp zero).trans eq.symm)
termination_by xs.sum
decreasing_by all_goals exact reductions_sum_lt move

#print axioms slack_one
#print axioms g_slack_one
#print axioms slack_two_zero

end GalesNim.Threshold.Boundary
