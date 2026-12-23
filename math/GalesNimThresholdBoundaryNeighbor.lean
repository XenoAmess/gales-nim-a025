module
public import GalesNimThresholdBoundarySlack

@[expose] public section
namespace GalesNim.Threshold.Boundary
open Finset

/-- Only the first stopped layer matters for the zero set above it. -/
theorem adjacent_zero {r : Nat} {C : List Nat → Option Nat}
    (boundary : ∀ xs, positiveCount xs = r+1 → C xs ≠ some 0)
    (xs : List Nat) (legal : r+1 ≤ positiveCount xs) :
    value (r+1) C xs = some 0 ↔ grundy r xs = 0 := by
  by_cases last : positiveCount xs = r+1
  · rw [value_stop C last.le,slack_one last]
    exact iff_of_false (boundary _ last) (by omega)
  rw [value_live C (by omega), Option.some.injEq, mex_eq_zero_iff,mem_values,
    grundy_zero_iff (by omega)]
  push Not
  refine forall_congr' fun ys => forall_congr' fun step => not_congr ?_
  have h := reductions_positive_count_ge step
  exact adjacent_zero boundary ys (by omega)
termination_by xs.sum
decreasing_by exact reductions_sum_lt step

theorem adjacent_iff (r : Nat) (C : List Nat → Option Nat) :
    (∀ xs, r+1 ≤ positiveCount xs →
      (value (r+1) C xs = some 0 ↔ grundy r xs = 0)) ↔
    (∀ xs, positiveCount xs = r+1 → C xs ≠ some 0) := by
  refine ⟨?_,adjacent_zero⟩
  intro h xs last eq
  have hh := h xs last.ge
  rw [value_stop C last.le,eq,slack_one last] at hh
  exact Nat.succ_ne_zero _ (hh.mp rfl)

theorem misere_zero {r : Nat} {xs : List Nat} (legal : r+1 ≤ positiveCount xs) :
    g 1 (r+1) xs = 0 ↔ grundy r xs = 0 := by
  have h := adjacent_zero (C:=fun _ => some 1) (fun _ _ => by decide) xs legal
  rwa [value_g,Option.some.injEq] at h

/-- The ordinary solver at the preceding threshold returns every winning target. -/
theorem adjacent_winning {r x y : Nat} {xs : List Nat} {C : List Nat → Option Nat}
    (boundary : ∀ zs, positiveCount zs = r+1 → C zs ≠ some 0)
    (live : r+1 < positiveCount (x::xs)) :
    (y < x ∧ value (r+1) C (y::xs) = some 0) ↔ y < x ∧ y = grundy r xs := by
  have room : r+1 ≤ positiveCount (y::xs) := by
    simp only [positiveCount] at live ⊢
    split_ifs at * <;> omega
  rw [adjacent_zero boundary _ room]
  exact winning_head_iff (by omega)

theorem misere_winning {r x y : Nat} {xs : List Nat}
    (live : r+1 < positiveCount (x::xs)) :
    (y < x ∧ g 1 (r+1) (y::xs) = 0) ↔ y < x ∧ y = grundy r xs := by
  have h := adjacent_winning (y:=y) (C:=fun _ => some 1) (fun _ _ => by decide) live
  rwa [value_g,Option.some.injEq] at h

theorem misere_one {xs : List Nat} (pos : 1 ≤ positiveCount xs) :
    g 1 1 xs = 0 ↔ heapXor xs = 0 := by
  rw [misere_zero (r:=0) pos,grundy_ordinary_xor]

theorem residual_parity (xs : List Nat) :
    heapXor xs % 2 = (residual xs + positiveCount xs) % 2 := by
  unfold residual shiftHeaps
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,heapXor,positiveCount,Nat.xor_mod_two_eq]
    have h := @Nat.xor_mod_two_eq (x-1) (heapXor (List.map (·-1) xs))
    split <;> omega

#print axioms adjacent_zero
#print axioms adjacent_iff
#print axioms misere_zero
#print axioms adjacent_winning
#print axioms misere_winning
#print axioms misere_one
#print axioms residual_parity
end GalesNim.Threshold.Boundary
