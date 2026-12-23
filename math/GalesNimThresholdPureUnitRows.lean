module

public import GalesNimThresholdNearPadding

@[expose] public section
namespace GalesNim.Threshold

open Finset

theorem mex_image_flip_with_miss (A : Finset Nat) :
    mex (insert (mex A) (A.image flipParity)) = flipParity (mex A) := by
  let a := mex A
  have ne : flipParity a ≠ a := by unfold flipParity; split <;> omega
  apply mex_eq_iff.mpr
  refine ⟨?_, ?_⟩
  · rw [mem_insert, mem_image_flipParity, flipParity_twice]
    exact fun h => h.elim ne (mex_not_mem A)
  · intro z below
    by_cases same : z = a
    · exact mem_insert.mpr (Or.inl same)
    · apply mem_insert_of_mem
      rw [mem_image_flipParity]
      apply mem_of_lt_mex
      change z < flipParity a at below
      change flipParity z < a
      unfold flipParity at below ⊢
      split at below <;> split <;> omega

private theorem zero_count_reductions {xs : List Nat} (h : positiveCount xs = 0) :
    reductions xs = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have zero : x = 0 := by simp only [positiveCount] at h; split at h <;> omega
    subst x
    simp [positiveCount] at h
    simp [reductions, ih h]

theorem grundy_without_cutoff_mex (xs : List Nat) :
    grundy 0 xs = mex (optionValues 0 xs) := by
  by_cases empty : positiveCount xs = 0
  · rw [grundy_at_terminal empty.le]
    symm
    exact mex_eq_zero_iff _ |>.mpr (by simp [optionValues, zero_count_reductions empty])
  · exact grundy_at_live (by omega)

theorem grundy_without_cutoff_add_unit (xs : List Nat) :
    grundy 0 (1 :: xs) = flipParity (grundy 0 xs) := by
  have opts : optionValues 0 (1 :: xs) =
      insert (grundy 0 xs) ((optionValues 0 xs).image flipParity) := by
    ext v
    rw [mem_optionValues, mem_insert, mem_image_flipParity, mem_optionValues]
    simp only [reductions, List.range_one, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.mem_map]
    constructor
    · rintro ⟨_, rfl | ⟨ys, step, rfl⟩, read⟩
      · exact Or.inl (read.symm.trans (grundy_zero_cons 0 xs))
      · have smaller := reductions_sum_lt step
        have value := grundy_without_cutoff_add_unit ys
        rw [value] at read
        exact Or.inr ⟨ys, step, by rw [←read, flipParity_twice]⟩
    · rintro (rfl | ⟨ys, step, read⟩)
      · exact ⟨0 :: xs, Or.inl rfl, grundy_zero_cons 0 xs⟩
      · have smaller := reductions_sum_lt step
        exact ⟨1 :: ys, Or.inr ⟨ys, step, rfl⟩,
          (grundy_without_cutoff_add_unit ys).trans (by rw [read, flipParity_twice])⟩
  rw [grundy_without_cutoff_mex (1 :: xs), opts, grundy_without_cutoff_mex xs]
  exact mex_image_flip_with_miss _
termination_by xs.sum
decreasing_by all_goals exact reductions_sum_lt ‹_›

theorem grundy_one_ordinary_heap (x : Nat) : grundy 0 [x] = x := by
  rw [grundy_without_cutoff_mex, mex_eq_iff]
  have read (z : Nat) (lt : z<x) : grundy 0 [z] = z := grundy_one_ordinary_heap z
  simp only [mem_optionValues, reductions, List.map_nil, List.append_nil,
    List.mem_map, List.mem_range]
  refine ⟨?_, fun z lt => ⟨[z], ⟨z, lt, rfl⟩, read z lt⟩⟩
  rintro ⟨_, ⟨z, lt, rfl⟩, eq⟩
  exact (Nat.ne_of_lt lt) ((read z lt).symm.trans eq)
termination_by x
decreasing_by assumption

theorem grundy_ordinary_unit_prefix (x b : Nat) :
    grundy 0 (List.replicate b 1 ++ [x]) = if b%2=0 then x else flipParity x := by
  induction b with
  | zero => simp [grundy_one_ordinary_heap]
  | succ b ih =>
    rw [List.replicate_succ, List.cons_append, grundy_without_cutoff_add_unit, ih]
    by_cases even : b%2=0
    · rw [ite_eq_left even, ite_eq_right (by omega : ¬ (b+1)%2=0)]
    · rw [ite_eq_right even, flipParity_twice, ite_eq_left (by omega : (b+1)%2=0)]

/-- When the fixed heaps are all unit heaps, the entire row depends on
the parity of the number of remaining deletions in the fixed part. -/
theorem grundy_pure_unit_row {r b : Nat} (legal : r≤b) (x : Nat) :
    grundy r (List.replicate b 1 ++ [x]) =
      if (b-r)%2=0 then x else flipParity x := by
  have cap : hardCount (List.replicate (b-r) 1 ++ [x]) ≤ 0+1 := by
    rw [hardCount_unit_prefix]
    simp only [hardCount]
    split <;> omega
  have reduce := grundy_pad_units_near 0 r (List.replicate (b-r) 1 ++ [x]) cap
  rw [Nat.zero_add, ←List.append_assoc, ←List.replicate_add,
    show r+(b-r)=b by omega] at reduce
  rw [reduce, grundy_ordinary_unit_prefix]

theorem grundy_pure_unit_row_two {r b : Nat} (legal : r≤b) (x : Nat) :
    grundy r (List.replicate (b+2) 1 ++ [x]) =
      grundy r (List.replicate b 1 ++ [x]) := by
  rw [grundy_pure_unit_row (by omega : r≤b+2), grundy_pure_unit_row legal]
  rw [show (b+2-r)%2=(b-r)%2 by omega]

#print axioms grundy_pure_unit_row
#print axioms grundy_pure_unit_row_two

end GalesNim.Threshold
