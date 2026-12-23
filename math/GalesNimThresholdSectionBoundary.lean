module

public import GalesNimThresholdPairXor

@[expose] public section
namespace GalesNim.Threshold

open Finset

def heapXor : List Nat → Nat
  | [] => 0
  | x :: xs => x ^^^ heapXor xs

theorem reductions_xor_ne {xs ys : List Nat} (step : ys ∈ reductions xs) :
    heapXor ys ≠ heapXor xs := by
  induction xs generalizing ys with
  | nil => simp [reductions] at step
  | cons x xs ih =>
    simp only [reductions, List.mem_append, List.mem_map, List.mem_range] at step
    rcases step with ⟨v, lt, rfl⟩ | ⟨zs, move, rfl⟩
    · intro eq
      exact lt.ne (xor_fixed_right_injective (heapXor xs) eq)
    · intro eq
      change x^^^heapXor zs = x^^^heapXor xs at eq
      rw [Nat.xor_comm x (heapXor zs), Nat.xor_comm x (heapXor xs)] at eq
      exact ih move (xor_fixed_right_injective x eq)

theorem reductions_xor_covers {xs : List Nat} {v : Nat} (below : v<heapXor xs) :
    ∃ ys ∈ reductions xs, heapXor ys=v := by
  induction xs generalizing v with
  | nil => simp [heapXor] at below
  | cons x xs ih =>
    change v < x^^^heapXor xs at below
    rcases Nat.lt_xor_cases below with l|r
    · refine ⟨(v^^^heapXor xs)::xs, by simp [reductions,l], ?_⟩
      exact xor_cancel_suffix v _
    · obtain ⟨ys, move, eq⟩ := ih r
      refine ⟨x::ys, by simp [reductions,move], ?_⟩
      change x^^^heapXor ys=v
      rw [eq,Nat.xor_comm x,xor_cancel_suffix]

theorem grundy_ordinary_xor (xs : List Nat) : grundy 0 xs=heapXor xs := by
  rw [grundy_without_cutoff_mex,mex_eq_iff]
  refine ⟨?_,?_⟩
  · rw [mem_optionValues]
    rintro ⟨ys,move,eq⟩
    rw [grundy_ordinary_xor ys] at eq
    exact reductions_xor_ne move eq
  · intro v below
    obtain ⟨ys,move,eq⟩ := reductions_xor_covers below
    exact mem_optionValues.mpr ⟨ys,move,(grundy_ordinary_xor ys).trans eq⟩
termination_by xs.sum
decreasing_by all_goals exact reductions_sum_lt ‹_›

def shiftHeaps (xs : List Nat) : List Nat := xs.map (·-1)

theorem reductions_shift_or_clear {xs ys : List Nat} (step : ys ∈ reductions xs) :
    positiveCount ys+1=positiveCount xs ∨
      (positiveCount ys=positiveCount xs ∧ shiftHeaps ys ∈ reductions (shiftHeaps xs)) := by
  induction xs generalizing ys with
  | nil => simp [reductions] at step
  | cons x xs ih =>
    simp only [reductions,List.mem_append,List.mem_map,List.mem_range] at step
    rcases step with ⟨v,lt,rfl⟩ | ⟨zs,next,rfl⟩
    · have pos : x≠0 := by omega
      by_cases z : v=0
      · exact Or.inl (by simp [positiveCount,pos,z])
      · exact Or.inr ⟨by simp [positiveCount,pos,z],by
          simp [shiftHeaps,reductions,show v-1<x-1 by omega]⟩
    · rcases ih next with cleared | ⟨remain,move⟩
      · exact Or.inl (by simp only [positiveCount]; omega)
      · exact Or.inr ⟨by simp [positiveCount,remain],by simpa [shiftHeaps] using
          (show (x-1) :: shiftHeaps zs ∈ reductions ((x-1) :: shiftHeaps xs) by simp [reductions,move])⟩

theorem reductions_shift_lift {xs zs : List Nat} (step : zs ∈ reductions (shiftHeaps xs)) :
    ∃ ys ∈ reductions xs, positiveCount ys=positiveCount xs ∧ shiftHeaps ys=zs := by
  induction xs generalizing zs with
  | nil => simp [reductions,shiftHeaps] at step
  | cons x xs ih =>
    change zs ∈ reductions ((x-1) :: shiftHeaps xs) at step
    simp only [reductions,List.mem_append,List.mem_map,List.mem_range] at step
    rcases step with ⟨v,lt,rfl⟩ | ⟨ws,next,rfl⟩
    · exact ⟨(v+1)::xs,by simp [reductions,show v+1<x by omega],
        by simp [positiveCount,show x≠0 by omega],by simp [shiftHeaps]⟩
    · obtain ⟨ys,move,count,eq⟩ := ih next
      exact ⟨x::ys,by simp [reductions,move],by simp [positiveCount,count],
        by simpa [shiftHeaps] using congrArg (List.cons (x-1)) eq⟩

private theorem has_clearing_reduction {xs : List Nat} (live : 0<positiveCount xs) :
    ∃ ys∈reductions xs, positiveCount ys+1=positiveCount xs := by
  induction xs with
  | nil => simp [positiveCount] at live
  | cons x xs ih =>
    by_cases zero : x=0
    · subst x
      obtain ⟨ys,move,size⟩ := ih (by simpa [positiveCount] using live)
      exact ⟨0::ys,by simp [reductions,move],by simpa [positiveCount] using size⟩
    · exact ⟨0::xs,by simp [reductions,show 0<x by omega],by simp [positiveCount,zero]⟩

/-- On the last deletion layer, move values are zero for a clearing
move and the shifted ordinary Nim values for all other moves. -/
theorem grundy_last_deletion (r : Nat) (xs : List Nat) (size : positiveCount xs=r+1) :
    grundy r xs=1+heapXor (shiftHeaps xs) := by
  rw [grundy_at_live (by omega),mex_eq_iff]
  refine ⟨?_,?_⟩
  · rw [mem_optionValues]
    rintro ⟨ys,move,eq⟩
    rcases reductions_shift_or_clear move with clears | ⟨count,shifts⟩
    · rw [grundy_at_terminal (by omega)] at eq
      omega
    · have read := grundy_last_deletion r ys (count.trans size)
      rw [read,Nat.add_right_inj] at eq
      exact reductions_xor_ne shifts eq
  · intro v below
    rw [mem_optionValues]
    by_cases zero : v=0
    · subst v
      obtain ⟨ys,move,clears⟩ := has_clearing_reduction (by omega : 0<positiveCount xs)
      exact ⟨ys,move,grundy_at_terminal (by omega)⟩
    · have small : v-1<heapXor (shiftHeaps xs) := by omega
      obtain ⟨zs,move,eq⟩ := reductions_xor_covers small
      obtain ⟨ys,step,count,shift⟩ := reductions_shift_lift move
      have read := grundy_last_deletion r ys (count.trans size)
      exact ⟨ys,step,by rw [read,shift,eq]; omega⟩
termination_by xs.sum
decreasing_by all_goals exact reductions_sum_lt ‹_›

#print axioms grundy_ordinary_xor
#print axioms grundy_last_deletion

end GalesNim.Threshold
