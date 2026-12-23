module
public import GalesNimThresholdBoundarySwap
public import GalesNimThresholdSectionBoundary

@[expose] public section
namespace GalesNim.Threshold.Boundary

private theorem hard_le_positive (xs : List Nat) : hardCount xs ≤ positiveCount xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [hardCount, positiveCount]
    split <;> split <;> omega

private theorem one_hard_drop {xs ys : List Nat} (step : ys ∈ reductions xs) :
    hardCount xs ≤ hardCount ys+1 := by
  induction xs generalizing ys with
  | nil => simp [reductions] at step
  | cons x xs ih =>
    simp only [reductions, List.mem_append, List.mem_map, List.mem_range] at step
    rcases step with ⟨_, _, rfl⟩ | ⟨zs, next, rfl⟩
    · simp only [hardCount]
      split <;> split <;> omega
    · have smaller := ih next
      simp only [hardCount]
      omega

private theorem xor_units_lt_two {xs : List Nat} (pure : hardCount xs = 0) : heapXor xs < 2 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have no : ¬ 1 < x := by
      intro big
      rw [hardCount, ite_eq_left big] at pure
      omega
    have tail : hardCount xs = 0 := by simpa only [hardCount, ite_eq_right no, Nat.add_zero] using pure
    change x^^^heapXor xs < 2^1
    exact Nat.xor_lt_two_pow (show x < 2^1 by omega) (ih tail)

private theorem swap01_lt_two {v : Nat} (small : v < 2) : swap01 v < 2 := by
  unfold swap01
  split_ifs <;> omega

/-- With exactly one hard heap, either low xor is realizable by a
    move leaving only unit or empty heaps. -/
private theorem one_hard_low {xs : List Nat} (once : hardCount xs = 1) {v : Nat} (low : v < 2) :
    ∃ ys ∈ reductions xs, hardCount ys = 0 ∧ heapXor ys = v := by
  induction xs generalizing v with
  | nil => simp [hardCount] at once
  | cons x xs ih =>
    by_cases hard : 1 < x
    · rw [hardCount, ite_eq_left hard] at once
      have pure : hardCount xs = 0 := by omega
      let z := v^^^heapXor xs
      have small : z < 2^1 := Nat.xor_lt_two_pow low (xor_units_lt_two pure)
      have move : z < x := by omega
      refine ⟨z :: xs, by simp [reductions, move], ?_, ?_⟩
      · simp [hardCount, pure, show ¬ 1 < z by omega]
      · exact xor_cancel_suffix v (heapXor xs)
    · rw [hardCount, ite_eq_right hard, Nat.add_zero] at once
      have small : v^^^x < 2^1 := Nat.xor_lt_two_pow low (show x < 2^1 by omega)
      obtain ⟨ys, move, pure, target⟩ := ih once small
      refine ⟨x :: ys, by simp [reductions, move], by simp [hardCount, hard, pure], ?_⟩
      change x^^^heapXor ys = v
      rw [target, Nat.xor_comm x (v^^^x), xor_cancel_suffix]

/-- The mex labelling for terminal value one agrees with ordinary Nim
    except on boards entirely made of unit or empty heaps. -/
theorem g_one_ordinary (xs : List Nat) :
    g 1 0 xs = if hardCount xs = 0 then swap01 (heapXor xs) else heapXor xs := by
  by_cases pure : hardCount xs = 0
  · rw [ite_eq_left pure, g_one_swap_near (r := 0) (by omega), grundy_ordinary_xor]
  have live : 0 < positiveCount xs :=
    (Nat.pos_of_ne_zero pure).trans_le (hard_le_positive xs)
  have descend (ys : List Nat) (step : ys ∈ reductions xs) :
      g 1 0 ys = if hardCount ys = 0 then swap01 (heapXor ys) else heapXor ys :=
    g_one_ordinary ys
  rw [ite_eq_right pure, g_at_live 1 live, mex_eq_iff]
  constructor
  · intro mem
    obtain ⟨ys, move, same⟩ := mem_gOptions.mp mem
    have value := descend ys move
    by_cases childPure : hardCount ys = 0
    · rw [ite_eq_left childPure] at value
      have drop := one_hard_drop move
      have once : hardCount xs = 1 := by omega
      have low : heapXor xs < 2 := by
        rw [← same, value]
        exact swap01_lt_two (xor_units_lt_two childPure)
      obtain ⟨zs, next, _, target⟩ := one_hard_low once low
      exact reductions_xor_ne next target
    · rw [ite_eq_right childPure] at value
      exact reductions_xor_ne move (value.symm.trans same)
  · intro v below
    obtain ⟨ys, move, target⟩ := reductions_xor_covers below
    have value := descend ys move
    by_cases childPure : hardCount ys = 0
    · have drop := one_hard_drop move
      have once : hardCount xs = 1 := by omega
      have low : v < 2 := target ▸ xor_units_lt_two childPure
      obtain ⟨zs, next, zsPure, opposite⟩ := one_hard_low once (swap01_lt_two low)
      have answer := descend zs next
      rw [ite_eq_left zsPure, opposite, swap01_twice] at answer
      exact mem_gOptions.mpr ⟨zs, next, answer⟩
    · rw [ite_eq_right childPure, target] at value
      exact mem_gOptions.mpr ⟨ys, move, value⟩
termination_by xs.sum
decreasing_by exact reductions_sum_lt step

theorem g_one_ordinary_units {xs : List Nat} (pure : hardCount xs = 0) :
    g 1 0 xs = swap01 (heapXor xs) := by rw [g_one_ordinary, ite_eq_left pure]

theorem g_one_ordinary_hard {xs : List Nat} (hard : 0 < hardCount xs) :
    g 1 0 xs = heapXor xs := by rw [g_one_ordinary, ite_eq_right (Nat.ne_of_gt hard)]

#print axioms g_one_ordinary
#print axioms g_one_ordinary_units
#print axioms g_one_ordinary_hard

end GalesNim.Threshold.Boundary
