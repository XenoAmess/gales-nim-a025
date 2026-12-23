module

public import GalesNimThresholdCompression

@[expose] public section
namespace GalesNim.Threshold

theorem compactSlack_le_original (M s : Nat) : compactSlack M s ≤ s := by
  unfold compactSlack
  split <;> omega

/-- Compression never increases the count of unit heaps. This allows
a memoized evaluator to normalize each child before recursive descent. -/
theorem normalized_units_le_original (r b : Nat) (core : List Nat) :
    let c := hardCount core
    let b₀ := min r c + compactSlack (hardMass core) (c+b-r) - c
    b₀ ≤ b := by
  dsimp only
  have le := compactSlack_le_original (hardMass core) (hardCount core+b-r)
  have left := Nat.min_le_left r (hardCount core)
  have right := Nat.min_le_right r (hardCount core)
  omega

private theorem prefix_stone_count (m : Nat) (xs : List Nat) :
    (List.replicate m 1 ++ xs).sum = xs.sum+m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, List.sum_cons, ih]
    omega

theorem normalized_child_decreases {r b : Nat} {core parent : List Nat}
    (step : List.replicate b 1 ++ core ∈ reductions parent) :
    let c := hardCount core
    let b₀ := min r c + compactSlack (hardMass core) (c+b-r) - c
    (List.replicate b₀ 1 ++ core).sum < parent.sum := by
  dsimp only
  rw [prefix_stone_count]
  have small := reductions_sum_lt step
  rw [prefix_stone_count] at small
  have le := normalized_units_le_original r b core
  omega

/-- For a given original threshold, normalizing descendants never creates
a second threshold for the same multiset of nonunit heaps. -/
theorem normalized_threshold_child {r c d : Nat} (step : d≤c) :
    min (min r c) d = min r d := by omega

/-- The evaluator computes a candidate winning target on the original
board with the selected heap removed. The original heap remains the
legal upper bound, independent of compression. -/
theorem bounded_nonunit_winning_move_iff {r b x y : Nat} {left right : List Nat}
    (live : r < positiveCount ((List.replicate b 1 ++ left) ++ x :: right))
    (coreCount : positiveCount (left ++ right) = hardCount (left ++ right)) :
    (y<x ∧ grundy r ((List.replicate b 1 ++ left) ++ y :: right) = 0) ↔
      y<x ∧ y = boundedGrundy r b (left ++ right) := by
  rw [winning_move_iff live, boundedGrundy_correct coreCount, List.append_assoc]
  have count := positiveCount_perm (List.perm_middle
    (a:=x) (l₁:=List.replicate b 1 ++ left) (l₂:=right))
  have front : r < positiveCount (x :: ((List.replicate b 1 ++ left) ++ right)) := by
    omega
  simp only [positiveCount, List.append_assoc, positiveCount_unit_prefix] at front
  split at front <;> omega

/-- A unit heap can only clear. Test that move by evaluating the board
with one fewer unit heap under the original threshold. -/
theorem bounded_unit_winning_iff {r b : Nat} {core : List Nat}
    (live : r < positiveCount (List.replicate (b+1) 1 ++ core))
    (coreCount : positiveCount core = hardCount core) :
    grundy r (0 :: (List.replicate b 1 ++ core)) = 0 ↔ boundedGrundy r b core = 0 := by
  rw [grundy_zero_cons, boundedGrundy_correct coreCount]
  rw [positiveCount_unit_prefix] at live
  omega

#print axioms normalized_child_decreases
#print axioms normalized_threshold_child
#print axioms bounded_nonunit_winning_move_iff
#print axioms bounded_unit_winning_iff

end GalesNim.Threshold
