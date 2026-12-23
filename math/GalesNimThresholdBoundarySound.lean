module
public import GalesNimThresholdBoundaryBox
public import GalesNimThresholdBoundaryMenu

@[expose] public section
namespace GalesNim.Threshold.Boundary

/-- Test the truncated mex equation using only the proposed table. -/
def lowCheck (F : Nat → Nat → List Nat → Nat) (k u : Nat) (xs : List Nat) : Bool :=
  F k u xs == lowMex (lowMenu F k u xs)

/-- An equation test on sorted positive tails suffices. Lowering a two to one
decreases `k`, and a surviving tail move decreases the tail sum even after
sorting. A clearing move needs no table entry. -/
theorem lowSound {b : List Nat} (len : 2 ≤ b.length) {K : Nat → Prop}
    (down : ∀ k, K k → 0 < k → K (k-1)) (F : Nat → Nat → List Nat → Nat)
    (symm : ∀ k u xs ys, xs.Perm ys → F k u xs = F k u ys)
    (test : ∀ k, K k → ∀ u xs, Box b xs → lowCheck F k u xs = true)
    (k : Nat) (bound : K k) (u : Nat) (xs : List Nat) (inside : Box b xs) :
    lowTwo k u xs = F k u xs := by
  have size : 2 ≤ xs.length := by rw [inside.2.2.length_eq]; exact len
  have eq : F k u xs = lowMex (lowMenu F k u xs) := eq_of_beq (test k bound u xs inside)
  rw [lowTwo_eq k u xs size inside.2.1, eq]
  apply congrArg lowMex
  unfold lowMenu
  apply congrArg₂ List.append
  · refine congrArg₂ List.append ?_ rfl
    by_cases h : 0 < k
    · rw [ite_eq_left h, ite_eq_left h, lowSound len down F symm test (k-1) (down k bound h) (u+1) xs inside]
    · rw [ite_eq_right h, ite_eq_right h]
  · apply List.map_congr_left
    intro ys move
    by_cases clear : ys.contains 0
    · rw [ite_eq_left clear, ite_eq_left clear]
    rw [ite_eq_right clear, ite_eq_right clear]
    have positive : ∀ y ∈ ys, 0 < y := by
      intro y hy
      apply Nat.pos_of_ne_zero
      rintro rfl
      exact clear (List.contains_iff_mem.mpr hy)
    obtain ⟨zs, sub, perm⟩ := inside.shrink move positive
    have lower : zs.sum < xs.sum := by rw [← perm.sum_nat]; exact reductions_sum_lt move
    exact (lowTwo_perm k u perm).trans
      ((lowSound len down F symm test k bound u zs sub).trans (symm k u ys zs perm).symm)
termination_by k + xs.sum
decreasing_by all_goals omega

#print axioms lowSound

end GalesNim.Threshold.Boundary
