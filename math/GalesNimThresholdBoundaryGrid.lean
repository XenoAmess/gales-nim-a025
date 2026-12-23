module

public import GalesNimThresholdBoundaryValue
import all GalesNimThresholdTwosMenu

@[expose] public section
namespace GalesNim.Threshold.Boundary

open Finset

def gridPos (r s j : Nat) : List Nat := List.replicate j 2 ++ List.replicate (r+s-j) 1

def grid (c : Option Nat) (r s j : Nat) : Option Nat :=
  value r (fun _ => c) (gridPos r s j)

theorem gridPos_positiveCount {r s j : Nat} (hj : j ≤ r+s) :
    positiveCount (gridPos r s j) = r+s := by
  have units := positiveCount_repeat (r+s-j) 1 (by decide) []
  simp only [List.append_nil, positiveCount, Nat.add_zero] at units
  rw [gridPos, positiveCount_repeat _ _ (by decide), units]
  omega

theorem gridPos_sum {r s j : Nat} (hj : j ≤ r+s) :
    (gridPos r s j).sum = r+s+j := by
  simp only [gridPos, List.sum_append, List.sum_replicate_nat, Nat.mul_one]
  omega

theorem gridPos_sum_sub {r s j : Nat} (hj : j ≤ r+s) :
    (gridPos r s j).sum-r = s+j := by rw [gridPos_sum hj]; omega

theorem grid_zero (c : Option Nat) {r j : Nat} (hj : j ≤ r) : grid c r 0 j = c := by
  apply value_stop
  rw [gridPos_positiveCount (by simpa only [Nat.add_zero] using hj), Nat.add_zero]

private theorem const_perm (c : Option Nat) {r : Nat} {xs ys : List Nat} (p : xs.Perm ys) :
    value r (fun _ => c) xs = value r (fun _ => c) ys :=
  value_perm (fun _ => rfl) p

/-- Collapse each repeated block by permutation. The two-heap block
contributes both ways of reducing a two, while the unit block contributes one. -/
private theorem block_values (c : Option Nat) (r j u v : Nat) (hu : 0 < u) :
    v ∈ values r (fun _ => c) (List.replicate j 2 ++ List.replicate u 1) ↔
      value r (fun _ => c) (List.replicate j 2 ++ List.replicate (u-1) 1) = some v ∨
      (0 < j ∧ (value r (fun _ => c) (List.replicate (j-1) 2 ++ List.replicate (u+1) 1) = some v ∨
        value r (fun _ => c) (List.replicate (j-1) 2 ++ List.replicate u 1) = some v)) := by
  let B := fun _ : List Nat => c
  have unitZero : value r B (List.replicate j 2 ++ 0 :: List.replicate (u-1) 1) =
      value r B (List.replicate j 2 ++ List.replicate (u-1) 1) := by
    rw [const_perm c (List.perm_middle (a := 0) (l₁ := List.replicate j 2) (l₂ := List.replicate (u-1) 1)),
      value_const_zero_cons]
  have twoOne : value r B (1 :: (List.replicate (j-1) 2 ++ List.replicate u 1)) =
      value r B (List.replicate (j-1) 2 ++ List.replicate (u+1) 1) := by
    rw [List.replicate_succ]
    exact const_perm c (List.perm_middle (a := 1) (l₁ := List.replicate (j-1) 2) (l₂ := List.replicate u 1)).symm
  have unitCase :
      (∃ ys ∈ reductions (List.replicate u 1), value r B (List.replicate j 2 ++ ys) = some v) ↔
      value r B (List.replicate j 2 ++ List.replicate (u-1) 1) = some v := by
    let P (ys : List Nat) := value r B (List.replicate j 2 ++ ys) = some v
    have rule := reductions_replicate_iff (n := u) (h := 1) (tail := []) (P := P)
      (fun _ _ p => by unfold P; rw [const_perm c (p.append_left (List.replicate j 2))])
    have simple : (∃ ys ∈ reductions (List.replicate u 1), P ys) ↔
        (0 < u ∧ ∃ t < 1, P (t :: List.replicate (u-1) 1)) := by
      simpa [reductions] using rule
    rw [simple]
    change (0 < u ∧ ∃ t < 1, value r B (List.replicate j 2 ++ t :: List.replicate (u-1) 1) = some v) ↔ _
    simp only [hu, true_and, Nat.lt_one_iff, exists_eq_left, unitZero]
  have twoCase :
      (0 < j ∧ ∃ t < 2, value r B (t :: (List.replicate (j-1) 2 ++ List.replicate u 1)) = some v) ↔
      (0 < j ∧ (value r B (List.replicate (j-1) 2 ++ List.replicate (u+1) 1) = some v ∨
        value r B (List.replicate (j-1) 2 ++ List.replicate u 1) = some v)) := by
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨t, small, eq⟩
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · exact Or.inr ((value_const_zero_cons c r _).symm.trans eq)
      · exact Or.inl (twoOne.symm.trans eq)
    · rintro (one | zero)
      · exact ⟨1, by decide, twoOne.trans one⟩
      · exact ⟨0, by decide, (value_const_zero_cons c r _).trans zero⟩
  rw [mem_values, reductions_replicate_iff (fun _ _ p => by rw [const_perm c p])]
  change (0 < j ∧ ∃ t < 2, value r B (t :: (List.replicate (j-1) 2 ++ List.replicate u 1)) = some v) ∨
     (∃ ys ∈ reductions (List.replicate u 1), value r B (List.replicate j 2 ++ ys) = some v) ↔ _
  rw [unitCase, twoCase]
  exact or_comm

theorem grid_base (c : Option Nat) (r s : Nat) :
    grid c r (s+1) 0 = some (mex (([grid c r s 0].filterMap id).toFinset)) := by
  have live : r < positiveCount (gridPos r (s+1) 0) := by
    rw [gridPos_positiveCount (by omega)]
    omega
  unfold grid
  rw [value_live _ live]
  congr 2
  ext v
  unfold gridPos
  rw [block_values c r 0 (r+(s+1)-0) v (by omega)]
  simp [List.mem_filterMap, eq_comm]

theorem grid_step (c : Option Nat) {r j : Nat} (hj : j+1 ≤ r) (s : Nat) :
    grid c r (s+1) (j+1) =
      some (mex (([grid c r (s+1) j, grid c r s j, grid c r s (j+1)].filterMap id).toFinset)) := by
  have live : r < positiveCount (gridPos r (s+1) (j+1)) := by
    rw [gridPos_positiveCount (by omega)]
    omega
  let u := r+(s+1)-(j+1)
  have positive : 0 < u := by omega
  have unitsKeep : u+1 = r+(s+1)-j := by omega
  have unitsClear : u = r+s-j := by omega
  have unitsDrop : u-1 = r+s-(j+1) := by omega
  unfold grid
  rw [value_live _ live]
  congr 2
  ext v
  unfold gridPos
  rw [block_values c r (j+1) u v positive]
  simp only [Nat.succ_sub_one, Nat.zero_lt_succ, true_and]
  rw [unitsDrop, unitsKeep, unitsClear]
  simp [List.mem_filterMap, eq_comm, or_comm, or_left_comm, or_assoc]

#print axioms gridPos_positiveCount
#print axioms gridPos_sum
#print axioms grid_zero
#print axioms grid_base
#print axioms grid_step

end GalesNim.Threshold.Boundary
