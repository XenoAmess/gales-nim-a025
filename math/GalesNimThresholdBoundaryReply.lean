module
public import GalesNimThresholdBoundaryBudget
import all GalesNimThresholdTwosMenu

@[expose] public section
namespace GalesNim.Threshold.Boundary
open Finset

/-- Retain every value, including the tail successors in their original
order. The terms for deleting and shortening a two occur once, with
the actual multiplicity supplied by the input k+1. -/
def diagonalReply (c r : Nat) (xs : List Nat) (k : Nat) : Nat × Nat × Nat × List Nat :=
  (repeatTwo c r xs (k+1),
   repeatTwo c (r+1) xs k,
   repeatTwo c (r+1) (1::xs) k,
   (reductions xs).map (fun ys => repeatTwo c r ys (k+1)))

theorem diagonalReply_period (c r : Nat) (xs : List Nat) (k : Nat)
    (late : diagonalBudget r xs ≤ k) :
    diagonalReply c r xs k = diagonalReply c r xs (k+2) := by
  have clears : diagonalBudget (r+1) xs ≤ k := by
    unfold diagonalBudget at *
    omega
  have shorten : diagonalBudget (r+1) (1::xs) ≤ k := by
    simp [diagonalBudget,hardCount,positiveCount] at late ⊢
    omega
  have rest (ys : List Nat) (move : ys ∈ reductions xs) :
      repeatTwo c r ys (k+1) = repeatTwo c r ys (k+2+1) := by
    have h := reductions_sum_lt move
    have j := reductions_hardCount_le move
    have p := reductions_positive_count_le move
    exact repeat_period _ _ _ _ (by unfold diagonalBudget at *;omega)
  unfold diagonalReply
  exact congrArg₂ Prod.mk (repeat_period c r xs (k+1) (by omega))
    (congrArg₂ Prod.mk (repeat_period c (r+1) xs k clears)
      (congrArg₂ Prod.mk (repeat_period c (r+1) (1::xs) k shorten) (List.map_congr_left rest)))

theorem diagonalReply_targets (c r : Nat) (xs : List Nat) (k : Nat) :
    (diagonalReply c r xs k).2.1 =
      g c (r+(k+1)) (0 :: (List.replicate k 2 ++ xs)) ∧
    (diagonalReply c r xs k).2.2.1 =
      g c (r+(k+1)) (1 :: (List.replicate k 2 ++ xs)) := by
  simp only [diagonalReply,repeatTwo,g_zero_cons,show r+(k+1)=r+1+k by omega]
  exact ⟨trivial,g_perm c _ _ _ List.perm_middle⟩

theorem diagonalReply_moves {c r : Nat} {xs : List Nat} {k v : Nat} :
    (∃ ys ∈ reductions (List.replicate (k+1) 2 ++ xs), g c (r+(k+1)) ys = v) ↔
      v = (diagonalReply c r xs k).2.1 ∨
      v = (diagonalReply c r xs k).2.2.1 ∨ v ∈ (diagonalReply c r xs k).2.2.2 := by
  rw [reductions_replicate_iff (fun _ _ p => by rw [g_perm c _ _ _ p]),
    (diagonalReply_targets c r xs k).1,(diagonalReply_targets c r xs k).2]
  simp only [Nat.add_sub_cancel,diagonalReply,List.mem_map]
  constructor
  · rintro (⟨_,t,lt,eq⟩|⟨zs,step,eq⟩)
    · rcases (show t=0 ∨ t=1 by omega) with rfl|rfl
      · exact .inl eq.symm
      · exact .inr (.inl eq.symm)
    · exact .inr (.inr ⟨zs,step,eq⟩)
  · rintro (rfl|rfl|⟨zs,step,eq⟩)
    · exact .inl ⟨by omega,0,by decide,rfl⟩
    · exact .inl ⟨by omega,1,by decide,rfl⟩
    · exact .inr ⟨zs,step,eq⟩

def foldPair (B k : Nat) : Nat := if k<B then k else B+(k-B)%2

theorem foldPair_le (B k : Nat) : foldPair B k ≤ B+1 := by
  unfold foldPair;split <;> omega

private theorem fold_pair {α : Type} (F : Nat → α) (B : Nat)
    (p : ∀ i, B≤i → F i = F (i+2)) (k : Nat) : F k = F (foldPair B k) := by
  by_cases small : k<B+2
  · rw [show foldPair B k = k by unfold foldPair;split <;> omega]
  have eq : foldPair B k = foldPair B (k-2) := by unfold foldPair;split_ifs <;> omega
  rw [eq,←fold_pair F B p (k-2), p (k-2) (by omega),Nat.sub_add_cancel (by omega)]
termination_by k
decreasing_by omega

theorem compressed_value (c r : Nat) (xs : List Nat) (k : Nat) :
    repeatTwo c r xs k = repeatTwo c r xs (foldPair (diagonalBudget r xs) k) :=
  fold_pair _ _ (repeat_period c r xs) k

theorem compressed_reply (c r : Nat) (xs : List Nat) (k : Nat) :
    diagonalReply c r xs k = diagonalReply c r xs (foldPair (diagonalBudget r xs) k) :=
  fold_pair _ _ (diagonalReply_period c r xs) k

#print axioms diagonalReply_period
#print axioms diagonalReply_targets
#print axioms diagonalReply_moves
#print axioms foldPair_le
#print axioms compressed_value
#print axioms compressed_reply
end GalesNim.Threshold.Boundary
