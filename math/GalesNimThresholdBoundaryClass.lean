module
public import GalesNimThresholdBoundaryOneCut

@[expose] public section
namespace GalesNim.Threshold.Boundary
open Finset

/-- The two smallest terminal labels form one class. All other labels
and the absent label form the other class. -/
def constantCut (c : Option Nat) (D : Nat) : Nat :=
  if c = some 0 ∨ c = some 1 then sharpCut D else D+1

theorem constant_cut (c : Option Nat) (D B : Nat) :
    (Tail (HighAt c) D B ↔ constantCut c D ≤ B) ∧
    (Tail (FlipAt c) D B ↔ constantCut c D ≤ B) ∧
    (Tail (StableAt c) D B ↔ constantCut c D ≤ B) := by
  have h : Tail (HighAt c) D B ↔ constantCut c D ≤ B := by
    unfold constantCut
    split
    next small =>
      rcases small with rfl|rfl
      · exact (zero_boundary D B).1
      · exact one_high_iff D B
    next outside =>
      exact (boundary_all_exact (not_or.mp outside) D B).1
  exact ⟨h,(tail_iff c D B).1.trans h,(tail_iff c D B).2.trans h⟩

/-- Already two hard heaps above the threshold can change the high part. -/
theorem high_separation :
    hardCount [1,2,3,4,4] = 2+2 ∧
    grundy 2 [1,2,3,4,4] = 8 ∧ g 1 2 [1,2,3,4,4] = 0 := by
  rw [(GalesNim.Threshold.seed_verified 2 [1,2,3,4,4] (by decide) (by decide) (by decide)).1,
    (seed_verified 2 [1,2,3,4,4] (by decide) (by decide) (by decide)).1]
  decide +kernel

theorem high_offset_exact (k : Nat) :
    (∀ r xs, hardCount xs ≤ r+k → g 1 r xs / 2 = grundy r xs / 2) ↔ k ≤ 1 := by
  constructor
  · intro all
    by_contra! big
    obtain ⟨h,u,v⟩ := high_separation
    have h' := all 2 [1,2,3,4,4] (by omega)
    rw [u,v] at h'
    contradiction
  · exact fun h _ _ cap => g_one_high_near (by omega)

theorem local_separation :
    grundy 2 [1,2,4,4,4,4] = 3 ∧ g 1 2 [1,2,4,4,4,4] = 7 ∧
    heapXor [1,2,4,4,4,4] = 3 := by
  rw [(GalesNim.Threshold.seed_verified 2 [1,2,4,4,4,4] (by decide) (by decide) (by decide)).1,
    (seed_verified 2 [1,2,4,4,4,4] (by decide) (by decide) (by decide)).1]
  decide +kernel

#print axioms constant_cut
#print axioms high_separation
#print axioms high_offset_exact
#print axioms local_separation
end GalesNim.Threshold.Boundary
