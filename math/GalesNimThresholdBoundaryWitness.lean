module
public import GalesNimThresholdBoundaryCheckE
public import GalesNimThresholdBoundaryCheckO
public import GalesNimThresholdBoundaryCheckR3
public import GalesNimThresholdBoundaryCheckR5
import all GalesNimThresholdBoundaryMenu

@[expose] public section
namespace GalesNim.Threshold.Boundary

/-- A constant-length test implies simultaneous low-class values at
arbitrary repetition counts. Codes need not be collision-free. -/
private theorem certify {b : List Nat} {q : Nat}
    {H : Nat → Nat → List Nat → Nat}
    (test : (boxes b).all (lowGrid H q) = true)
    (symm : ∀ k u xs ys, xs.Perm ys → H k u xs = H k u ys)
    (len : 2 ≤ b.length) (sorted : b.Pairwise (·≤·)) (pos : ∀ x∈b, 0<x)
    (k : Nat) (bound : k<q ∨ 5≤q) (wanted : H (lowFold k) 0 b = 2) :
    lowTwo k 0 b = 2 := by
  have refl (xs : List Nat) : List.Forall₂ (·≤·) xs xs := by
    induction xs with
    | nil => exact .nil
    | cons _ _ ih => exact .cons le_rfl ih
  exact (lowFinite len H symm q test k bound 0 b ⟨sorted,pos,refl b⟩).trans wanted

def Exceptional (r : Nat) (xs : List Nat) : Prop :=
  positiveCount xs = r+2 ∧ grundy r xs = 0 ∧ 2 ≤ g 1 r xs

private theorem exceptional_of {k r : Nat} {xs : List Nat}
    (height : k+xs.length = r+2) (full : positiveCount xs = xs.length)
    (zero : (k%2) ^^^ residual xs = 0) (large : lowTwo k 0 xs = 2) :
    Exceptional r (List.replicate k 2 ++ xs) := by
  have n : positiveCount (List.replicate k 2 ++ xs)=r+2 := by
    have h := count_board k 0 xs
    simpa only [board,List.replicate_zero,List.nil_append,Nat.add_zero,full,height] using h
  refine ⟨n, (slack_two_zero n).mpr ((residual_twos k xs).trans zero), ?_⟩
  simp only [lowTwo,List.replicate_zero,List.nil_append,Nat.add_zero,height,Nat.add_sub_cancel] at large
  omega

theorem even_witness (k : Nat) (odd : k%2=1) :
    Exceptional (k+1) (List.replicate k 2 ++ [4,5,7]) := by
  refine exceptional_of (by simp) (by decide) (by rw [odd];decide) ?_
  refine certify gridE (slotGuess_perm _ _ _ _ _) (by decide) (by decide)
    (by simp) k (Or.inr (by decide)) ?_
  have cases : lowFold k=1 ∨ lowFold k=3 := by unfold lowFold;split <;> omega
  rcases cases with h|h
  · rw [h]; exact sampleE.1
  · rw [h]; exact sampleE.2

theorem odd_witness (k : Nat) (big : 3≤k) (odd : k%2=1) :
    Exceptional (k+4) (List.replicate k 2 ++ [3,3,3,4,5,5]) := by
  refine exceptional_of (by simp) (by decide) (by rw [odd];decide) ?_
  refine certify gridO (slotGuess_perm _ _ _ _ _) (by decide) (by decide)
    (by simp) k (Or.inr (by decide)) ?_
  rw [show lowFold k=3 by unfold lowFold;split <;> omega]
  exact sampleO

theorem three_witness : Exceptional 3 [5,5,7,11,13] := by
  exact exceptional_of (k:=0) (xs:=[5,5,7,11,13]) (by decide) (by decide) (by decide)
    (certify gridR3 (slotGuess_perm _ _ _ _ _) (by decide) (by decide)
      (by simp) 0 (Or.inl (by decide)) sampleR3)

theorem five_witness : Exceptional 5 [3,5,6,6,6,6,7] := by
  exact exceptional_of (k:=0) (xs:=[3,5,6,6,6,6,7]) (by decide) (by decide) (by decide)
    (certify gridR5 (slotGuess_perm _ _ _ _ _) (by decide) (by decide)
      (by simp) 0 (Or.inl (by decide)) sampleR5)

theorem exceptional_exists (r : Nat) (large : 2≤r) : ∃ xs, Exceptional r xs := by
  by_cases even : r%2 = 0
  · have h := even_witness (r-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1≤r)] at h
    exact ⟨_,h⟩
  rcases (show r=3 ∨ r=5 ∨ 7≤r by omega) with rfl|rfl|big
  · exact ⟨_,three_witness⟩
  · exact ⟨_,five_witness⟩
  · have h := odd_witness (r-4) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 4≤r)] at h
    exact ⟨_,h⟩

#print axioms even_witness
#print axioms odd_witness
#print axioms three_witness
#print axioms five_witness
#print axioms exceptional_exists
end GalesNim.Threshold.Boundary
