module
public import GalesNimThresholdBoundaryStrip
public import GalesNimThresholdBoundaryUnits

@[expose] public section
namespace GalesNim.Threshold.Boundary
open Finset

def HighAt (c : Option Nat) (r : Nat) (xs : List Nat) : Prop :=
  ∃ v, value r (fun _ => c) xs=some v ∧ v/2=heapXor xs/2

def StableAt (c : Option Nat) (r : Nat) (xs : List Nat) : Prop :=
  value r (fun _ => c) (1::1::xs)=value r (fun _ => c) xs

def Tail (P : Nat → List Nat → Prop) (D B : Nat) : Prop :=
  ∀ r xs, xs.sum-positiveCount xs=D → r+B≤positiveCount xs → P r xs

private theorem twos_high (j n : Nat) :
    heapXor (List.replicate j 2 ++ List.replicate n 1)/2=j%2 := by
  induction j with
  | zero =>
    simp only [List.replicate_zero,List.nil_append]
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,heapXor,unit_xor_pair,ih]
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append,heapXor,Nat.xor_div_two,ih]
    rcases (show j%2=0 ∨ j%2=1 by omega) with h|h
    · rw [h,show (j+1)%2=1 by omega];rfl
    · rw [h,show (j+1)%2=0 by omega];rfl

theorem boundary_upper (c : Option Nat) (D B : Nat) (large : D<B) :
    Tail (HighAt c) D B ∧ Tail (StableAt c) D B := by
  constructor
  · intro r xs ex h
    have := halfWeight_excess xs
    exact boundary_high (fun _ => rfl) (by omega)
  · intro r xs ex h
    have := halfWeight_excess xs
    exact value_two c (by omega)

theorem boundary_witness {c : Option Nat} (outside : Outside c) {D : Nat} (pos : 0 < D) :
    ∃ xs : List Nat, positiveCount xs=D+D ∧ xs.sum-positiveCount xs=D ∧
      ¬HighAt c D xs ∧ ¬StableAt c D xs := by
  let xs := gridPos D D D
  have count : positiveCount xs=D+D := gridPos_positiveCount (by omega)
  have ex : xs.sum-positiveCount xs=D := by
    have sum : xs.sum=D+D+D := gridPos_sum (by omega)
    omega
  have mismatch : ¬HighAt c D xs := by
    obtain ⟨v,hv,band⟩ := grid_strip outside (s:=D-1) (j:=D) (r:=D) (by omega) le_rfl
    rw [Nat.sub_add_cancel pos] at hv
    rintro ⟨w,hw,e⟩
    have same := Option.some.inj (hv.symm.trans hw)
    have high : heapXor xs/2=D%2 := twos_high _ _
    omega
  refine ⟨xs,count,ex,mismatch,?_⟩
  intro eq
  have upper := (boundary_upper c D (D+2) (by omega)).1 D (1::1::xs)
    (by simp only [List.sum_cons,positiveCount];simp;omega) (by simp [positiveCount];omega)
  obtain ⟨v,hv,band⟩ := upper
  rw [heapXor,unit_xor_pair,heapXor,unit_xor_pair] at band
  exact mismatch ⟨v,Eq.trans (Eq.symm eq) hv,band⟩

theorem boundary_cut_exact {c : Option Nat} (outside : Outside c) {D : Nat}
    (pos : 0 < D) (B : Nat) :
    (Tail (HighAt c) D B ↔ D+1≤B) ∧ (Tail (StableAt c) D B ↔ D+1≤B) := by
  obtain ⟨xs,count,ex,h,s⟩ := boundary_witness outside pos
  constructor
  · refine ⟨fun cut => ?_,fun le => (boundary_upper c D B le).1⟩
    by_contra! low
    exact h (cut D xs ex (by omega))
  · refine ⟨fun cut => ?_,fun le => (boundary_upper c D B le).2⟩
    by_contra! low
    exact s (cut D xs ex (by omega))

#print axioms boundary_upper
#print axioms boundary_witness
#print axioms boundary_cut_exact
end GalesNim.Threshold.Boundary
