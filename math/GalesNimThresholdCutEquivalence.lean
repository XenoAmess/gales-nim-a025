module

public import GalesNimThresholdHighXor
public import GalesNimThresholdMemoInterface
public import Mathlib.Data.Nat.Find

@[expose] public section
namespace GalesNim.Threshold

/-- On any set closed under adding a unit, the three stabilization
conditions have the same truth value. No uniform upper bound on the
weights of the positions in the set is needed. -/
def UnitClosed (S : Nat → List Nat → Prop) : Prop :=
  ∀ r xs, S r xs → S r (1::xs)

def UniformHighOn (S : Nat → List Nat → Prop) : Prop :=
  ∀ r xs, S r xs → grundy r xs/2=heapXor xs/2

def UniformFlipOn (S : Nat → List Nat → Prop) : Prop :=
  ∀ r xs, S r xs → grundy r (1::xs)=flipParity (grundy r xs)

def UniformTwoOn (S : Nat → List Nat → Prop) : Prop :=
  ∀ r xs, S r xs → grundy r xs=grundy r (1::1::xs)

variable {S : Nat → List Nat → Prop}

theorem UniformHighOn.flip (hi : UniformHighOn S) (closed : UnitClosed S)
    (legal : ∀ r xs, S r xs → r≤positiveCount xs) : UniformFlipOn S := by
  intro r xs h
  have prev := hi r xs h
  have next := hi r _ (closed r xs h)
  rw [heapXor,unit_xor_pair] at next
  have ne : grundy r (1::xs)≠grundy r xs := by
    have ok := legal r xs h
    rw [←grundy_zero_cons r xs]
    exact distinct_live_child (by simp [positiveCount]; omega) (by simp [reductions])
  unfold flipParity
  split <;> omega

theorem UniformFlipOn.two (flip : UniformFlipOn S) (closed : UnitClosed S) :
    UniformTwoOn S := by
  intro r xs h
  rw [flip r _ (closed r xs h),flip r _ h,flipParity_twice]

theorem UniformTwoOn.high (two : UniformTwoOn S) (closed : UnitClosed S) :
    UniformHighOn S := by
  intro r xs h
  have transfer (t : Nat) (ys : List Nat) (inside : S r ys)
      (ready : r+halfWeight ys≤positiveCount ys+2*t) :
      grundy r ys/2=heapXor ys/2 := by
    induction t generalizing ys with
    | zero => exact grundy_high_xor r ys (by omega)
    | succ n ih =>
      have more := ih (1::1::ys) (closed _ _ (closed _ _ inside))
        (by simp [halfWeight,halfCost,positiveCount]; omega)
      rw [heapXor,unit_xor_pair,heapXor,unit_xor_pair] at more
      rw [two _ _ inside,more]
  exact transfer (r+halfWeight xs) xs h (by omega)

def ExcessTail (D B r : Nat) (xs : List Nat) : Prop :=
  xs.sum-positiveCount xs=D ∧ r+B≤positiveCount xs

theorem excessTail_closed (D B : Nat) : UnitClosed (ExcessTail D B) := by
  rintro r xs ⟨h,hr⟩
  unfold ExcessTail
  simp only [List.sum_cons,positiveCount,ite_eq_right (by decide : (1:Nat)≠0)]
  omega

theorem uniform_two_iff_high (D B : Nat) :
    UniformTwoOn (ExcessTail D B) ↔ UniformHighOn (ExcessTail D B) :=
  ⟨fun h=>h.high (excessTail_closed D B),fun h=>
    (h.flip (excessTail_closed D B) (fun _ _ h=>by have := h.2; omega)).two
      (excessTail_closed D B)⟩

theorem uniform_two_iff_flip (D B : Nat) :
    UniformTwoOn (ExcessTail D B) ↔ UniformFlipOn (ExcessTail D B) :=
  ⟨fun h=>((uniform_two_iff_high D B).mp h).flip (excessTail_closed D B)
    (fun _ _ hx=>by have := hx.2; omega),fun h=>h.two (excessTail_closed D B)⟩

theorem excess_bound (D : Nat) : UniformTwoOn (ExcessTail D D) := by
  rintro r xs ⟨eq,h⟩
  exact (grundy_excess_two r xs (by omega)).symm

theorem exists_cut (D : Nat) : ∃ B, UniformTwoOn (ExcessTail D B) :=
  ⟨D,excess_bound D⟩

open scoped Classical in
noncomputable def optimalPointCut (D : Nat) := Nat.find (exists_cut D)

theorem optimal_le_iff (D B : Nat) :
    optimalPointCut D≤B ↔ UniformTwoOn (ExcessTail D B) := by
  classical
  unfold optimalPointCut
  refine ⟨?_,Nat.find_min' (exists_cut D)⟩
  rintro le r xs ⟨eq,live⟩
  exact Nat.find_spec (exists_cut D) r xs ⟨eq,by omega⟩

theorem optimalPointCut_le (D : Nat) : optimalPointCut D≤D :=
  (optimal_le_iff _ _).mpr (excess_bound D)

theorem high_failure_lower {D r : Nat} {xs : List Nat}
    (excess : xs.sum-positiveCount xs=D) (legal : r≤positiveCount xs)
    (bad : grundy r xs/2≠heapXor xs/2) : positiveCount xs-r<optimalPointCut D := by
  by_contra! cut
  exact bad (((uniform_two_iff_high _ _).mp ((optimal_le_iff _ _).mp cut))
    r xs ⟨excess,by omega⟩)

#print axioms UniformHighOn.flip
#print axioms UniformTwoOn.high
#print axioms uniform_two_iff_high
#print axioms uniform_two_iff_flip
#print axioms optimal_le_iff
#print axioms optimalPointCut_le
#print axioms high_failure_lower

end GalesNim.Threshold
