module
public import GalesNimThresholdBoundaryCompare

@[expose] public section
namespace GalesNim.Threshold.Boundary
open Finset

/-- Agreement on a whole forward unit ray, including its initial point. -/
def FlipAt (c : Option Nat) (r : Nat) (xs : List Nat) : Prop :=
  ∃ v, value r (fun _ => c) xs = some v ∧
    value r (fun _ => c) (1::xs) = some (flipParity v)

theorem high_implies_flip {c : Option Nat} {D B : Nat}
    (high : Tail (HighAt c) D B) : Tail (FlipAt c) D B := by
  intro r xs ex le
  have next := excessTail_closed D B r xs ⟨ex,le⟩
  obtain ⟨u,hu,lu⟩ := high r xs ex le
  obtain ⟨v,hv,lv⟩ := high r _ next.1 next.2
  rw [heapXor,unit_xor_pair] at lv
  refine ⟨u,hu,hv.trans (congrArg some ?_)⟩
  have live : r < positiveCount (1::xs) := by simp [positiveCount];omega
  have ne : u ≠ v := by
    intro eq
    rw [value_live _ live] at hv
    apply mex_not_mem (values r (fun _ => c) (1::xs))
    rw [Option.some.inj hv,←eq]
    exact mem_values.mpr ⟨0::xs,by simp [reductions],(value_const_zero_cons c r xs).trans hu⟩
  unfold flipParity
  split <;> omega

theorem flip_implies_stable {c : Option Nat} {D B : Nat}
    (flip : Tail (FlipAt c) D B) : Tail (StableAt c) D B := by
  intro r xs ex le
  have next := excessTail_closed D B r xs ⟨ex,le⟩
  obtain ⟨u,hu,hu'⟩ := flip r xs ex le
  obtain ⟨v,hv,hv'⟩ := flip r _ next.1 next.2
  have same := Option.some.inj (hv.symm.trans hu')
  unfold StableAt
  rw [hu,hv',same,flipParity_twice]

theorem stable_implies_high {c : Option Nat} {D B : Nat}
    (two : Tail (StableAt c) D B) : Tail (HighAt c) D B := by
  intro r xs ex le
  have transfer (t : Nat) (ys : List Nat) (inside : ExcessTail D B r ys)
      (ready : r+halfWeight ys<positiveCount ys+2*t) : HighAt c r ys := by
    induction t generalizing ys with
    | zero =>
      exact boundary_high (B:=fun _ => c) (fun _ => rfl) (by omega)
    | succ n ih =>
      have next := excessTail_closed D B r ys inside
      obtain ⟨v,hv,hi⟩ := ih (1::1::ys) (excessTail_closed D B _ _ next)
        (by simp [halfWeight,halfCost,positiveCount];omega)
      rw [heapXor,unit_xor_pair,heapXor,unit_xor_pair] at hi
      exact ⟨v,(two r ys inside.1 inside.2).symm.trans hv,hi⟩
  exact transfer (r+halfWeight xs+1) xs ⟨ex,le⟩ (by omega)

theorem tail_iff (c : Option Nat) (D B : Nat) :
    (Tail (FlipAt c) D B ↔ Tail (HighAt c) D B) ∧
    (Tail (StableAt c) D B ↔ Tail (HighAt c) D B) :=
  ⟨⟨fun h => stable_implies_high (flip_implies_stable h),high_implies_flip⟩,
   ⟨stable_implies_high,fun h => flip_implies_stable (high_implies_flip h)⟩⟩

#print axioms high_implies_flip
#print axioms flip_implies_stable
#print axioms stable_implies_high
#print axioms tail_iff
end GalesNim.Threshold.Boundary
