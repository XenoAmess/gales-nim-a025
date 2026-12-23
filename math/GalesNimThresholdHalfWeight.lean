module

public import GalesNimThresholdSectionBoundary

@[expose] public section
namespace GalesNim.Threshold

/-- A unit costs no weight. Other heaps pay for the adjacent pairs below them. -/
def halfCost (n : Nat) := if n<2 then 0 else (n+1)/2

def halfWeight : List Nat → Nat
  | [] => 0
  | x::xs => halfWeight xs + halfCost x

theorem halfWeight_excess (xs : List Nat) :
    halfWeight xs + positiveCount xs ≤ xs.sum := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [halfWeight,positiveCount,List.sum_cons,halfCost]
    split <;> split <;> omega

theorem terminal_high {xs : List Nat} (h : halfWeight xs=0) : heapXor xs / 2=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [halfWeight,halfCost] at h
    have ih' := ih (by omega)
    have hx : x=0 ∨ x=1 := by split at h <;> omega
    have rest : heapXor xs=0 ∨ heapXor xs=1 := by omega
    unfold heapXor
    rcases hx with rfl|rfl <;> rcases rest with h|h <;> rw [h] <;> decide

theorem unit_xor_pair (x : Nat) : (1^^^x)/2=x/2 := by
  rw [Nat.xor_comm,←flipParity_eq_xor_one]
  unfold flipParity
  split <;> omega

private theorem same_tail {a b : Nat} (eq : a/2=b/2) (x : Nat) :
    (x^^^a)/2=(x^^^b)/2 := by
  by_cases ab : a=b
  · rw [ab]
  have hb : b=flipParity a := by unfold flipParity; split <;> omega
  rw [hb,flipParity_eq_xor_one,←Nat.xor_assoc,Nat.xor_comm _ 1,unit_xor_pair]

/-- Any move leaving the ordinary xor pair can pay for a lost positive heap. -/
theorem halfWeight_move {xs ys : List Nat} (step : ys ∈ reductions xs)
    (diff : heapXor ys / 2 ≠ heapXor xs / 2) :
    positiveCount xs + halfWeight ys ≤ positiveCount ys + halfWeight xs := by
  induction xs generalizing ys with
  | nil => simp [reductions] at step
  | cons x xs ih =>
    simp only [reductions, List.mem_append, List.mem_map, List.mem_range] at step
    rcases step with ⟨v,lt,rfl⟩|⟨zs,sub,rfl⟩
    · have size : 2≤x := by
        by_contra! small
        rw [show x=1 by omega,show v=0 by omega,heapXor,heapXor,Nat.zero_xor,
          unit_xor_pair] at diff
        exact diff rfl
      simp only [positiveCount,halfWeight,halfCost]
      split_ifs <;> omega
    · have bound := ih sub (fun eq=>diff (same_tail eq x))
      simp only [positiveCount,halfWeight]
      omega

theorem distinct_live_child {r : Nat} {xs ys : List Nat} (live : r<positiveCount xs)
    (step : ys ∈ reductions xs) : grundy r xs ≠ grundy r ys := by
  rw [grundy_at_live live]
  intro h
  exact mex_not_mem _ (mem_optionValues.mpr ⟨ys,step,h.symm⟩)

/-- Two different labels in the same consecutive pair exhaust the pair. -/
theorem pair_exhaustion {x y z : Nat} (hx : x/2=z/2) (hy : y/2=z/2) (ne : x≠y) :
    z=x ∨ z=y := by omega

/-- A rank-independent local test for the high bits of a mex.
For every lower block two distinct witnesses suffice. In the target
block all witnesses must coincide. -/
theorem mex_pair_iff (A : Finset Nat) (g : Nat) :
    mex A / 2 = g / 2 ↔
      (∀ z : Nat, z/2<g/2 → ∃ x∈A, ∃ y∈A, x/2=z/2 ∧ y/2=z/2 ∧ x≠y) ∧
      (∀ x∈A, ∀ y∈A, x/2=g/2 → y/2=g/2 → x=y) := by
  constructor
  · intro eq
    constructor
    · intro z lt
      exact ⟨2*(z/2),mem_of_lt_mex (by omega),2*(z/2)+1,mem_of_lt_mex (by omega),
        by omega,by omega,by omega⟩
    · intro x hx y hy gx gy
      by_contra ne
      obtain h|h := pair_exhaustion (z:=mex A) (gx.trans eq.symm) (gy.trans eq.symm) ne
      · exact mex_not_mem A (h.symm ▸ hx)
      · exact mex_not_mem A (h.symm ▸ hy)
  · rintro ⟨lower,top⟩
    have lo : g/2≤mex A/2 := by
      by_contra! bad
      obtain ⟨x,hx,y,hy,px,py,ne⟩ := lower (mex A) bad
      obtain h|h := pair_exhaustion px py ne
      · exact mex_not_mem A (h.symm ▸ hx)
      · exact mex_not_mem A (h.symm ▸ hy)
    by_contra ne
    have bad := top (2*(g/2)) (mem_of_lt_mex (by omega)) (2*(g/2)+1)
      (mem_of_lt_mex (by omega)) (by omega) (by omega)
    omega

#print axioms halfWeight_move
#print axioms mex_pair_iff

end GalesNim.Threshold
