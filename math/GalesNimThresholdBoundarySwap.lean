module
public import GalesNimThresholdBoundaryOne
public import GalesNimThresholdPadding
import all GalesNimThresholdPadding
import all GalesNimThresholdNearPadding

@[expose] public section
namespace GalesNim.Threshold.Boundary
open Finset

def swap01 (x : Nat) : Nat :=
  if x=0 then 1 else if x=1 then 0 else x

@[simp] theorem swap01_twice (x : Nat) : swap01 (swap01 x)=x := by
  rcases (show x=0 ∨ x=1 ∨ 2≤x by omega) with rfl | rfl | h
  · rfl
  · rfl
  simp [swap01,show x≠0 by omega,show x≠1 by omega]

theorem swap01_injective : Function.Injective swap01 := by
  intro x y eq
  simpa only [swap01_twice] using congrArg swap01 eq

@[simp] theorem swap01_high (x : Nat) : swap01 x / 2=x / 2 := by
  unfold swap01
  split_ifs <;> omega

/-- The lowest two labels may be exchanged exactly when at least
one of them occurs among the options. -/
theorem mex_swap01_iff (S : Finset Nat) :
    mex (S.image swap01)=swap01 (mex S) ↔ 0∈S ∨ 1∈S := by
  have member (x : Nat) : x∈S.image swap01 ↔ swap01 x∈S := by
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      rwa [swap01_twice]
    · exact fun h=>mem_image.mpr ⟨_,h,swap01_twice _⟩
  constructor
  · intro eq
    by_cases zero : 0∈S
    · exact .inl zero
    rw [(mex_eq_zero_iff _).mpr zero] at eq
    have found := mem_of_lt_mex (options:=S.image swap01) (x:=0) (by rw [eq]; decide)
    exact .inr ((member 0).mp found)
  · intro h
    rw [mex_eq_iff]
    refine ⟨by rw [member,swap01_twice]; exact mex_not_mem _,?_⟩
    intro z below
    rw [member]
    by_cases zero : mex S=0
    · have one := h.resolve_left ((mex_eq_zero_iff _).mp zero)
      rw [zero] at below
      have eq : z=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ below)
      subst z
      exact one
    apply mem_of_lt_mex
    unfold swap01 at below ⊢
    split_ifs at below ⊢ <;> omega

/-- Even when the number of hard heaps exceeds the allowance by one,
a live position has an option of ordinary value zero or one. -/
theorem hits_low_pair {r : Nat} {xs : List Nat}
    (cap : hardCount xs ≤ r+1) (live : r < positiveCount xs) :
    0 ∈ optionValues r xs ∨ 1 ∈ optionValues r xs := by
  by_cases zero : 0 ∈ optionValues r xs
  · exact .inl zero
  have lost : grundy r xs=0 := by rw [grundy_at_live live, mex_eq_zero_iff]; exact zero
  have room : hardCount xs < positiveCount xs := by
    by_contra! h
    obtain ⟨ys,step,count⟩ := exists_clear (by omega : 0 < positiveCount xs)
    exact zero (mem_optionValues.mpr ⟨ys,step,grundy_at_terminal (by omega)⟩)
  obtain ⟨ws,p⟩ := unit_heap_exists room
  have size := positiveCount_perm p
  simp [positiveCount] at size
  rw [grundy_perm r _ _ p] at lost
  have one := (losing_completion_iff r ws 1 (by omega)).mp lost
  have clear : 0::ws ∈ reductions (1::ws) := by simp [reductions]
  obtain ⟨ys,move,q⟩ := reductions_perm p.symm _ clear
  refine .inr (mem_optionValues.mpr ⟨ys,move,?_⟩)
  rw [←grundy_perm r _ _ q,grundy_zero_cons,←one]

theorem g_one_swap_near {r : Nat} {xs : List Nat} (cap : hardCount xs ≤ r+1) :
    g 1 r xs = swap01 (grundy r xs) := by
  by_cases stop : positiveCount xs ≤ r
  · rw [g_at_terminal 1 stop,grundy_at_terminal stop]; rfl
  have live : r < positiveCount xs := by omega
  have below (ys : List Nat) (step : ys ∈ reductions xs) :
      g 1 r ys=swap01 (grundy r ys) :=
    g_one_swap_near ((reductions_hardCount_le step).trans cap)
  have menu : gOptions 1 r xs=(optionValues r xs).image swap01 := by
    ext v
    rw [mem_gOptions,mem_image]
    constructor
    · rintro ⟨ys,move,rfl⟩
      exact ⟨_,mem_optionValues.mpr ⟨ys,move,rfl⟩,(below ys move).symm⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨ys,move,rfl⟩ := mem_optionValues.mp hz
      exact ⟨ys,move,below ys move⟩
  rw [g_at_live 1 live,grundy_at_live live,menu]
  exact (mex_swap01_iff _).mpr (hits_low_pair cap live)
termination_by xs.sum
decreasing_by exact reductions_sum_lt step

theorem g_one_swap {r : Nat} {xs : List Nat} (cap : hardCount xs ≤ r) :
    g 1 r xs = swap01 (grundy r xs) :=
  g_one_swap_near (by omega)

theorem g_one_high_near {r : Nat} {xs : List Nat} (cap : hardCount xs ≤ r+1) :
    g 1 r xs / 2 = grundy r xs / 2 := by
  rw [g_one_swap_near cap,swap01_high]

theorem g_one_high {r : Nat} {xs : List Nat} (cap : hardCount xs ≤ r) :
    g 1 r xs / 2 = grundy r xs / 2 :=
  g_one_high_near (by omega)

theorem swap_fails_two_extra :
    hardCount [2,2]=0+2 ∧ g 1 0 [2,2] ≠ swap01 (grundy 0 [2,2]) := by
  decide +kernel

#print axioms swap01_injective
#print axioms mex_swap01_iff
#print axioms hits_low_pair
#print axioms g_one_swap_near
#print axioms g_one_swap
#print axioms g_one_high_near
#print axioms g_one_high
#print axioms swap_fails_two_extra
end GalesNim.Threshold.Boundary
