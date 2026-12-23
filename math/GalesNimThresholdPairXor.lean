module

public import GalesNimThresholdPureUnitRows
public import Mathlib.Data.Nat.Bitwise

@[expose] public section
namespace GalesNim.Threshold

open Finset

theorem flipParity_eq_xor_one (x : Nat) : flipParity x = x ^^^ 1 := by
  by_cases h : x % 2 = 0
  · rw [flipParity, ite_eq_left h, Nat.xor_one_of_even (Nat.even_iff.mpr h)]
  · rw [flipParity, ite_eq_right h, Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega))]

theorem xor_cancel_suffix (a b : Nat) : (a ^^^ b) ^^^ b = a := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem xor_fixed_right_injective (b : Nat) : Function.Injective (fun a : Nat => a ^^^ b) := by
  intro a c eq
  have same := congrArg (fun t : Nat => t ^^^ b) eq
  simpa only [xor_cancel_suffix] using same

theorem mem_pair_grundy_options {r a x v : Nat} :
    v ∈ optionValues r [a,x] ↔
      (∃ a'<a, grundy r [a',x]=v) ∨ (∃ x'<x, grundy r [a,x']=v) := by
  simp only [mem_optionValues, reductions, List.map_nil, List.append_nil, List.mem_append,
    List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨a', lt, rfl⟩ | ⟨_, ⟨x', lt, rfl⟩, rfl⟩, eq⟩
    · exact Or.inl ⟨a', lt, eq⟩
    · exact Or.inr ⟨x', lt, eq⟩
  · rintro (⟨a', lt, eq⟩ | ⟨x', lt, eq⟩)
    · exact ⟨_, Or.inl ⟨a', lt, rfl⟩, eq⟩
    · exact ⟨_, Or.inr ⟨_, ⟨x', lt, rfl⟩, rfl⟩, eq⟩

theorem grundy_ordinary_pair (a x : Nat) : grundy 0 [a,x] = a ^^^ x := by
  rw [grundy_without_cutoff_mex, mex_eq_iff]
  have left (b : Nat) (lt : b<a) : grundy 0 [b,x]=b ^^^ x := grundy_ordinary_pair b x
  have right (z : Nat) (lt : z<x) : grundy 0 [a,z]=a ^^^ z := grundy_ordinary_pair a z
  refine ⟨?_, ?_⟩
  · rw [mem_pair_grundy_options]
    rintro (⟨b, lt, eq⟩ | ⟨z, lt, eq⟩)
    · rw [left b lt] at eq
      exact lt.ne (xor_fixed_right_injective x eq)
    · rw [right z lt, Nat.xor_comm a z, Nat.xor_comm a x] at eq
      exact lt.ne (xor_fixed_right_injective a eq)
  · intro v lt
    rw [mem_pair_grundy_options]
    rcases Nat.lt_xor_cases lt with l|r
    · exact Or.inl ⟨v^^^x, l, (left _ l).trans (xor_cancel_suffix v x)⟩
    · refine Or.inr ⟨v^^^a, r, ?_⟩
      rw [right _ r, Nat.xor_comm a, xor_cancel_suffix]
termination_by a+x
decreasing_by all_goals omega

/-- With two live heaps and one deletion left, the terminal move contributes
zero and the other moves give the shifted ordinary two-heap values. -/
theorem grundy_last_deletion_pair (a x : Nat) (ha : 0<a) (hx : 0<x) :
    grundy 1 [a,x] = 1+((a-1) ^^^ (x-1)) := by
  rw [grundy_at_live (by simp [positiveCount, ha.ne', hx.ne']), mex_eq_iff]
  have left (b : Nat) (hb : 0<b) (lt : b<a) :
      grundy 1 [b,x]=1+((b-1)^^^(x-1)) := grundy_last_deletion_pair b x hb hx
  have right (z : Nat) (hz : 0<z) (lt : z<x) :
      grundy 1 [a,z]=1+((a-1)^^^(z-1)) := grundy_last_deletion_pair a z ha hz
  refine ⟨?_, ?_⟩
  · rw [mem_pair_grundy_options]
    rintro (⟨b, lt, eq⟩ | ⟨z, lt, eq⟩)
    · by_cases hb : b=0
      · subst b
        rw [grundy_at_terminal (by simp [positiveCount, hx.ne'])] at eq
        omega
      · rw [left b (by omega) lt, Nat.add_right_inj] at eq
        have equal := xor_fixed_right_injective (x-1) eq
        omega
    · by_cases hz : z=0
      · subst z
        rw [grundy_at_terminal (by simp [positiveCount, ha.ne'])] at eq
        omega
      · rw [right z (by omega) lt, Nat.add_right_inj, Nat.xor_comm (a-1) (z-1),
          Nat.xor_comm (a-1) (x-1)] at eq
        have equal := xor_fixed_right_injective (a-1) eq
        omega
  · intro v lt
    rw [mem_pair_grundy_options]
    by_cases hv : v=0
    · subst v
      exact Or.inl ⟨0, ha, grundy_at_terminal (by simp [positiveCount, hx.ne'])⟩
    have below : v-1 < (a-1)^^^(x-1) := by omega
    rcases Nat.lt_xor_cases below with q|q
    · let b := 1+((v-1)^^^(x-1))
      have ba : b<a := by dsimp [b]; omega
      refine Or.inl ⟨b, ba, ?_⟩
      rw [left b (by dsimp [b]; omega) ba, show b-1=(v-1)^^^(x-1) by dsimp [b]; omega,
          xor_cancel_suffix]
      omega
    · let z := 1+((v-1)^^^(a-1))
      have zx : z<x := by dsimp [z]; omega
      refine Or.inr ⟨z, zx, ?_⟩
      rw [right z (by dsimp [z]; omega) zx, show z-1=(v-1)^^^(a-1) by dsimp [z]; omega,
          Nat.xor_comm (a-1), xor_cancel_suffix]
      omega
termination_by a+x
decreasing_by all_goals omega

theorem last_deletion_pair_ne_xor {a x : Nat} (ha : 0<a) (hx : 0<x) :
    grundy 1 [a,x] ≠ a ^^^ x := by
  intro eq
  rw [grundy_last_deletion_pair a x ha hx] at eq
  have parity := congrArg (· % 2) eq
  simp only [Nat.add_mod 1 (((a-1)^^^(x-1))) 2, Nat.xor_mod_two_eq] at parity
  omega

#print axioms grundy_ordinary_pair
#print axioms grundy_last_deletion_pair
#print axioms last_deletion_pair_ne_xor

end GalesNim.Threshold
