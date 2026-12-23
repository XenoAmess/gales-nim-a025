module
public import GalesNimThresholdBoundaryClass

@[expose] public section
namespace GalesNim.Threshold.Boundary
open Finset

/- Gurvich and Ho, "On tame, pet, domestic, and miserable impartial games",
Definition 1 and Theorem 5 (ii), (iii), (v), arXiv:1508.06343v3.
We specialize the criteria to closed families of threshold positions. -/

def PetOn (r : Nat) (S : List Nat → Prop) : Prop :=
  ∀ xs, S xs → g 1 r xs = swap01 (grundy r xs)

def TameOn (r : Nat) (S : List Nat → Prop) : Prop :=
  ∀ xs, S xs → g 1 r xs = grundy r xs ∨ g 1 r xs = swap01 (grundy r xs)

def DomesticOn (r : Nat) (S : List Nat → Prop) : Prop :=
  ∀ xs, S xs → (grundy r xs = 0 → g 1 r xs ≤ 1) ∧ (g 1 r xs = 0 → grundy r xs ≤ 1)

variable {r : Nat} {S : List Nat → Prop}

theorem PetOn.tame (h : PetOn r S) : TameOn r S :=
  fun xs hx => .inr (h xs hx)

theorem TameOn.domestic (h : TameOn r S) : DomesticOn r S := by
  intro xs hx
  rcases h xs hx with eq | eq
  · omega
  unfold swap01 at eq
  split_ifs at eq <;> omega

private theorem pet_menu {xs : List Nat}
    (below : ∀ ys ∈ reductions xs, g 1 r ys = swap01 (grundy r ys)) :
    gOptions 1 r xs = (optionValues r xs).image swap01 := by
  ext v
  rw [mem_gOptions,mem_image]
  constructor
  · rintro ⟨ys,move,rfl⟩
    exact ⟨_,mem_optionValues.mpr ⟨ys,move,rfl⟩,(below ys move).symm⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨ys,move,rfl⟩ := mem_optionValues.mp hz
    exact ⟨ys,move,below ys move⟩

/-- A live ordinary zero must be able to move to an ordinary one. -/
theorem pet_iff_ferguson (closed : ∀ xs, S xs → ∀ ys ∈ reductions xs, S ys) :
    PetOn r S ↔ ∀ xs, S xs → r < positiveCount xs → grundy r xs = 0 →
      ∃ ys ∈ reductions xs, grundy r ys = 1 := by
  constructor
  · intro pet xs hx live zero
    have eq := pet xs hx
    rw [g_at_live 1 live,pet_menu (fun ys m => pet ys (closed xs hx ys m)),
      grundy_at_live live] at eq
    rw [grundy_at_live live,mex_eq_zero_iff] at zero
    exact mem_optionValues.mp (((mex_swap01_iff _).mp eq).resolve_left zero)
  intro hit xs
  induction xs using (measure List.sum).wf.induction with
  | h xs ih =>
    intro hx
    by_cases stop : positiveCount xs ≤ r
    · rw [g_at_terminal 1 stop,grundy_at_terminal stop]; rfl
    have live : r < positiveCount xs := by omega
    have below := pet_menu (r:=r) (xs:=xs)
      (fun ys m => ih ys (reductions_sum_lt m) (closed xs hx ys m))
    rw [g_at_live 1 live,below,grundy_at_live live,mex_swap01_iff]
    by_cases zero : 0 ∈ optionValues r xs
    · exact .inl zero
    exact .inr (mem_optionValues.mpr (hit xs hx live
      (by rw [grundy_at_live live,mex_eq_zero_iff]; exact zero)))

/-- Absence of simultaneous zeros suffices on a reduction-closed family. -/
theorem pet_iff (closed : ∀ xs, S xs → ∀ ys ∈ reductions xs, S ys) :
    PetOn r S ↔ (∀ xs, S xs → grundy r xs = 0 → g 1 r xs ≠ 0) := by
  constructor
  · intro pet xs hx zero
    rw [pet xs hx,zero]; decide
  intro noBoth xs
  induction xs using (measure List.sum).wf.induction with
  | h xs ih =>
    intro hx
    by_cases stop : positiveCount xs ≤ r
    · rw [g_at_terminal 1 stop,grundy_at_terminal stop]; rfl
    have live : r < positiveCount xs := by omega
    have below := pet_menu (r:=r) (xs:=xs)
      (fun ys m => ih ys (reductions_sum_lt m) (closed xs hx ys m))
    rw [g_at_live 1 live,below,grundy_at_live live,mex_swap01_iff]
    by_cases zero : 0 ∈ optionValues r xs
    · exact .inl zero
    have nonzero := noBoth xs hx (by rw [grundy_at_live live,mex_eq_zero_iff]; exact zero)
    rw [g_at_live 1 live,below] at nonzero
    obtain ⟨v,hv,eq⟩ := mem_image.mp (mem_of_lt_mex (Nat.pos_of_ne_zero nonzero))
    have one := congrArg swap01 eq
    rw [swap01_twice] at one
    change v = 1 at one
    exact .inr (one ▸ hv)

#print axioms PetOn.tame
#print axioms TameOn.domestic
#print axioms pet_iff_ferguson
#print axioms pet_iff
end GalesNim.Threshold.Boundary
