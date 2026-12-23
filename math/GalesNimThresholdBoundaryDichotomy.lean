module
public import GalesNimThresholdBoundarySmall
public import GalesNimThresholdBoundaryWitness

@[expose] public section
namespace GalesNim.Threshold.Boundary
open Finset

/-- All positive thresholds have a sharp change from pet to non-domestic. -/
def petLimit (r : Nat) : Nat := if r=1 then 3 else r+1

theorem domestic_bound {r n : Nat} (positive : 0 < r) (dom : DomesticOn r (AtMost n)) :
    n ≤ petLimit r := by
  unfold petLimit
  split
  next eq =>
    subst r
    exact (classify_one n).2.2.mp dom
  next ne =>
    by_contra! big
    obtain ⟨xs,full,zero,high⟩ := exceptional_exists r (by omega)
    have bound := (dom xs (show positiveCount xs ≤ n by omega)).1 zero
    omega

theorem pet_iff_size (r n : Nat) : PetOn r (AtMost n) ↔ n ≤ petLimit r := by
  by_cases z : r=0
  · subst r;exact ordinary_pet n
  refine ⟨fun h => domestic_bound (by omega) h.tame.domestic, ?_⟩
  unfold petLimit
  split
  next e => subst r;exact (classify_one n).1.mpr
  next => exact pet_small

theorem tame_iff_size (r n : Nat) : TameOn r (AtMost n) ↔ r=0 ∨ n ≤ petLimit r := by
  constructor
  · intro h
    by_cases z : r=0
    · exact .inl z
    · exact .inr (domestic_bound (by omega) h.domestic)
  · rintro (rfl|small)
    · exact ordinary_tame n
    · exact ((pet_iff_size r n).mpr small).tame

theorem domestic_iff_size (r n : Nat) : DomesticOn r (AtMost n) ↔ r=0 ∨ n ≤ petLimit r := by
  refine ⟨fun h => ?_,fun h => ((tame_iff_size r n).mpr h).domestic⟩
  by_cases z : r=0
  · exact .inl z
  · exact .inr (domestic_bound (by omega) h)

theorem domestic_iff_tame (r n : Nat) : DomesticOn r (AtMost n) ↔ TameOn r (AtMost n) :=
  (domestic_iff_size r n).trans (tame_iff_size r n).symm

theorem domestic_iff_pet {r : Nat} (positive : 0 < r) (n : Nat) :
    DomesticOn r (AtMost n) ↔ PetOn r (AtMost n) := by
  rw [domestic_iff_size,pet_iff_size,or_iff_right (Nat.ne_of_gt positive)]

/-- For any positive threshold, the first forbidden size itself suffices
to witness a zero paired with a value of at least two. -/
theorem first_obstruction (r : Nat) (positive : 0 < r) :
    ∃ xs, positiveCount xs = petLimit r + 1 ∧
      ((grundy r xs = 0 ∧ 2 ≤ g 1 r xs) ∨ (g 1 r xs = 0 ∧ 2 ≤ grundy r xs)) := by
  unfold petLimit
  split
  next e =>
    subst r
    exact ⟨[2,3,4,5],rfl,.inr ⟨four_split.2,by rw [four_split.1];decide⟩⟩
  next ne =>
    obtain ⟨xs,full,zero,high⟩ := exceptional_exists r (by omega)
    exact ⟨xs,full,.inl ⟨zero,high⟩⟩

#print axioms domestic_bound
#print axioms pet_iff_size
#print axioms tame_iff_size
#print axioms domestic_iff_size
#print axioms domestic_iff_tame
#print axioms domestic_iff_pet
#print axioms first_obstruction
end GalesNim.Threshold.Boundary
