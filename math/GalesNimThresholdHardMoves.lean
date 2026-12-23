module

public import GalesNimThresholdSymmetry

@[expose] public section
namespace GalesNim.Threshold

open Finset

/-- Count all stones in the heaps of size at least two. This is the
excess above one stone per heap plus the number of nonunit heaps. -/
def hardMass : List Nat → Nat
  | [] => 0
  | x :: xs => hardMass xs + if 1 < x then x else 0

/-- A move of a nonunit heap spends at least one unit of hard mass
in addition to any drop in the positive heap count. -/
theorem reductions_hard_or_unit {xs ys : List Nat} (step : ys ∈ reductions xs) :
    (hardMass ys + positiveCount xs + 1 ≤ hardMass xs + positiveCount ys) ∨
    ∃ ws, xs.Perm (1 :: ws) ∧ ys.Perm (0 :: ws) := by
  induction xs generalizing ys with
  | nil => simp [reductions] at step
  | cons x xs ih =>
    simp only [reductions, List.mem_append, List.mem_map, List.mem_range] at step
    rcases step with ⟨z, lt, rfl⟩ | ⟨zs, move, rfl⟩
    · by_cases one : x = 1
      · have zero : z = 0 := by omega
        subst x; subst z
        exact Or.inr ⟨xs, .rfl, .rfl⟩
      · left
        have big : 1 < x := by omega
        simp only [hardMass, positiveCount, ite_eq_left big,
          ite_eq_right (show x ≠ 0 by omega)]
        split <;> split <;> omega
    · rcases ih move with drop | ⟨ws, first, second⟩
      · exact Or.inl (by simp only [hardMass, positiveCount]; omega)
      · exact Or.inr ⟨x :: ws, (List.Perm.cons _ first).trans (.swap _ _ _),
          (List.Perm.cons _ second).trans (.swap _ _ _)⟩

theorem hardMass_perm {xs ys : List Nat} (p : xs.Perm ys) : hardMass xs = hardMass ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [hardMass, ih]
  | swap => simp only [hardMass]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem hardMove_cost {xs ys : List Nat} (step : ys ∈ reductions xs)
    (drop : hardMass ys < hardMass xs) :
    hardMass ys + positiveCount xs + 1 ≤ hardMass xs + positiveCount ys := by
  rcases reductions_hard_or_unit step with cost | ⟨_, before, after⟩
  · exact cost
  · have left := hardMass_perm before
    have right := hardMass_perm after
    simp [hardMass] at left right
    omega

theorem reductions_positive_count_le : ∀ {as bs : List Nat}, bs ∈ reductions as → positiveCount bs ≤ positiveCount as := by
  intro as
  induction as with
  | nil => simp [reductions]
  | cons a as ih =>
    intro bs hb
    simp only [reductions, List.mem_append, List.mem_map, List.mem_range] at hb
    rcases hb with ⟨b, lt, rfl⟩ | ⟨_, later, rfl⟩
    · simp only [positiveCount]
      split <;> split <;> omega
    · have := ih later
      simp only [positiveCount]; omega

def hardValues (r : Nat) (xs : List Nat) : Finset Nat :=
  (((reductions xs).filter (fun ys => hardMass ys < hardMass xs)).map (grundy r)).toFinset

theorem mem_hardValues {r v : Nat} {xs : List Nat} :
    v ∈ hardValues r xs ↔
      ∃ ys ∈ reductions xs, hardMass ys < hardMass xs ∧ grundy r ys = v := by
  simp [hardValues, List.mem_map, and_assoc]

theorem optionValues_unit_cons (r : Nat) (xs : List Nat) :
    optionValues r (1 :: xs) = insert (grundy r xs) (hardValues r (1 :: xs)) := by
  ext v
  rw [mem_optionValues, mem_insert, mem_hardValues]
  constructor
  · rintro ⟨ys, move, rfl⟩
    rcases reductions_hard_or_unit move with drop | ⟨ws, before, after⟩
    · right
      by_cases lt : hardMass ys < hardMass (1 :: xs)
      · exact ⟨ys, move, lt, rfl⟩
      · exfalso
        -- A reduction cannot increase the number of nonempty heaps.
        have := reductions_positive_count_le move
        omega
    · exact Or.inl ((grundy_perm r _ _ after).trans
        ((grundy_zero_cons r ws).trans (grundy_perm r _ _ (List.Perm.cons_inv before).symm)))
  · rintro (rfl | ⟨ys, move, _, rfl⟩)
    · exact ⟨0 :: xs, by simp [reductions], grundy_zero_cons r xs⟩
    · exact ⟨ys, move, rfl⟩

theorem grundy_unit_cons_step {r : Nat} {xs : List Nat}
    (live : r ≤ positiveCount xs) :
    grundy r (1 :: xs) = mex (insert (grundy r xs) (hardValues r (1 :: xs))) := by
  rw [grundy_at_live (by simp [positiveCount]; omega), optionValues_unit_cons]

theorem mem_hardValues_unit_cons {r v : Nat} {xs : List Nat} :
    v ∈ hardValues r (1 :: xs) ↔
      ∃ ys ∈ reductions xs, hardMass ys < hardMass xs ∧ grundy r (1 :: ys) = v := by
  rw [mem_hardValues]
  simp only [reductions, List.range_one, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.mem_map]
  constructor
  · rintro ⟨_, rfl | ⟨ys, step, rfl⟩, drop, eq⟩
    · simp [hardMass] at drop
    · exact ⟨ys, step, by simpa [hardMass] using drop, eq⟩
  · rintro ⟨ys, step, drop, eq⟩
    exact ⟨1 :: ys, Or.inr ⟨ys, step, rfl⟩, by simpa [hardMass] using drop, eq⟩

#print axioms optionValues_unit_cons
#print axioms mem_hardValues_unit_cons

end GalesNim.Threshold
