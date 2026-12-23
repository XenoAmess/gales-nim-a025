module

public import GalesNimThresholdHardMoves
public import GalesNimThresholdMexParity

@[expose] public section
namespace GalesNim.Threshold

open Finset

private theorem mex_singleton_parity (n : Nat) : mex ({n % 2} : Finset Nat) = (n+1)%2 := by
  by_cases h : n % 2 = 0
  · rw [h, show (n+1)%2=1 by omega]
    exact mex_eq_iff.mpr ⟨by decide, fun z lt => by simp [show z=0 by omega]⟩
  · rw [show n%2=1 by omega, show (n+1)%2=0 by omega]
    exact mex_eq_zero_iff _ |>.mpr (by decide)

private theorem exists_reduction {xs : List Nat} (h : 0 < positiveCount xs) :
    ∃ ys, ys ∈ reductions xs := by
  induction xs with
  | nil => simp [positiveCount] at h
  | cons x xs ih =>
    by_cases zero : x = 0
    · subst x
      obtain ⟨ys, move⟩ := ih (by simpa [positiveCount] using h)
      exact ⟨0 :: ys, by simp [reductions, move]⟩
    · exact ⟨0 :: xs, by simp [reductions, show 0<x by omega]⟩

theorem grundy_all_units (r : Nat) (xs : List Nat) (pure : hardMass xs = 0) :
    grundy r xs = (positiveCount xs-r)%2 := by
  by_cases stop : positiveCount xs ≤ r
  · rw [grundy_at_terminal stop, Nat.sub_eq_zero_of_le stop]
  have live : r < positiveCount xs := by omega
  rw [grundy_at_live live]
  let n := positiveCount xs-r-1
  have opts : optionValues r xs = {n%2} := by
    have read (ys : List Nat) (move : ys ∈ reductions xs) : grundy r ys = n % 2 := by
      rcases reductions_hard_or_unit move with cost | ⟨ws, p, q⟩
      · have le := reductions_positive_count_le move
        omega
      · have px := hardMass_perm p
        have py := hardMass_perm q
        have cx := positiveCount_perm p
        have cy := positiveCount_perm q
        simp only [hardMass, show ¬ (1<1) by omega, show ¬ (1<0) by omega, ite_false, Nat.add_zero] at px py
        simp [positiveCount] at cx cy
        have value := grundy_all_units r ys (by omega)
        rw [value, show positiveCount ys-r=n by dsimp [n]; omega]
    ext x
    simp only [mem_optionValues, mem_singleton]
    constructor
    · rintro ⟨ys, move, rfl⟩
      exact read ys move
    · intro eq
      obtain ⟨ys, move⟩ := exists_reduction (by omega : 0 < positiveCount xs)
      exact ⟨ys, move, (read ys move).trans eq.symm⟩
  rw [opts, mex_singleton_parity, show n+1=positiveCount xs-r by dsimp [n]; omega]
termination_by xs.sum
decreasing_by exact reductions_sum_lt ‹_›

private theorem exists_unit {xs : List Nat} (surplus : hardMass xs < positiveCount xs) :
    ∃ ws, xs.Perm (1 :: ws) := by
  induction xs with
  | nil => simp [hardMass, positiveCount] at surplus
  | cons x xs ih =>
    by_cases one : x = 1
    · subst x
      exact ⟨xs, .rfl⟩
    · have small : hardMass xs < positiveCount xs := by
        simp only [hardMass, positiveCount] at surplus
        split at surplus <;> split at surplus <;> omega
      obtain ⟨ws, p⟩ := ih small
      exact ⟨x :: ws, (List.Perm.cons x p).trans (.swap _ _ _)⟩

private theorem hard_has_extra (xs : List Nat) :
    hardMass xs + (xs.count 1) ≥ positiveCount xs + (if 0 < hardMass xs then 1 else 0) := by
  induction xs with
  | nil => simp [hardMass, positiveCount]
  | cons x xs ih =>
    by_cases one : x = 1
    · subst x
      simp [hardMass, positiveCount]
      omega
    by_cases zero : x = 0
    · subst x
      simpa [hardMass, positiveCount] using ih
    have big : 1<x := by omega
    simp [hardMass, positiveCount, big, zero, one, show 0<hardMass xs+x by omega]
    omega

private theorem exists_two_units {xs : List Nat} (nonunit : 0 < hardMass xs)
    (surplus : hardMass xs < positiveCount xs) :
    ∃ ws, xs.Perm (1 :: 1 :: ws) := by
  obtain ⟨rest, p⟩ := exists_unit surplus
  have count := positiveCount_perm p
  have mass := hardMass_perm p
  simp [hardMass] at mass
  simp [positiveCount] at count
  have extra := hard_has_extra xs
  rw [ite_eq_left nonunit] at extra
  by_cases small : hardMass rest < positiveCount rest
  · obtain ⟨ws, q⟩ := exists_unit small
    exact ⟨ws, p.trans (List.Perm.cons 1 q)⟩
  · -- If the count and mass of the remaining board coincide, the second
    -- unit is detected using its count instead of the surplus inequality.
    have unit : 1 ∈ rest := by
      have before := p.count_eq 1
      simp at before
      exact List.count_pos_iff.mp (by omega)
    obtain ⟨left, right, rfl⟩ := List.mem_iff_append.mp unit
    exact ⟨left++right, p.trans (.cons _ List.perm_middle)⟩

/-- With hard mass fixed and enough remaining deletions, adding one extra
unit heap toggles the Grundy value's low bit. The bound holds for every
threshold and is independent of the total count of unit heaps. -/
theorem grundy_add_unit_flip (r : Nat) (xs : List Nat)
    (ready : r + hardMass xs + 1 ≤ positiveCount xs) :
    grundy r (1 :: xs) = flipParity (grundy r xs) := by
  by_cases pure : hardMass xs = 0
  · rw [grundy_all_units r (1 :: xs) (by simpa [hardMass] using pure),
      grundy_all_units r xs pure]
    simp only [positiveCount, ite_eq_right (by decide : (1:Nat) ≠ 0)]
    unfold flipParity
    split <;> omega
  obtain ⟨ws, p⟩ := exists_two_units (by omega : 0 < hardMass xs) (by omega)
  have count := positiveCount_perm p
  have mass := hardMass_perm p
  simp [positiveCount] at count
  simp [hardMass] at mass
  have lowerReady (zs : List Nat) (mz : hardMass zs = hardMass xs)
      (cz : r+hardMass xs ≤ positiveCount zs+1) :
      hardValues r (1 :: 1 :: zs) = (hardValues r (1 :: zs)).image flipParity := by
    ext v
    rw [mem_hardValues_unit_cons, mem_image_flipParity, mem_hardValues_unit_cons]
    constructor
    · rintro ⟨ys, move, drop, read⟩
      simp only [reductions, List.range_one, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.mem_map] at move
      rcases move with zero | ⟨ys, move, rfl⟩
      · subst ys
        simp [hardMass] at drop
      · have drop' : hardMass ys < hardMass zs := by simpa [hardMass] using drop
        have cost := hardMove_cost move drop'
        have below : hardMass (1 :: ys) < hardMass xs := by simpa [hardMass, mz] using drop
        have low := grundy_add_unit_flip r (1 :: ys) (by simp [hardMass, positiveCount]; omega)
        rw [low] at read
        exact ⟨ys, move, drop', by rw [←read, flipParity_twice]⟩
    · rintro ⟨ys, move, drop, read⟩
      have cost := hardMove_cost move drop
      have below : hardMass (1 :: ys) < hardMass xs := by simpa [hardMass, mz] using drop
      have low := grundy_add_unit_flip r (1 :: ys) (by simp [hardMass, positiveCount]; omega)
      exact ⟨1 :: ys, by simp [reductions, move], by simpa [hardMass] using drop,
        low.trans (by rw [read, flipParity_twice])⟩
  have w1 : r ≤ positiveCount ws := by omega
  have w2 : r ≤ positiveCount (1 :: ws) := by simp [positiveCount]; omega
  have w3 : r ≤ positiveCount (1 :: 1 :: ws) := by simp [positiveCount]; omega
  have pair₁ := lowerReady ws mass.symm (by omega)
  have pair₂ := lowerReady (1 :: ws) (by simpa [hardMass] using mass.symm)
    (by simp [positiveCount]; omega)
  rw [pair₁, image_flipParity_twice] at pair₂
  rw [grundy_perm r _ _ p, grundy_perm r _ _ (.cons _ p),
    grundy_unit_cons_step w3, grundy_unit_cons_step w2, grundy_unit_cons_step w1,
    pair₂, pair₁]
  exact mex_parity_after_three _ _
termination_by hardMass xs
decreasing_by all_goals exact below

theorem grundy_add_two_units (r : Nat) (xs : List Nat)
    (ready : r + hardMass xs + 1 ≤ positiveCount xs) :
    grundy r (1 :: 1 :: xs) = grundy r xs := by
  rw [grundy_add_unit_flip r (1 :: xs) (by simp [hardMass, positiveCount]; omega),
    grundy_add_unit_flip r xs ready, flipParity_twice]

#print axioms grundy_all_units
#print axioms grundy_add_unit_flip
#print axioms grundy_add_two_units

end GalesNim.Threshold
