module

public import GalesNimThresholdOptimalCut
public import GalesNimThresholdHighCone
public import GalesNimThresholdSeedProof

@[expose] public section
namespace GalesNim.Threshold

/-- Exact uniform onset, simultaneously for all stopping thresholds. -/
def sharpCut (D : Nat) : Nat :=
  if D=0 then 0 else max (D/3+1) (D-9)

/-- At slack five, the fourteen units of excess fit into one verified
section. Above this section propagate along the cone D ≤ slack + 9. -/
theorem sharp_high (D : Nat) : UniformHighOn (ExcessTail D (sharpCut D)) := by
  rintro r xs ⟨excess,large⟩
  unfold sharpCut at large
  by_cases zero : D=0
  · exact grundy_high_xor r xs (by have := halfWeight_excess xs; omega)
  rw [ite_eq_right zero] at large
  by_cases short : positiveCount xs-r≤5
  · exact (seed_verified r xs (by omega) short (by omega)).2 (by omega)
  refine high_cone 5 9 (by decide) ?_ r xs (by omega) (by omega)
  intro t ys height budget
  exact (seed_verified t ys (by omega) (by omega) (by omega)).2 (by omega)

private def smallExample : Nat → List Nat
  | 1 => [2]
  | 2 => [3]
  | 3 => [2,3]
  | 4 => [2,4]
  | 5 => [2,2,2,3]
  | 6 => [2,3,4]
  | 7 => [2,3,5]
  | 8 => [2,2,2,3,4]
  | 9 => [1,2,3,4,4]
  | 10 => [2,3,4,5]
  | 11 => [1,2,2,2,3,4,4]
  | 12 => [1,1,2,3,4,4,4]
  | 13 => [1,1,2,3,4,4,5]
  | _ => []

private def failsAt (D : Nat) (xs : List Nat) : Prop :=
  xs.sum-positiveCount xs=D ∧ D/3≤positiveCount xs ∧
    seedGuess (positiveCount xs-D/3) xs/2 ≠ heapXor xs/2

private instance (D : Nat) (xs : List Nat) : Decidable (failsAt D xs) := by
  unfold failsAt
  infer_instance

private theorem small_checks :
    (List.range 13).all (fun i=>decide (failsAt (i+1) (smallExample (i+1))))=true := by
  decide +kernel

theorem sharp_lower (D : Nat) : sharpCut D ≤ optimalPointCut D := by
  unfold sharpCut
  split
  · omega
  have bound := optimalPointCut_bounds D
  by_cases big : 14≤D
  · omega
  have checks := small_checks
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at checks
  have fail := checks (D-1) (by omega)
  rw [show D-1+1=D by omega] at fail
  obtain ⟨ex,room,bad⟩ := fail
  have hit := high_failure_lower ex (Nat.sub_le _ (D/3)) (by
    rw [(seed_verified _ _ (Nat.sub_le _ _) (by omega) (by omega)).1]
    exact bad)
  omega

theorem optimalPointCut_exact (D : Nat) : optimalPointCut D = sharpCut D :=
  Nat.le_antisymm ((optimal_le_iff _ _).mpr
    ((uniform_two_iff_high _ _).mpr (sharp_high D))) (sharp_lower D)

theorem optimalPointCut_large (D : Nat) (large : 14≤D) : optimalPointCut D = D-9 := by
  rw [optimalPointCut_exact,sharpCut,ite_eq_right (by omega)]
  omega

theorem two_cut_iff (D B : Nat) : UniformTwoOn (ExcessTail D B) ↔ sharpCut D≤B := by
  rw [←optimal_le_iff,optimalPointCut_exact]

theorem flip_cut_iff (D B : Nat) : UniformFlipOn (ExcessTail D B) ↔ sharpCut D≤B := by
  rw [←uniform_two_iff_flip,two_cut_iff]

theorem high_cut_iff (D B : Nat) : UniformHighOn (ExcessTail D B) ↔ sharpCut D≤B := by
  rw [←uniform_two_iff_high,two_cut_iff]

#print axioms sharp_high
#print axioms sharp_lower
#print axioms optimalPointCut_exact
#print axioms optimalPointCut_large
#print axioms two_cut_iff
#print axioms flip_cut_iff
#print axioms high_cut_iff

end GalesNim.Threshold
