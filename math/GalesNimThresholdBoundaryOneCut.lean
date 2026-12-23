module
public import GalesNimThresholdBoundaryTail
public import GalesNimThresholdBoundaryCone
public import GalesNimThresholdBoundarySwap
public import GalesNimThresholdBoundarySeedProof

@[expose] public section
namespace GalesNim.Threshold.Boundary
open Finset

theorem one_upper (D : Nat) : Tail (HighAt (some 1)) D (sharpCut D) := by
  intro r xs excess large
  have legal : r ≤ positiveCount xs := by omega
  refine ⟨g 1 r xs, value_g 1 r xs, ?_⟩
  by_cases zero : D=0
  · have wt := halfWeight_excess xs
    by_cases live : r < positiveCount xs
    · obtain ⟨v,hv,h⟩ := boundary_high (B:=fun _ => some 1) (fun _ => rfl)
        (show r+halfWeight xs < positiveCount xs by omega)
      rw [Option.some.inj ((value_g 1 r xs).symm.trans hv)]
      exact h
    rw [g_at_terminal 1 (by omega)]
    have h := grundy_high_xor r xs (by omega)
    rw [grundy_at_terminal (by omega)] at h
    exact h
  rw [sharpCut,ite_eq_right zero] at large
  by_cases short : positiveCount xs-r ≤ 5
  · exact (seed_verified r xs legal short (by omega)).2 (by omega)
  refine const_high_cone 1 5 9 (by decide) ?_ r xs (by omega) (by omega)
  intro t ys height budget
  exact (seed_verified t ys (by omega) (by omega) (by omega)).2 (by omega)

private theorem twos_counts (k : Nat) :
    positiveCount (List.replicate k 2 ++ [5,8]) = k+2 ∧
    hardCount (List.replicate k 2 ++ [5,8]) = k+2 ∧
    (List.replicate k 2 ++ [5,8]).sum = 2*k+13 := by
  induction k with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    simp [List.replicate_succ,positiveCount,hardCount,ih.1,ih.2.1,ih.2.2]
    omega

/-- Transfer the full unbounded lower family without a second menu table. -/
theorem one_twos_lower (k B : Nat) (all : Tail (StableAt (some 1)) (k+11) B) : k+2 ≤ B := by
  apply (twos_cut_iff k B).mp
  intro u hu
  let xs := List.replicate u 1 ++ (List.replicate k 2 ++ [5,8])
  obtain ⟨n,h,w⟩ := twos_counts k
  have count : positiveCount xs=k+2+u := by rw [positiveCount_unit_prefix,n]
  have cap : hardCount xs≤k+2 := by rw [hardCount_unit_prefix,h]
  have sum : xs.sum=u+(2*k+13) := by
    unfold xs
    rw [List.sum_append,w]
    simp
  have same := all (k+2) xs (by omega) (by omega)
  unfold StableAt at same
  rw [value_g,value_g,g_one_swap cap,g_one_swap
    (show hardCount (1::1::xs) ≤ k+2 by simpa [hardCount] using cap)] at same
  unfold twosRow
  rw [show u+2=2+u by omega,List.replicate_add,List.append_assoc]
  exact swap01_injective (Option.some.inj same).symm

private def oneWitness : Nat → List Nat
  | 1 => [2]
  | 2 => [3]
  | 3 => [2,3]
  | 4 => [2,4]
  | 5 => [3,4]
  | 6 => [2,3,4]
  | 7 => [2,3,5]
  | 8 => [2,4,5]
  | 9 => [2,3,4,4]
  | 10 => [2,4,4,4]
  | 11 => [1,3,4,4,4]
  | 12 => [2,3,4,4,4]
  | 13 => [1,2,4,4,4,4]
  | _ => []

private def oneFails (D : Nat) (xs : List Nat) : Prop :=
  xs.sum-positiveCount xs = D ∧ D/3 ≤ positiveCount xs ∧
    seedGuess (positiveCount xs-D/3) xs / 2 ≠ heapXor xs / 2

private instance (D : Nat) (xs : List Nat) : Decidable (oneFails D xs) := by
  unfold oneFails
  infer_instance

private theorem one_checks :
    (List.range 13).all (fun i => decide (oneFails (i+1) (oneWitness (i+1))))=true := by
  decide +kernel

theorem one_lower (D B : Nat) (high : Tail (HighAt (some 1)) D B) : sharpCut D ≤ B := by
  unfold sharpCut
  split
  · omega
  by_cases big : 14 ≤ D
  · have h := one_twos_lower (D-11) B (by
      rw [Nat.sub_add_cancel (by omega : 11≤D)]
      exact (tail_iff _ _ _).2.mpr high)
    omega
  have checks := one_checks
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at checks
  have fail := checks (D-1) (by omega)
  rw [show D-1+1=D by omega] at fail
  obtain ⟨ex,room,bad⟩ := fail
  by_contra! lt
  obtain ⟨v,hv,hi⟩ := high _ _ ex (by show positiveCount (oneWitness D)-D/3+B≤_;omega)
  rw [value_g,(seed_verified _ _ (Nat.sub_le _ _) (by omega) (by omega)).1] at hv
  exact bad (by rw [Option.some.inj hv,hi])

theorem one_high_iff (D B : Nat) : Tail (HighAt (some 1)) D B ↔ sharpCut D ≤ B :=
  ⟨one_lower D B,fun h r xs ex le => one_upper D r xs ex (by omega)⟩

#print axioms one_upper
#print axioms one_twos_lower
#print axioms one_lower
#print axioms one_high_iff
end GalesNim.Threshold.Boundary
