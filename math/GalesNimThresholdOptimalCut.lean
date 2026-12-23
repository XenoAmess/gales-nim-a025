module

public import GalesNimThresholdTwosAll
public import GalesNimThresholdCutEquivalence

@[expose] public section
namespace GalesNim.Threshold

/-- For k two-heaps and the two special heaps 5 and 8, with r=k+2,
the slack equals the unit count. Its exact two-step cutoff is k+2. -/
theorem twos_cut_iff (k t : Nat) :
    (∀ u≥t, twosRow k u 5 8=twosRow k (u+2) 5 8) ↔ k+2≤t := by
  constructor
  · intro all
    by_contra! small
    exact twos_failure k (all (k+1) (by omega))
  · intro big u hu
    rw [twos_front_exact,twos_front_exact]
    unfold twosFront
    simp only [ite_eq_right (show u≠0 by omega),ite_eq_right (show u≠1 by omega),
      ite_eq_right (show u+2≠0 by omega),ite_eq_right (show u+2≠1 by omega),
      ite_eq_right (show ¬u≤k+1 by omega),ite_eq_right (show ¬u+2≤k+1 by omega),
      show (u+2)%2=u%2 by omega]

private theorem twos_count (k : Nat) :
    positiveCount (List.replicate k 2 ++ [5,8])=k+2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,positiveCount,ih]

theorem twos_lower (k : Nat) : k+2≤optimalPointCut (k+11) := by
  have all := (optimal_le_iff (k+11) _).mp le_rfl
  apply (twos_cut_iff k _).mp
  intro u hu
  unfold twosRow
  rw [show u+2=2+u by omega,List.replicate_add,List.append_assoc]
  apply all (k+2) (List.replicate u 1 ++ (List.replicate k 2 ++ [5,8]))
  unfold ExcessTail
  rw [positiveCount_unit_prefix,twos_count]
  have rep (n a : Nat) : (List.replicate n a).sum=n*a := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.replicate_succ,ih,Nat.succ_mul,Nat.add_comm]
  simp [rep]
  omega

theorem singleton_lower {D : Nat} (pos : 0<D) : 1≤optimalPointCut D := by
  have bound := high_failure_lower (xs:=[D+1]) (r:=1) (D:=D)
    (by simp [positiveCount]) (by simp [positiveCount]) (by
      rw [grundy_at_terminal (xs:=[D+1]) (by simp [positiveCount])]
      simp [heapXor]
      omega)
  omega

/-- The optimal uniform two-step onset lies in a constant-width
interval, simultaneously for every excess and every threshold. -/
theorem optimalPointCut_bounds (D : Nat) :
    D-9≤optimalPointCut D ∧ optimalPointCut D≤D := by
  refine ⟨?_,optimalPointCut_le D⟩
  by_cases h : 11≤D
  · have b := twos_lower (D-11)
    rw [Nat.sub_add_cancel h] at b
    omega
  by_cases small : D=0
  · omega
  have := singleton_lower (D:=D) (by omega)
  omega

/-- Explicit modulus for convergence of the ratio to one, using only
natural numbers. For D positive the relative error is at most 1/m. -/
theorem optimalPointCut_rate (D m : Nat) (big : 9*m≤D) :
    m*(D-optimalPointCut D)≤D := by
  have h := optimalPointCut_bounds D
  exact (Nat.mul_le_mul_left m (by omega : D-optimalPointCut D≤9)).trans
    (by rwa [Nat.mul_comm])

#print axioms twos_cut_iff
#print axioms twos_lower
#print axioms optimalPointCut_bounds
#print axioms optimalPointCut_rate

end GalesNim.Threshold
