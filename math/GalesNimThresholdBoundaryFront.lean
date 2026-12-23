module
public import GalesNimThresholdBoundaryReply
public import GalesNimThresholdBoundaryDichotomy

@[expose] public section
namespace GalesNim.Threshold.Boundary
open Finset

def frontTail (u : Nat) : List Nat := List.replicate u 1 ++ [5,8]

private theorem front_eq_zero (k u : Nat) :
    repeatTwo 0 2 (frontTail u) k = twosFront k u := by
  rw [repeatTwo,g_zero,←twos_front_exact,twosRow,Nat.add_comm 2 k]
  apply grundy_perm
  unfold frontTail
  rw [←List.append_assoc,←List.append_assoc]
  exact List.Perm.append_right _ List.perm_append_comm

private theorem front_eq_one (k u : Nat) :
    repeatTwo 1 2 (frontTail u) k = swap01 (twosFront k u) := by
  have cap : hardCount (List.replicate k 2 ++ frontTail u) ≤ 2+k := by
    induction k with
    | zero =>
      rw [List.replicate_zero,List.nil_append,frontTail,hardCount_unit_prefix]
      decide
    | succ k ih => simp [List.replicate_succ,hardCount];omega
  rw [←front_eq_zero,repeatTwo,repeatTwo,g_zero,g_one_swap cap]

theorem front_eq (c : Nat) (small : c ≤ 1) (k u : Nat) :
    repeatTwo c 2 (frontTail u) k =
      (if c=0 then twosFront k u else swap01 (twosFront k u)) := by
  rcases (show c=0 ∨ c=1 by omega) with rfl|rfl
  · exact front_eq_zero k u
  · exact front_eq_one k u

private theorem front_compare (c : Nat) (small : c ≤ 1) (i j u : Nat) :
    repeatTwo c 2 (frontTail u) i = repeatTwo c 2 (frontTail u) j ↔
    twosFront i u = twosFront j u := by
  rw [front_eq c small,front_eq c small]
  split
  · rfl
  · exact swap01_injective.eq_iff

theorem front_step (c : Nat) (small : c≤1) (k u : Nat) :
    repeatTwo c 2 (frontTail u) k ≠ repeatTwo c 2 (frontTail u) (k+2) ↔ u=k+3 := by
  rw [ne_eq,front_compare c small]
  unfold twosFront
  rw [show (k+2)%2=k%2 by omega]
  split_ifs <;> omega

theorem front_cut (c : Nat) (small : c≤1) (B u : Nat) :
    (∀ k≥B, repeatTwo c 2 (frontTail u) k = repeatTwo c 2 (frontTail u) (k+2)) ↔ u-2≤B := by
  constructor
  · intro all
    by_contra! early
    exact (front_step c small (u-3) u).mpr (by omega) (all _ (by omega))
  · intro late k hk
    by_contra bad
    have := (front_step c small k u).mp bad
    omega

/-- A single tail with one or i+3 units separates any two counts i<j. -/
theorem front_separates (c : Nat) (small : c ≤ 1) (i j : Nat) (lt : i < j) :
    ∃ u, 1≤u ∧ u≤i+3 ∧
      repeatTwo c 2 (frontTail u) i ≠ repeatTwo c 2 (frontTail u) j := by
  by_cases same : i%2=j%2
  · refine ⟨i+3,by omega,le_rfl,?_⟩
    rw [ne_eq,front_compare c small]
    unfold twosFront
    rw [same]
    split_ifs <;> first | contradiction | omega
  · refine ⟨1,le_rfl,by omega,?_⟩
    rw [ne_eq,front_compare c small]
    unfold twosFront
    split_ifs <;> first | contradiction | omega

theorem front_tail_size (u : Nat) :
    positiveCount (frontTail u)=u+2 ∧ (frontTail u).sum-positiveCount (frontTail u)=11 := by
  rw [frontTail,positiveCount_unit_prefix,List.sum_append]
  simp [positiveCount]
  omega

#print axioms front_eq
#print axioms front_step
#print axioms front_cut
#print axioms front_separates
#print axioms front_tail_size
end GalesNim.Threshold.Boundary
