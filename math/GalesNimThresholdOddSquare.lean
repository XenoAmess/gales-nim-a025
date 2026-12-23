module

public import GalesNimThresholdMateMove
public import GalesNimThresholdHalfWeight

@[expose] public section
namespace GalesNim.Threshold

variable {xs ys zs : List Nat}

/-- An odd decrement either uses a unit, or releases a full unit of weight. -/
theorem OddDrop.account (step : OddDrop xs ys) :
    (positiveCount ys + 1 = positiveCount xs ∧ halfWeight ys=halfWeight xs ∧
      (1::ys).Perm (0::xs)) ∨
    (positiveCount ys=positiveCount xs ∧ halfWeight ys+1=halfWeight xs ∧ 2≤halfWeight xs) := by
  induction step with
  | head n xs =>
    by_cases zero : n=0
    · subst n
      exact Or.inl ⟨by simp [positiveCount],by simp [halfWeight,halfCost],.swap _ _ _⟩
    right
    have h : 0<n := by omega
    simp [positiveCount,halfWeight,halfCost,show 2*n≠0 by omega,show ¬2*n<2 by omega,
      show ¬2*n+1<2 by omega]
    omega
  | tail x step ih =>
    simp only [positiveCount,halfWeight]
    rcases ih with ⟨ct,wt,perm⟩|⟨ct,wt,large⟩
    · left
      exact ⟨by omega,by omega,(List.Perm.swap _ _ _).trans
        ((List.Perm.cons x perm).trans (.swap _ _ _))⟩
    exact .inr ⟨by omega,by omega,by omega⟩

private def Square (xs ys zs : List Nat) : Prop :=
  ys.Perm zs ∨ ∃ ws, OddDrop ys ws ∧ OddDrop zs ws ∧
    positiveCount xs + halfWeight ws ≤ positiveCount ws + halfWeight xs ∧ 2≤halfWeight xs

private theorem Square.symm (h : Square xs ys zs) : Square xs zs ys := by
  rcases h with p|⟨ws,l,r,le,big⟩
  · exact .inl p.symm
  exact .inr ⟨ws,r,l,le,big⟩

private theorem head_square (n : Nat) (step : OddDrop xs ys) :
    Square ((2*n+1)::xs) ((2*n)::xs) ((2*n+1)::ys) := by
  by_cases zero : n=0
  · subst n
    rcases step.account with ⟨_,_,perm⟩|⟨ct,wt,big⟩
    · exact .inl perm.symm
    exact .inr ⟨0::ys,.tail _ step,.head 0 ys,
      by simp [positiveCount,halfWeight,halfCost]; omega,by simp [halfWeight,halfCost]; omega⟩
  refine .inr ⟨(2*n)::ys,.tail _ step,.head _ _,?_,?_⟩
  · simp only [positiveCount,halfWeight,halfCost]
    rcases step.account with h|h <;> split_ifs <;> omega
  · simp only [halfWeight,halfCost]
    split <;> omega

/-- For unlike options in the same xor pair, the two orders of play
give a common child. At most one of the moves can cost a unit. -/
theorem odd_square (left : OddDrop xs ys) (right : OddDrop xs zs) :
    ys.Perm zs ∨ ∃ ws, OddDrop ys ws ∧ OddDrop zs ws ∧
      positiveCount xs + halfWeight ws ≤ positiveCount ws + halfWeight xs ∧ 2≤halfWeight xs := by
  change Square xs ys zs
  induction left generalizing zs with
  | head n xs =>
    generalize eq : 2*n+1=a at right
    cases right with
    | head k =>
      rw [show k=n by omega]
      exact .inl .rfl
    | tail _ h =>
      subst a
      exact head_square n h
  | tail x left ih =>
    cases right with
    | head n => exact (head_square n left).symm
    | tail _ h =>
      rcases ih h with p|⟨ws,l,r,le,big⟩
      · exact .inl (.cons x p)
      exact .inr ⟨x::ws,.tail _ l,.tail _ r,
        by simp only [positiveCount,halfWeight]; omega,by simp only [halfWeight]; omega⟩

#print axioms OddDrop.account
#print axioms odd_square

end GalesNim.Threshold
