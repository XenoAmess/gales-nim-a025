module

public import GalesNimThresholdCutEquivalence

@[expose] public section
namespace GalesNim.Threshold

/-- Excess minus half-weight cannot increase when a single heap shrinks. -/
private theorem cone_gap_move {xs ys : List Nat} (step : ys∈reductions xs) :
    ys.sum+positiveCount xs+halfWeight xs ≤ xs.sum+positiveCount ys+halfWeight ys := by
  induction xs generalizing ys with
  | nil => simp [reductions] at step
  | cons x xs ih =>
    simp only [reductions,List.mem_append,List.mem_map,List.mem_range] at step
    rcases step with ⟨v,less,rfl⟩|⟨zs,move,rfl⟩
    · simp only [List.sum_cons,positiveCount,halfWeight,halfCost]
      split_ifs <;> omega
    · have rest := ih move
      simp only [List.sum_cons,positiveCount,halfWeight]
      omega

private theorem cone_of_stone_balance {r d : Nat} {xs ys : List Nat}
    (liveX : r≤positiveCount xs) (liveY : r≤positiveCount ys)
    (cone : xs.sum-positiveCount xs≤positiveCount xs-r+d)
    (balance : ys.sum+2*positiveCount xs≤xs.sum+2*positiveCount ys) :
    ys.sum-positiveCount ys≤positiveCount ys-r+d := by
  have xRoom := halfWeight_excess xs
  have yRoom := halfWeight_excess ys
  omega

private theorem cone_off_label {r d : Nat} {xs ys : List Nat}
    (liveX : r≤positiveCount xs) (liveY : r≤positiveCount ys)
    (cone : xs.sum-positiveCount xs≤positiveCount xs-r+d)
    (step : ys∈reductions xs) (different : heapXor ys/2≠heapXor xs/2) :
    ys.sum-positiveCount ys≤positiveCount ys-r+d := by
  have gap := cone_gap_move step
  have load := halfWeight_move step different
  exact cone_of_stone_balance liveX liveY cone (by omega)

private theorem cone_square_count {xs ys ws : List Nat}
    (left : OddDrop xs ys) (right : OddDrop ys ws)
    (load : positiveCount xs+halfWeight ws≤positiveCount ws+halfWeight xs) :
    positiveCount xs≤positiveCount ws+1 := by
  rcases left.account with ⟨leftCount,leftLoad,_⟩|⟨leftCount,_,_⟩ <;>
    rcases right.account with ⟨rightCount,rightLoad,_⟩|⟨rightCount,_,_⟩ <;> omega

/-- A linear cone of high-bit agreement propagates from its bottom slack.
Off-label moves stay in the cone, and distinct same-label moves admit a
common successor in the cone. -/
theorem high_cone (s d : Nat) (pos : 0<s)
    (seed : ∀ r xs, positiveCount xs = r+s → xs.sum-positiveCount xs ≤ s+d →
      grundy r xs/2 = heapXor xs/2)
    (r : Nat) (xs : List Nat) (large : r+s ≤ positiveCount xs)
    (cone : xs.sum-positiveCount xs ≤ positiveCount xs-r+d) :
    grundy r xs/2 = heapXor xs/2 := by
  by_cases bottom : positiveCount xs=r+s
  · exact seed r xs bottom (by omega)
  have live : r<positiveCount xs := by omega
  have childLarge {ys} (step : ys∈reductions xs) : r+s≤positiveCount ys := by
    have close := reductions_positive_count_ge step
    omega
  have childCone {ys} (step : ys∈reductions xs) (off : heapXor ys/2≠heapXor xs/2) :
      ys.sum-positiveCount ys≤positiveCount ys-r+d :=
    cone_off_label (by omega) (by have := childLarge step; omega) cone step off
  rw [grundy_at_live live, mex_pair_iff]
  constructor
  · intro v below
    obtain ⟨ys,move,labelY⟩ := reductions_xor_covers (v:=2*(v/2)) (xs:=xs) (by omega)
    have offY : heapXor ys/2≠heapXor xs/2 := by omega
    obtain ⟨zs,other,flipLabel,compare⟩ := mate_move move offY
    have labelZ : heapXor zs/2=v/2 := by unfold flipParity at flipLabel; split at flipLabel <;> omega
    have offZ : heapXor zs/2≠heapXor xs/2 := by omega
    have yRank := reductions_sum_lt move
    have zRank := reductions_sum_lt other
    have y := high_cone s d pos seed r ys (childLarge move) (childCone move offY)
    have z := high_cone s d pos seed r zs (childLarge other) (childCone other offZ)
    refine ⟨grundy r ys,mem_optionValues.mpr ⟨ys,move,rfl⟩,
      grundy r zs,mem_optionValues.mpr ⟨zs,other,rfl⟩,by omega,by omega,?_⟩
    exact compare.elim
      (fun e=>distinct_live_child (by have := childLarge move; omega) e)
      (fun e=>(distinct_live_child (by have := childLarge other; omega) e).symm)
  · intro v hv t ht lv lt
    obtain ⟨ys,move,rfl⟩ := mem_optionValues.mp hv
    obtain ⟨zs,other,rfl⟩ := mem_optionValues.mp ht
    have yRank := reductions_sum_lt move
    have zRank := reductions_sum_lt other
    have labelY : heapXor ys/2=heapXor xs/2 := by
      by_contra off
      have y := high_cone s d pos seed r ys (childLarge move) (childCone move off)
      exact off (y.symm.trans lv)
    have labelZ : heapXor zs/2=heapXor xs/2 := by
      by_contra off
      have z := high_cone s d pos seed r zs (childLarge other) (childCone other off)
      exact off (z.symm.trans lt)
    have left := same_band_move move labelY
    have right := same_band_move other labelZ
    rcases odd_square left right with perm|⟨ws,next,also,load,_⟩
    · exact grundy_perm _ _ _ perm
    have count := cone_square_count left next load
    have close : r+s≤positiveCount ws := by omega
    have nextRank := reductions_sum_lt next.move
    have room : ws.sum-positiveCount ws≤positiveCount ws-r+d :=
      cone_of_stone_balance (by omega) (by omega) cone (by omega)
    have w := high_cone s d pos seed r ws close room
    have labelW := next.band.trans labelY
    have diffY := distinct_live_child (by have := childLarge move; omega : r<positiveCount ys) next.move
    have diffZ := distinct_live_child (by have := childLarge other; omega : r<positiveCount zs) also.move
    omega
termination_by xs.sum
decreasing_by all_goals omega

#print axioms high_cone

end GalesNim.Threshold
