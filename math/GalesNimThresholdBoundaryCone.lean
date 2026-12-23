module
public import GalesNimThresholdBoundaryOne
public import GalesNimThresholdBoundaryHigh
import all GalesNimThresholdHighCone

@[expose] public section
namespace GalesNim.Threshold.Boundary

/-- A linear cone of high-bit agreement propagates from its bottom slack.
Off-label moves stay in the cone, and distinct same-label moves admit a
common successor in the cone. -/
theorem const_high_cone (c s d : Nat) (pos : 0<s)
    (seed : ∀ r xs, positiveCount xs = r+s → xs.sum-positiveCount xs ≤ s+d →
      g c r xs/2 = heapXor xs/2)
    (r : Nat) (xs : List Nat) (large : r+s ≤ positiveCount xs)
    (cone : xs.sum-positiveCount xs ≤ positiveCount xs-r+d) :
    g c r xs/2 = heapXor xs/2 := by
  by_cases bottom : positiveCount xs=r+s
  · exact seed r xs bottom (by omega)
  have live : r<positiveCount xs := by omega
  have childLarge {ys} (step : ys∈reductions xs) : r+s≤positiveCount ys := by
    have close := reductions_positive_count_ge step
    omega
  have childCone {ys} (step : ys∈reductions xs) (off : heapXor ys/2≠heapXor xs/2) :
      ys.sum-positiveCount ys≤positiveCount ys-r+d :=
    cone_off_label (by omega) (by have := childLarge step; omega) cone step off
  rw [g_at_live c live, mex_pair_iff]
  constructor
  · intro v below
    obtain ⟨ys,move,labelY⟩ := reductions_xor_covers (v:=2*(v/2)) (xs:=xs) (by omega)
    have offY : heapXor ys/2≠heapXor xs/2 := by omega
    obtain ⟨zs,other,flipLabel,compare⟩ := mate_move move offY
    have labelZ : heapXor zs/2=v/2 := by unfold flipParity at flipLabel; split at flipLabel <;> omega
    have offZ : heapXor zs/2≠heapXor xs/2 := by omega
    have yRank := reductions_sum_lt move
    have zRank := reductions_sum_lt other
    have y := const_high_cone c s d pos seed r ys (childLarge move) (childCone move offY)
    have z := const_high_cone c s d pos seed r zs (childLarge other) (childCone other offZ)
    refine ⟨g c r ys,mem_gOptions.mpr ⟨ys,move,rfl⟩,
      g c r zs,mem_gOptions.mpr ⟨zs,other,rfl⟩,by omega,by omega,?_⟩
    exact compare.elim
      (fun e=>g_distinct_live_child c (by have := childLarge move; omega) e)
      (fun e=>(g_distinct_live_child c (by have := childLarge other; omega) e).symm)
  · intro v hv t ht lv lt
    obtain ⟨ys,move,rfl⟩ := mem_gOptions.mp hv
    obtain ⟨zs,other,rfl⟩ := mem_gOptions.mp ht
    have yRank := reductions_sum_lt move
    have zRank := reductions_sum_lt other
    have labelY : heapXor ys/2=heapXor xs/2 := by
      by_contra off
      have y := const_high_cone c s d pos seed r ys (childLarge move) (childCone move off)
      exact off (y.symm.trans lv)
    have labelZ : heapXor zs/2=heapXor xs/2 := by
      by_contra off
      have z := const_high_cone c s d pos seed r zs (childLarge other) (childCone other off)
      exact off (z.symm.trans lt)
    have left := same_band_move move labelY
    have right := same_band_move other labelZ
    rcases odd_square left right with perm|⟨ws,next,also,load,_⟩
    · exact g_perm c _ _ _ perm
    have count := cone_square_count left next load
    have close : r+s≤positiveCount ws := by omega
    have nextRank := reductions_sum_lt next.move
    have room : ws.sum-positiveCount ws≤positiveCount ws-r+d :=
      cone_of_stone_balance (by omega) (by omega) cone (by omega)
    have w := const_high_cone c s d pos seed r ws close room
    have labelW := next.band.trans labelY
    have diffY := g_distinct_live_child c (by have := childLarge move; omega : r<positiveCount ys) next.move
    have diffZ := g_distinct_live_child c (by have := childLarge other; omega : r<positiveCount zs) also.move
    omega
termination_by xs.sum
decreasing_by all_goals omega

/-- Only positions at the base of the cone whose half-weight reaches
    the chosen slack need a separate calculation. -/
theorem const_high_cone_seed (c s d : Nat) (pos : 0 < s)
    (seed : ∀ r xs, positiveCount xs = r+s → s ≤ halfWeight xs →
      xs.sum-positiveCount xs ≤ s+d → g c r xs/2 = heapXor xs/2)
    (r : Nat) (xs : List Nat) (large : r+s ≤ positiveCount xs)
    (cone : xs.sum-positiveCount xs ≤ positiveCount xs-r+d) :
    g c r xs/2 = heapXor xs/2 := by
  refine const_high_cone c s d pos ?_ r xs large cone
  intro t ys bottom excess
  by_cases big : s ≤ halfWeight ys
  · exact seed t ys bottom big excess
  obtain ⟨v,hv,high⟩ := boundary_high (B := fun _ => some c) (fun _ => rfl)
    (r := t) (xs := ys) (by omega)
  rw [value_g] at hv
  rw [Option.some.inj hv,high]

#print axioms const_high_cone
#print axioms const_high_cone_seed
end GalesNim.Threshold.Boundary
