module
public import GalesNimThresholdHighXor
public import GalesNimThresholdBoundaryValue

@[expose] public section
namespace GalesNim.Threshold.Boundary

private theorem boundary_unequal {r u v : Nat} {B : List Nat → Option Nat} {xs ys : List Nat}
    (live : r < positiveCount xs) (move : ys ∈ reductions xs)
    (parent : value r B xs = some u) (child : value r B ys = some v) : u ≠ v := by
  rw [value_live B live] at parent
  intro same
  have eq := Option.some.inj parent
  exact mex_not_mem _ (mem_values.mpr ⟨ys,move,child.trans (congrArg some (eq.trans same).symm)⟩)

/-- Beyond the strict half-weight cutoff, arbitrary permutation-invariant
    boundary values and omitted terminal options can affect only bit zero. -/
theorem boundary_high {r : Nat} {B : List Nat → Option Nat}
    (symm : ∀ {xs ys : List Nat}, xs.Perm ys → B xs = B ys) {xs : List Nat}
    (ready : r + halfWeight xs < positiveCount xs) :
    ∃ v : Nat, value r B xs = some v ∧ v/2 = heapXor xs/2 := by
  generalize size : xs.sum = n
  induction n using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    have live : r < positiveCount xs := by omega
    refine ⟨mex (values r B xs),value_live B live,?_⟩
    have retain {ys : List Nat} (step : ys ∈ reductions xs)
        (diff : heapXor ys/2 ≠ heapXor xs/2) : r + halfWeight ys < positiveCount ys := by
      have := halfWeight_move step diff
      omega
    have child {ys : List Nat} (step : ys ∈ reductions xs)
        (diff : heapXor ys/2 ≠ heapXor xs/2) :
        ∃ v, value r B ys = some v ∧ v/2 = heapXor ys/2 := by
      have lt : ys.sum < n := (reductions_sum_lt step).trans_eq size
      exact ih _ lt (retain step diff) rfl
    rw [mex_pair_iff]
    constructor
    · intro k lower
      obtain ⟨ys,left,eq⟩ := reductions_xor_covers (xs := xs) (v := 2*(k/2)) (by omega)
      have diff : heapXor ys/2 ≠ heapXor xs/2 := by omega
      obtain ⟨zs,right,mate,link⟩ := mate_move left diff
      have band : heapXor zs/2 = k/2 := by
        unfold flipParity at mate
        split at mate <;> omega
      have other : heapXor zs/2 ≠ heapXor xs/2 := by omega
      obtain ⟨u,vu,hu⟩ := child left diff
      obtain ⟨v,vv,hv⟩ := child right other
      refine ⟨u,mem_values.mpr ⟨ys,left,vu⟩,v,mem_values.mpr ⟨zs,right,vv⟩,by omega,by omega,?_⟩
      rcases link with yz | zy
      · have := retain left diff
        exact boundary_unequal (by omega) yz vu vv
      · have := retain right other
        exact (boundary_unequal (by omega) zy vv vu).symm
    · intro u hu v hv bu bv
      obtain ⟨ys,left,vu⟩ := mem_values.mp hu
      obtain ⟨zs,right,vv⟩ := mem_values.mp hv
      have label {ws : List Nat} {w : Nat} (step : ws ∈ reductions xs)
          (valueEq : value r B ws = some w) (band : w/2 = heapXor xs/2) :
          heapXor ws/2 = heapXor xs/2 := by
        by_contra ne
        obtain ⟨t,vt,ht⟩ := child step ne
        have same := Option.some.inj (vt.symm.trans valueEq)
        omega
      have ly := label left vu bu
      have lz := label right vv bv
      rcases odd_square (same_band_move left ly) (same_band_move right lz) with
        perm | ⟨ws,first,second,le,big⟩
      · exact Option.some.inj (vu.symm.trans ((value_perm symm perm).trans vv))
      · have lt : ws.sum < n :=
          ((reductions_sum_lt first.move).trans (reductions_sum_lt left)).trans_eq size
        have ok : r + halfWeight ws < positiveCount ws := by omega
        obtain ⟨w,vw,hw⟩ := ih _ lt ok rfl
        have yl : r < positiveCount ys := by
          have := reductions_positive_count_ge left
          omega
        have zl : r < positiveCount zs := by
          have := reductions_positive_count_ge right
          omega
        have wu := boundary_unequal yl first.move vu vw
        have wv := boundary_unequal zl second.move vv vw
        have bw := first.band.trans ly
        omega

#print axioms boundary_high
end GalesNim.Threshold.Boundary
