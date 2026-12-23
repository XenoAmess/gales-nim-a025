module
public import GalesNimThresholdBoundaryGrid

@[expose] public section
namespace GalesNim.Threshold.Boundary
open Finset

/-- The boundary occupies neither of the two smallest finite values. -/
def Outside (c : Option Nat) : Prop := c ≠ some 0 ∧ c ≠ some 1

private theorem at_most_one (S : Finset Nat) (z : Option Nat) (k : Nat)
    (miss : ∀ i ∈ S, k≤i → i<k+2 → z=some i) : mex S < k+2 := by
  by_contra! big
  have a := miss k (mem_of_lt_mex (by omega)) le_rfl (by omega)
  have b := miss (k+1) (mem_of_lt_mex (by omega)) (by omega) (by omega)
  exact Nat.ne_of_lt (Nat.lt_succ_self k) (Option.some.inj (a.symm.trans b))

private theorem first_pair (z c : Option Nat) (h : Outside c) :
    mex (([z,c,c].filterMap id).toFinset) < 2 := by
  refine at_most_one _ z 0 ?_
  intro i hi _ lt
  have miss : c ≠ some i := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact h.1
    · exact h.2
  symm
  simpa [List.mem_filterMap,Ne.symm miss] using hi

private theorem alternate (z : Option Nat) {a b i : Nat} (ha : a/2=i%2) (hb : b/2=i%2)
    (ab : a≠b) : mex (([z,some a,some b].filterMap id).toFinset)/2=(i+1)%2 := by
  let S := ([z,some a,some b].filterMap id).toFinset
  have mem (v : Nat) : v∈S ↔ z=some v ∨ a=v ∨ b=v := by simp [S,List.mem_filterMap];grind
  change mex S / 2 = _
  have avoid := (mem _).not.mp (mex_not_mem S)
  by_cases h : i%2=0
  · have upper : mex S < 2+2 := by
      refine at_most_one S z 2 ?_
      intro v hv lo _
      have := (mem v).mp hv
      exact this.resolve_right (by omega)
    omega
  · have upper : mex S < 0+2 := by
      refine at_most_one S z 0 ?_
      intro v hv _ lt
      exact ((mem v).mp hv).resolve_right (by omega)
    omega

theorem grid_apart (c : Option Nat) {r j : Nat} (hj : j+1 ≤ r) (s : Nat) :
    grid c r (s+1) j ≠ grid c r (s+1) (j+1) := by
  rw [grid_step c hj s]
  intro eq
  let S := ([grid c r (s+1) j, grid c r s j, grid c r s (j+1)].filterMap id).toFinset
  apply mex_not_mem S
  exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨grid c r (s+1) j,List.mem_cons_self,eq⟩)

theorem grid_strip {c : Option Nat} (outside : Outside c) {r j s : Nat}
    (lo : s≤j) (hi : j≤r) :
    ∃ v, grid c r (s+1) j=some v ∧ v/2=s%2 := by
  induction s generalizing j with
  | zero =>
    cases j with
    | zero =>
      rw [grid_base c r 0,grid_zero c (Nat.zero_le _)]
      refine ⟨_,rfl,?_⟩
      have h := mex_le_card ([c].filterMap id).toFinset
      have le : ([c].filterMap id).toFinset.card ≤ 1 :=
        (List.toFinset_card_le _).trans (List.length_filterMap_le ..)
      omega
    | succ j =>
      rw [grid_step c hi 0,grid_zero c (show j≤r by omega),grid_zero c hi]
      exact ⟨_,rfl,Nat.div_eq_of_lt (first_pair _ _ outside)⟩
  | succ s ih =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨a,va,ha⟩ := ih (j:=j) (by omega) (by omega)
      obtain ⟨b,vb,hb⟩ := ih (j:=j+1) (by omega) hi
      have diff := grid_apart c hi s
      rw [va,vb] at diff
      rw [grid_step c hi (s+1),va,vb]
      exact ⟨_,rfl,alternate _ ha hb (fun eq => diff (congrArg some eq))⟩

#print axioms grid_apart
#print axioms grid_strip
end GalesNim.Threshold.Boundary
