module

public import GalesNimThresholdTwosPilot

@[expose] public section
namespace GalesNim.Threshold

private def SameCell (k u m v : Nat) : Prop :=
  k%2=m%2 ∧ u%2=v%2 ∧ (u=v ∨ 3≤u ∧ 3≤v) ∧ (u≤k+1 ↔ v≤m+1)

private theorem cell_value {k u m v : Nat} (same : SameCell k u m v) :
    twosCandidate k u=twosCandidate m v := by
  rcases same with ⟨pk,pu,small,align⟩
  have cut : (if u<3 then u else if u%2=1 then 3 else 4) =
      (if v<3 then v else if v%2=1 then 3 else 4) := by split_ifs <;> omega
  have move : twosFront k u=twosFront m v := by
    unfold twosFront
    simp only [pk,pu,align,show (u=0 ↔ v=0) by omega,show (u=1 ↔ v=1) by omega]
  funext a b
  simp only [twosCandidate,move,pk,cut]

private def SameStencil (k u m v : Nat) : Prop :=
  (0<k ↔ 0<m) ∧ SameCell k u m v ∧ SameCell k (u-1) m (v-1) ∧
    SameCell (k-1) u (m-1) v ∧ SameCell (k-1) (u-1) (m-1) (v-1)

private theorem stencil_step {k u : Nat} (outside : ¬(k<7 ∧ u<7)) :
    ∃ m v, m+v<k+u ∧ SameStencil k u m v := by
  by_cases large : 3≤k
  · by_cases long : 6≤u
    · refine ⟨k-2,u-2,by omega,?_⟩
      unfold SameStencil SameCell
      omega
    refine ⟨k-2,u,by omega,?_⟩
    unfold SameStencil SameCell
    omega
  refine ⟨k,u-2,by omega,?_⟩
  unfold SameStencil SameCell
  omega

theorem twos_candidate_rule (k u a b : Nat) (ha : a≤5) (hb : b≤8) :
    twosCandidate k u a b =
      if twosLive u a b then mex (twosMenu twosCandidate k u a b) else 0 := by
  by_cases inside : k<7 ∧ u<7
  · exact pilot_rule inside.1 inside.2 ha hb
  obtain ⟨m,v,lt,pos,here,left,up,corner⟩ := stencil_step inside
  have live : twosLive u a b ↔ twosLive v a b := by
    unfold twosLive
    unfold SameCell at here
    omega
  have rec' := twos_candidate_rule m v a b ha hb
  unfold twosMenu at *
  simp only [cell_value here,cell_value left,cell_value up,cell_value corner,pos,live]
  exact rec'
termination_by k+u

/-- The actual Gale SG values agree on the entire unbounded quadrant,
including the distinguished slots when either or both have vanished. -/
theorem twos_identification (k u a b : Nat) (ha : a≤5) (hb : b≤8) :
    twosRow k u a b=twosCandidate k u a b := by
  rw [twos_rule,twos_candidate_rule k u a b ha hb]
  split
  next live =>
    have pos : 0<u := by
      simp only [twosLive,positiveCount] at live
      split_ifs at live <;> omega
    have l : (Finset.range a).image (fun i=>twosRow k u i b) =
        (Finset.range a).image (fun i=>twosCandidate k u i b) := by
      apply Finset.image_congr
      intro i hi
      have h := Finset.mem_range.mp hi
      exact twos_identification k u i b (by omega) hb
    have r : (Finset.range b).image (fun j=>twosRow k u a j) =
        (Finset.range b).image (fun j=>twosCandidate k u a j) := by
      apply Finset.image_congr
      intro j hj
      have h := Finset.mem_range.mp hj
      exact twos_identification k u a j ha (by omega)
    have prev := twos_identification k (u-1) a b ha hb
    unfold twosMenu
    rw [l,r,prev]
    by_cases hk : 0<k
    · rw [ite_eq_left hk,ite_eq_left hk,twos_identification (k-1) u a b ha hb,
        twos_identification (k-1) (u-1) a b ha hb]
    rw [ite_eq_right hk,ite_eq_right hk]
  rfl
termination_by k+u+a+b
decreasing_by all_goals omega

theorem twos_front_exact (k u : Nat) : twosRow k u 5 8=twosFront k u := by
  rw [twos_identification _ _ _ _ (by decide) (by decide)]
  simp [twosCandidate]

theorem twos_failure (k : Nat) :
    twosRow k (k+1) 5 8≠twosRow k (k+3) 5 8 := by
  rw [twos_front_exact,twos_front_exact]
  unfold twosFront
  by_cases z : k=0
  · subst k; decide
  have pos : 1≤k := by omega
  by_cases even : k%2=0
  · simp [even,show (k+1)%2=1 by omega,show (k+3)%2=1 by omega,show k≠0 by omega]
  simp [even,show (k+1)%2=0 by omega,show (k+3)%2=0 by omega,show k≠0 by omega]

#print axioms twos_candidate_rule
#print axioms twos_identification
#print axioms twos_front_exact
#print axioms twos_failure

end GalesNim.Threshold
