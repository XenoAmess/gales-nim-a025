module
public import GalesNimThresholdBoundaryCut
public import GalesNimThresholdExactCut

@[expose] public section
namespace GalesNim.Threshold.Boundary
open Finset

/-- A single definition of the tail events for both conventions. -/
theorem zero_boundary (D B : Nat) :
    (Tail (HighAt (some 0)) D B ↔ sharpCut D ≤ B) ∧
    (Tail (StableAt (some 0)) D B ↔ sharpCut D ≤ B) := by
  constructor
  · rw [←high_cut_iff]
    simp only [Tail,HighAt,UniformHighOn,ExcessTail,value_grundy,Option.some.injEq,
      exists_eq_left',and_imp]
  · rw [←two_cut_iff]
    simp only [Tail,StableAt,UniformTwoOn,ExcessTail,value_grundy,Option.some.injEq,and_imp]
    exact ⟨fun h r xs e le => (h r xs e le).symm,fun h r xs e le => (h r xs e le).symm⟩

private theorem singleton_next {c : Option Nat} (outside : Outside c) :
    value 1 (fun _ => c) [1,1,1] = some 1 := by
  change grid c 1 (1+1) 0 = some 1
  rw [grid_base,grid_base c 1 0,grid_zero c (by decide)]
  have zero : mex ([c].filterMap id).toFinset = 0 := by
    rw [mex_eq_zero_iff]
    simpa [List.mem_filterMap] using Ne.symm outside.1
  rw [zero]
  decide

theorem boundary_all_exact {c : Option Nat} (outside : Outside c) (D B : Nat) :
    (Tail (HighAt c) D B ↔ D+1≤B) ∧ (Tail (StableAt c) D B ↔ D+1≤B) := by
  by_cases pos : 0 < D
  · exact boundary_cut_exact outside pos B
  have e : D=0 := by omega
  subst D
  by_cases le : 0 < B
  · exact ⟨iff_of_true (boundary_upper c 0 B le).1 le,iff_of_true (boundary_upper c 0 B le).2 le⟩
  have small : 1+B ≤ positiveCount [1] := by change 1+B ≤ 1;omega
  have endval := value_stop (r:=1) (xs:=[1]) (fun _ => c) (by decide)
  constructor
  · refine iff_of_false (fun high => ?_) le
    obtain ⟨v,hv,lo⟩ := high 1 [1] (by decide) small
    change v/2=0 at lo
    have same : c = some v := endval.symm.trans hv
    rcases (show v=0 ∨ v=1 by omega) with rfl|rfl
    · exact outside.1 same
    · exact outside.2 same
  · refine iff_of_false (fun stable => ?_) le
    exact outside.2 (endval.symm.trans ((stable 1 [1] (by decide) small).symm.trans
      (singleton_next outside)))

theorem boundary_ten {c : Option Nat} (outside : Outside c) {D : Nat} (large : 14≤D) (B : Nat) :
    (Tail (HighAt c) D (B+10) ↔ Tail (HighAt (some 0)) D B) ∧
    (Tail (StableAt c) D (B+10) ↔ Tail (StableAt (some 0)) D B) := by
  rw [(boundary_all_exact outside D _).1,(boundary_all_exact outside D _).2,
    (zero_boundary D _).1,(zero_boundary D _).2]
  unfold sharpCut
  split <;> omega

theorem boundary_none (D B : Nat) :
    (Tail (HighAt none) D B ↔ D+1≤B) ∧ (Tail (StableAt none) D B ↔ D+1≤B) :=
  boundary_all_exact (by simp [Outside] : Outside none) D B

theorem boundary_large_constant {k : Nat} (large : 2≤k) (D B : Nat) :
    (Tail (HighAt (some k)) D B ↔ D+1≤B) ∧ (Tail (StableAt (some k)) D B ↔ D+1≤B) :=
  boundary_all_exact (show Outside (some k) by simp [Outside]; omega) D B

#print axioms zero_boundary
#print axioms boundary_all_exact
#print axioms boundary_ten
#print axioms boundary_none
#print axioms boundary_large_constant
end GalesNim.Threshold.Boundary
