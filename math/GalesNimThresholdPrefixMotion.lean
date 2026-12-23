module

public import GalesNimThresholdMexParity

@[expose] public section
namespace GalesNim.Threshold

open Finset

private theorem mex_skip {A : Finset Nat} {v : Nat} (ne : v ≠ mex A) :
    mexWith A v = mex A :=
  mex_eq_iff.mpr ⟨by simpa [ne.symm] using mex_not_mem A,
    fun _ hz=>mem_insert_of_mem (mem_of_lt_mex hz)⟩

private theorem mex_self_gt (A : Finset Nat) : mex A < mexWith A (mex A) := by
  by_contra! h
  apply mex_not_mem (insert (mex A) A)
  rcases h.eq_or_lt with eq|lt
  · exact mem_insert.mpr (Or.inl eq)
  · exact mem_insert_of_mem (mem_of_lt_mex lt)

private theorem mex_lower (A : Finset Nat) (x : Nat) : mex A ≤ mexWith A x := by
  by_contra! h
  exact mexWith_not_mem A x (mem_of_lt_mex h)

/-- The next column value can keep a discrepancy precisely if the new
first missing number is larger and was the previous output. -/
theorem mex_alternation_stall (A B : Finset Nat) (v : Nat) :
    let a := mexWith A v
    let b := mexWith B a
    let c := mexWith A b
    b ≠ mexWith B c ↔ mex A < mex B ∧ a=mex B := by
  dsimp only
  rcases lt_trichotomy (mex A) (mex B) with lt|eq|gt
  · have c : mexWith A (mexWith B (mexWith A v))=mex A :=
      mex_skip (ne_of_gt (lt.trans_le (mex_lower B _)))
    rw [c,mex_skip lt.ne]
    by_cases hit : mexWith A v=mex B
    · rw [hit]
      exact iff_of_true (mex_self_gt B).ne' ⟨lt,rfl⟩
    · rw [mex_skip hit]
      simp [hit]
  · by_cases hit : mexWith A v=mex B
    · rw [hit,mex_skip (A:=A) (v:=mexWith B (mex B)) (by rw [eq]; exact (mex_self_gt B).ne'),eq]
      simp
    · rw [mex_skip hit,←eq]
      have skip : mexWith B (mexWith A (mex A))=mex B :=
        mex_skip (by rw [←eq]; exact (mex_self_gt A).ne')
      rw [skip,eq]
      simp
  · have b := mex_skip (A:=B) (v:=mexWith A v) (ne_of_gt (gt.trans_le (mex_lower A _)))
    rw [b,mex_skip gt.ne,mex_skip gt.ne']
    simp [gt.not_gt]

/-- Any alternating pair of finite menus loses the two-step discrepancy
by the third output, without an xor or parity relation on the menus. -/
theorem mex_alternation_stable (A B : Finset Nat) (v : Nat) :
    let a := mexWith A v
    let b := mexWith B a
    let c := mexWith A b
    c = mexWith A (mexWith B c) := by
  dsimp only
  by_contra h
  have bad := (mex_alternation_stall B A (mexWith A v)).mp h
  have lower := mex_lower A v
  have b := mex_skip (A:=B) (v:=mexWith A v) (ne_of_gt (bad.1.trans_le lower))
  exact bad.1.ne (b.symm.trans bad.2)

/-- A row is built left to right. One previous-row value is forbidden
in addition to the external options and the earlier outputs. -/
def rowMenu (F : Nat → Nat → Nat) (B : Nat → Nat → Finset Nat) (u x : Nat) :=
  B u x ∪ (range x).image (F u)

structure AlternatingRows (F : Nat → Nat → Nat) (B : Nat → Nat → Finset Nat)
    (start : Nat) : Prop where
  rule : ∀ u≥start, ∀ x, F u x=mexWith (rowMenu F B u x) (F (u-1) x)
  period : ∀ u≥start, ∀ x, B u x=B (u+2) x

def AgreesBelow (F : Nat → Nat → Nat) (u x : Nat) : Prop :=
  ∀ z<x, F u z=F (u+2) z

variable {F : Nat → Nat → Nat} {B : Nat → Nat → Finset Nat} {start u x : Nat}

theorem AlternatingRows.menu (h : AlternatingRows F B start) (ready : start≤u)
    (agree : AgreesBelow F u x) : rowMenu F B u x=rowMenu F B (u+2) x := by
  unfold rowMenu
  rw [h.period u ready]
  exact congrArg _ (Finset.image_congr (fun i hi=>agree i (mem_range.mp hi)))

theorem AlternatingRows.next (h : AlternatingRows F B start) (ready : start≤u)
    (agree : AgreesBelow F u x) : AgreesBelow F (u+1) x := by
  intro z
  induction z using Nat.strong_induction_on with
  | ind z ih =>
    intro small
    have below : AgreesBelow F (u+1) z := fun w hw=>ih w hw (hw.trans small)
    rw [h.rule (u+1) (by omega),h.rule (u+1+2) (by omega),h.menu (by omega) below,
      Nat.add_sub_cancel,show u+1+2-1=u+2 by omega,agree z small]

/-- No address can remain the first discrepancy for three consecutive
rows. In two steps the entire agreed prefix grows by at least one. -/
theorem AlternatingRows.grow (h : AlternatingRows F B start) (ready : start≤u)
    (agree : AgreesBelow F u x) : AgreesBelow F (u+2) (x+1) := by
  have next := h.next ready agree
  have two := h.next (by omega) next
  intro z hz
  by_cases small : z<x
  · exact two z small
  rw [show z=x by omega]
  have a := h.rule u ready x
  have b := h.rule (u+1) (by omega) x
  have c := h.rule (u+2) (by omega) x
  have d := h.rule (u+3) (by omega) x
  have e := h.rule (u+4) (by omega) x
  rw [Nat.add_sub_cancel,a] at b
  rw [←h.menu ready agree,show u+2-1=u+1 by omega,b] at c
  rw [←h.menu (by omega) next,show u+3-1=u+2 by omega,c] at d
  rw [←h.menu (by omega) two,←h.menu ready agree,show u+4-1=u+3 by omega,d] at e
  rw [c,e]
  exact mex_alternation_stable _ _ _

theorem AlternatingRows.stall_iff (h : AlternatingRows F B start) (ready : start≤u)
    (agree : AgreesBelow F u x) :
    F (u+1) x ≠ F (u+3) x ↔
      mex (rowMenu F B u x)<mex (rowMenu F B (u+1) x) ∧ F u x=mex (rowMenu F B (u+1) x) := by
  have next := h.next ready agree
  have a := h.rule u ready x
  have b := h.rule (u+1) (by omega) x
  have c := h.rule (u+2) (by omega) x
  have d := h.rule (u+3) (by omega) x
  rw [Nat.add_sub_cancel,a] at b
  rw [←h.menu ready agree,show u+2-1=u+1 by omega,b] at c
  rw [←h.menu (by omega) next,show u+3-1=u+2 by omega,c] at d
  rw [b,d,a]
  exact mex_alternation_stall _ _ _

theorem AlternatingRows.progress (h : AlternatingRows F B start) (ready : start≤u)
    (agree : AgreesBelow F u x) (n : Nat) : AgreesBelow F (u+n) (x+n/2) := by
  have even (k : Nat) : AgreesBelow F (u+2*k) (x+k) := by
    induction k with
    | zero => simpa using agree
    | succ k ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc]
      exact h.grow (by omega) ih
  by_cases parity : n%2=0
  · simpa only [show u+2*(n/2)=u+n by omega] using even (n/2)
  · simpa only [show u+2*(n/2)+1=u+n by omega] using
      h.next (by omega) (even (n/2))

#print axioms mex_alternation_stall
#print axioms mex_alternation_stable
#print axioms AlternatingRows.stall_iff
#print axioms AlternatingRows.progress

end GalesNim.Threshold
