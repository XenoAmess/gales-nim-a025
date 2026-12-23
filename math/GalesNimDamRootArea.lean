module
public import GalesNimDamArea

@[expose] public section
namespace GalesNim.Threshold.Dam
namespace RootArea

variable {m n c q : Nat}

/-- m twos, n threes, c fours. In this section r equals the hard count.
The padding lemma allows us to reset the threshold after every move. -/
def shape (n c : Nat) := List.replicate n 1 ++ List.replicate c 2

theorem valid (n c : Nat) : Valid (shape n c) := by
  simp [Valid,shape,List.mem_replicate]
  intros
  omega

@[simp] theorem size (n c : Nat) : (shape n c).length = n+c := by
  simp [shape]

@[simp] theorem area (n c : Nat) : (shape n c).sum = n+2*c := by
  simp [shape,List.sum_replicate,Nat.mul_comm]

def actual (q m n c : Nat) := grundy (m+n+c) (board (shape n c) m q)

def moves (f : Nat → Nat → Nat → Nat → Nat) (q m n c : Nat) :=
  [f (q-1) m n c] ++
  (if 0<m then [f (q-1) (m-1) n c, f q (m-1) n c] else []) ++
  (if 0<n then [f (q-1) m (n-1) c, f q m (n-1) c, f q (m+1) (n-1) c] else []) ++
  (if 0<c then [f (q-1) m n (c-1), f q m n (c-1), f q (m+1) n (c-1),
                 f q m (n+1) (c-1)] else [])

def fold (t x : Nat) := if x<t then x else t+(x-t)%2

/-- The three columns in each row correspond to m=0, m odd and m positive even.
The four rows correspond to n=0, n=1, n positive even and n odd at least three. -/
def table (q c : Nat) : List (List Nat) :=
  if q=1 then
    if c%2=0 then [[1,2,1],[3,4,3],[1,2,1],[3,4,3]]
    else [[4,3,4],[2,1,2],[4,3,4],[2,1,2]]
  else match c with
    | 0 => [[0,3,0],[2,1,2],[0,3,0],[2,1,2]]
    | 1 => [[5,6,5],[7,0,7],[5,6,5],[7,0,7]]
    | 2 => [[0,4,0],[6,5,6],[0,7,0],[4,5,6]]
    | _ => [[2,1,2],[7,0,7],[3,6,5],[1,0,7]]

def value (q m n c : Nat) :=
  if q=0 then 0 else (((table q c)[fold 2 n]?.getD [])[fold 1 m]?).getD 0

def check (q m n c : Nat) :=
  let z := value q m n c
  let l := moves value q m n c
  !l.contains z && (List.range z).all l.contains

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem box : ∀ (q : Fin 2) (m : Fin 4) (n : Fin 5) (c : Fin 4),
    check (q.val+1) m.val n.val c.val = true := by decide +kernel

theorem verify (hq : 0<q) (h : q≤2) (hc : c≤3) (m n : Nat) :
    check q m n c = true := by
  let M := fold 2 m
  let N := fold 3 n
  have t := box ⟨q-1,by omega⟩ ⟨M,by unfold M fold; split <;> omega⟩
    ⟨N,by unfold N fold; split <;> omega⟩ ⟨c,by omega⟩
  have fm : (0<m ↔ 0<M) ∧ fold 1 m=fold 1 M ∧
      fold 1 (m-1)=fold 1 (M-1) ∧ fold 1 (m+1)=fold 1 (M+1) := by
    unfold M fold
    split_ifs <;> omega
  have fn : (0<n ↔ 0<N) ∧ fold 2 n=fold 2 N ∧
      fold 2 (n-1)=fold 2 (N-1) ∧ fold 2 (n+1)=fold 2 (N+1) := by
    unfold N fold
    split_ifs <;> omega
  change check (q-1+1) M N c = true at t
  rw [Nat.sub_add_cancel hq] at t
  unfold check moves value
  simp only [fm.1,fm.2.1,fm.2.2.1,fm.2.2.2,fn.1,fn.2.1,fn.2.2.1,fn.2.2.2]
  exact t


private theorem pad (q m n c r : Nat) (hr : r=m+n+c+1) :
    grundy r (board (shape n c) m (q+1)) = actual q m n c := by
  subst r
  have e : board (shape n c) m (q+1) = 1 :: board (shape n c) m q := by
    simp [board,List.replicate_succ]
  rw [e,grundy_pad_unit _ _ (by rw [board_hard,size];omega)]
  rfl

private theorem options {q : Nat} (hq : 0<q) (m n c v : Nat) :
    v ∈ optionValues (m+n+c) (board (shape n c) m q) ↔ v ∈ moves actual q m n c := by
  let r := m+n+c
  let big (i b : Nat) :=
    grundy r (board (if b≤2 then (shape n c).erase i else (b-2)::(shape n c).erase i)
        (if b=2 then m+1 else m) (if b=1 then q+1 else q))
  have drop (a b d : Nat) (hr : r=a+b+d+1) :
      grundy r (board (shape b d) a q) = actual (q-1) a b d := by
    have z := pad (q-1) a b d r hr
    rw [Nat.sub_add_cancel hq] at z
    exact z
  have two : (0<m ∧ (v=grundy r (board (shape n c) (m-1) q) ∨
      v=grundy r (board (shape n c) (m-1) (q+1)))) ↔
      v∈(if 0<m then [actual (q-1) (m-1) n c, actual q (m-1) n c] else []) := by
    by_cases hm : 0<m
    · have lt : r=m-1+n+c+1 := by unfold r;omega
      simp [hm,drop _ _ _ lt,pad _ _ _ _ _ lt]
    simp [hm]
  have three : (0<n ∧ ∃ b<3, v=big 1 b) ↔ v∈(if 0<n then
      [actual (q-1) m (n-1) c, actual q m (n-1) c, actual q (m+1) (n-1) c] else []) := by
    by_cases hn : 0<n
    · have lt : r=m+(n-1)+c+1 := by unfold r;omega
      have cut : (shape n c).erase 1 = shape (n-1) c := by
        cases n with
        | zero => omega
        | succ n => simp [shape,List.replicate_succ]
      have up : grundy r (board (shape (n-1) c) (m+1) q) = actual q (m+1) (n-1) c := by
        rw [actual,show m+1+(n-1)+c=r by omega]
      have cases3 (P : Nat → Prop) : (∃ b<3, P b) ↔ P 0 ∨ P 1 ∨ P 2 := by
        constructor
        · rintro ⟨b,h,e⟩
          rcases (show b=0 ∨ b=1 ∨ b=2 by omega) with rfl|rfl|rfl <;> simp [e]
        rintro (a|a|a)
        · exact ⟨0,by decide,a⟩
        · exact ⟨1,by decide,a⟩
        · exact ⟨2,by decide,a⟩
      simp [hn,cases3,big,cut,drop _ _ _ lt,pad _ _ _ _ _ lt,up]
    simp [hn]
  have four : (0<c ∧ ∃ b<4, v=big 2 b) ↔ v∈(if 0<c then
      [actual (q-1) m n (c-1), actual q m n (c-1), actual q (m+1) n (c-1),
       actual q m (n+1) (c-1)] else []) := by
    by_cases hc : 0<c
    · have lt : r=m+n+(c-1)+1 := by unfold r;omega
      have cut : (shape n c).erase 2 = shape n (c-1) := by
        cases c with
        | zero => omega
        | succ c =>
          unfold shape
          rw [List.erase_append_right _ (by simp [List.mem_replicate])]
          simp [List.replicate_succ]
      have up : grundy r (board (shape n (c-1)) (m+1) q) = actual q (m+1) n (c-1) := by
        rw [actual,show m+1+n+(c-1)=r by omega]
      have up' : grundy r (board (1::shape n (c-1)) m q) = actual q m (n+1) (c-1) := by
        rw [actual,show m+(n+1)+(c-1)=r by omega]
        simp [shape,List.replicate_succ]
      have cases4 (P : Nat → Prop) : (∃ b<4, P b) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 := by
        constructor
        · rintro ⟨b,h,e⟩
          rcases (show b=0 ∨ b=1 ∨ b=2 ∨ b=3 by omega) with rfl|rfl|rfl|rfl <;> simp [e]
        rintro (a|a|a|a)
        · exact ⟨0,by decide,a⟩
        · exact ⟨1,by decide,a⟩
        · exact ⟨2,by decide,a⟩
        · exact ⟨3,by decide,a⟩
      simp [hc,cases4,big,cut,drop _ _ _ lt,pad _ _ _ _ _ lt,up,up']
    simp [hc]
  have split : (∃ i ∈ shape n c, ∃ b<i+2, v = big i b) ↔
      (0<n ∧ ∃ b<3, v=big 1 b) ∨ (0<c ∧ ∃ b<4, v=big 2 b) := by
    simp only [shape,List.mem_append,List.mem_replicate]
    constructor
    · rintro ⟨i,(⟨h,rfl⟩|⟨h,rfl⟩),a⟩
      · exact .inl ⟨by omega,a⟩
      · exact .inr ⟨by omega,a⟩
    rintro (⟨h,a⟩|⟨h,a⟩)
    · exact ⟨1,.inl ⟨by omega,rfl⟩,a⟩
    · exact ⟨2,.inr ⟨by omega,rfl⟩,a⟩
  rw [board_menu _ _ _ _ _ (valid n c),two,split,three,four]
  simp only [moves,List.mem_append,List.mem_singleton,or_assoc,hq,true_and]
  rfl


/-- The two-surplus table certifies the Grundy values for unbounded m and n. -/
theorem solve (q m n c : Nat) (h : q≤2) (hc : c≤3) :
    actual q m n c = value q m n c := by
  by_cases live : 0<q
  · have t := verify live h hc m n
    simp only [check,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
      List.all_eq_true,List.mem_range,List.contains_iff_mem] at t
    have same : moves actual q m n c = moves value q m n c := by
      unfold moves
      rw [solve (q-1) m n c (by omega) hc]
      have e2 : (if 0<m then [actual (q-1) (m-1) n c, actual q (m-1) n c] else []) =
          (if 0<m then [value (q-1) (m-1) n c, value q (m-1) n c] else []) := by
        split
        · rw [solve (q-1) (m-1) n c (by omega) hc,solve q (m-1) n c h hc]
        rfl
      have e3 : (if 0<n then [actual (q-1) m (n-1) c, actual q m (n-1) c,
          actual q (m+1) (n-1) c] else []) =
          (if 0<n then [value (q-1) m (n-1) c, value q m (n-1) c,
          value q (m+1) (n-1) c] else []) := by
        split
        · rw [solve (q-1) m (n-1) c (by omega) hc,solve q m (n-1) c h hc,
              solve q (m+1) (n-1) c h hc]
        rfl
      rw [e2,e3]
      by_cases has : 0<c
      · rw [solve (q-1) m n (c-1) (by omega) (by omega),solve q m n (c-1) h (by omega),
            solve q (m+1) n (c-1) h (by omega),solve q m (n+1) (c-1) h (by omega)]
      simp only [has, ite_false]
    rw [actual,grundy_at_live (by rw [board_positive,size];omega),mex_eq_iff]
    simp only [options live,same]
    exact ⟨fun h => t.1 (List.contains_iff_mem.mpr h),t.2⟩
  have zero : q=0 := by omega
  subst q
  exact grundy_at_terminal (by rw [board_positive,size];omega)
termination_by q+m+2*n+3*c
decreasing_by all_goals omega

theorem discrepancy (n : Nat) (hn : 2≤n) :
    grundy (n+3) (board (shape n 3) 0 2) ≠
      grundy (n+3+2) (board (shape n 3) 2 2) := by
  have a := solve 2 0 n 3 (by decide) (by decide)
  have b := solve 2 2 n 3 (by decide) (by decide)
  rw [actual,Nat.zero_add] at a
  rw [actual,show 2+n+3=n+3+2 by omega] at b
  rw [a,b]
  unfold value
  rcases (show fold 2 n = 2 ∨ fold 2 n = 3 by unfold fold;split <;> omega) with e | e <;>
    rw [e] <;> decide

theorem odd_discrepancy (n : Nat) (hn : 3≤n) (odd : n%2=1) :
    grundy (n+2) (board (shape n 2) 0 2) ≠
      grundy (n+2+2) (board (shape n 2) 2 2) := by
  have a := solve 2 0 n 2 (by decide) (by decide)
  have b := solve 2 2 n 2 (by decide) (by decide)
  rw [actual,Nat.zero_add] at a
  rw [actual,show 2+n+2=n+2+2 by omega] at b
  rw [a,b]
  unfold value
  rw [show fold 2 n = 3 by unfold fold;split <;> omega]
  decide

#print axioms solve
#print axioms discrepancy
#print axioms odd_discrepancy

end RootArea

/-- A nonnegative allowance works at exact area A, at the root alone. -/
def RootAreaLaw (A C : Nat) : Prop :=
  ∀ {X : List Nat} {m u r : Nat}, Valid X → X.sum = A → r < X.length+m+u →
    (X.length+m+u-r)+C ≤ min (X.length+m) r →
    grundy r (board X m u) = grundy (r+2) (board X (m+2) u)

variable {A C D : Nat}

theorem root_area_upper (td : Tri A D) : RootAreaLaw A (2*A+3*D+3) := by
  intro X m u r ok mass live room
  have ka : X.length ≤ A := (List.length_le_sum_of_one_le X ok).trans mass.le
  obtain ⟨j,tj⟩ := exists_triK A X.length
  have bound := dk_le td tj ka
  exact root_period (Q:=X.length+m+u-r) ok le_rfl (by omega) ka td tj live le_rfl
    (by unfold Star;omega)

theorem root_area_lower (law : RootAreaLaw A C) (large : 8≤A) : A≤C+4 := by
  by_contra fail
  exact RootArea.discrepancy (A-6) (by omega) (law (m:=0) (u:=2) (r:=A-6+3)
    (RootArea.valid (A-6) 3) (by rw [RootArea.area];omega)
    (by rw [RootArea.size];omega) (by rw [RootArea.size];omega))

theorem odd_root_area_lower (law : RootAreaLaw A C) (large : 7≤A) (odd : A%2=1) : A≤C+3 := by
  by_contra fail
  exact RootArea.odd_discrepancy (A-4) (by omega) (by omega) (law (m:=0) (u:=2) (r:=A-4+2)
    (RootArea.valid (A-4) 2) (by rw [RootArea.area];omega)
    (by rw [RootArea.size];omega) (by rw [RootArea.size];omega))

/-- The least nonnegative root allowance has linear order in the area.
The inequalities apply to the whole game, with arbitrary threshold and surplus. -/
theorem root_area_cost (td : Tri A D) :
    ∃ C : Nat, IsLeast {z | RootAreaLaw A z} C ∧ C ≤ 2*A+3*D+3 ∧
      (8≤A → A≤C+4) ∧ (7≤A → A%2=1 → A≤C+3) := by
  classical
  have ex : ∃ C : Nat, RootAreaLaw A C := ⟨_,root_area_upper td⟩
  have law : RootAreaLaw A (Nat.find ex) := Nat.find_spec ex
  exact ⟨_,⟨law,fun _ l => Nat.find_min' ex l⟩,Nat.find_min' ex (root_area_upper td),
    root_area_lower law,odd_root_area_lower law⟩

#print axioms root_area_upper
#print axioms root_area_lower
#print axioms odd_root_area_lower
#print axioms root_area_cost
end GalesNim.Threshold.Dam
