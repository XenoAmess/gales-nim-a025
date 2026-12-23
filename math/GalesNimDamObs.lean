module
public import GalesNimDamMenu

@[expose] public section
namespace GalesNim.Threshold.Dam

/-- All labels denote ordered source/destination heights, never heap indices. -/
def Legal (r : Nat) (X : List Nat) (m u a b : Nat) : Prop :=
  r < X.length+m+u ∧ b < a ∧
  (if a=1 then 0<u else if a=2 then 0<m else a-2 ∈ X)

def nextX (X : List Nat) (i b : Nat) : List Nat :=
  if b ≤ 2 then X.erase i else (b-2)::X.erase i

def playX (X : List Nat) (a b : Nat) : List Nat :=
  if a ≤ 2 then X else nextX X (a-2) b

def playM (m a b : Nat) : Nat :=
  if a=2 then m-1 else if b=2 then m+1 else m

def playU (u a b : Nat) : Nat :=
  if a=1 then u-1 else if b=1 then u+1 else u

/-- Equality of the height-labelled trees truncated at depth d, including
the actual Sprague–Grundy value at every vertex of either tree. -/
def Obs : Nat → Nat → List Nat → Nat → Nat → Nat → List Nat → Nat → Nat → Prop
  | 0, r, X, m, u, s, Y, n, v =>
      grundy r (board X m u) = grundy s (board Y n v)
  | d+1, r, X, m, u, s, Y, n, v =>
      grundy r (board X m u) = grundy s (board Y n v) ∧
      ∀ a b, (Legal r X m u a b ↔ Legal s Y n v a b) ∧
        (Legal r X m u a b →
          Obs d r (playX X a b) (playM m a b) (playU u a b)
                s (playX Y a b) (playM n a b) (playU v a b))

variable {X Y Z : List Nat} {d r m u s n v t k l : Nat}

theorem Obs.root (o : Obs d r X m u s Y n v) :
    grundy r (board X m u) = grundy s (board Y n v) := by
  cases d
  · exact o
  · exact o.1

theorem Obs.refl (d r : Nat) (X : List Nat) (m u : Nat) : Obs d r X m u r X m u := by
  induction d generalizing X m u with
  | zero => rfl
  | succ d ih => exact ⟨rfl, fun a b => ⟨Iff.rfl, fun _ => ih _ _ _⟩⟩

theorem Obs.symm (o : Obs d r X m u s Y n v) : Obs d s Y n v r X m u := by
  induction d generalizing X m u Y n v with
  | zero => exact o.root.symm
  | succ d ih =>
    exact ⟨o.1.symm, fun a b => ⟨(o.2 a b).1.symm, fun leg =>
      ih ((o.2 a b).2 ((o.2 a b).1.mpr leg))⟩⟩

theorem Obs.trans (o : Obs d r X m u s Y n v) (o' : Obs d s Y n v t Z k l) :
    Obs d r X m u t Z k l := by
  induction d generalizing X m u Y n v Z k l with
  | zero => exact o.root.trans o'.root
  | succ d ih =>
    exact ⟨o.1.trans o'.1, fun a b => ⟨(o.2 a b).1.trans (o'.2 a b).1, fun leg =>
      ih ((o.2 a b).2 leg) ((o'.2 a b).2 ((o.2 a b).1.mp leg))⟩⟩

/-- Follow the string of d copies of the height label (2,1). -/
theorem Obs.twos (o : Obs d r X m u s Y n v) (live : r < X.length + m + u)
    (enough : d ≤ m) :
    d ≤ n ∧ grundy r (board X (m-d) (u+d)) = grundy s (board Y (n-d) (v+d)) := by
  induction d generalizing m u n v with
  | zero => exact ⟨Nat.zero_le _,o.root⟩
  | succ d ih =>
    have l : Legal r X m u 2 1 := by simp [Legal,live];omega
    have l' := (o.2 2 1).1.mp l
    have pos : 0 < n := by simp [Legal] at l'; omega
    have sub : Obs d r X (m-1) (u+1) s Y (n-1) (v+1) := (o.2 2 1).2 l
    obtain ⟨count,eq⟩ := ih sub (by omega) (by omega)
    exact ⟨by omega, by
      rw [show m-(d+1)=m-1-d by omega, show u+(d+1)=u+1+d by omega,
          show n-(d+1)=n-1-d by omega, show v+(d+1)=v+1+d by omega]
      exact eq⟩

theorem valid_next {i b : Nat} (ok : Valid X) : Valid (nextX X i b) := by
  intro j hj
  unfold nextX at hj
  split at hj
  · exact ok j (List.mem_of_mem_erase hj)
  · rcases List.mem_cons.mp hj with rfl|h
    · omega
    exact ok j (List.mem_of_mem_erase h)

theorem step_bounds {a b : Nat} (leg : Legal r X m u a b) :
    (playX X a b).length + playM m a b ≤ X.length + m ∧
    X.length + m ≤ (playX X a b).length + playM m a b + 1 ∧
    (playX X a b).length + playM m a b + playU u a b ≤ X.length + m + u := by
  rcases leg with ⟨_,lt,hh⟩
  by_cases one : a=1
  · subst a
    simp [playX,playM,playU,show b ≠ 2 by omega]
  by_cases two : a=2
  · subst a
    simp at hh
    simp only [playX,playM,playU,ite_true,ite_eq_left (Nat.le_refl 2),ite_eq_right one]
    split <;> omega
  have big : 2 < a := by omega
  simp only [ite_eq_right one,ite_eq_right two] at hh
  have len : 0 < X.length := List.length_pos_of_mem hh
  simp only [playX, playM,playU,ite_eq_right one,ite_eq_right two, ite_eq_right big.not_ge,nextX]
  split_ifs <;> simp only [List.length_cons,List.length_erase_of_mem hh] <;> omega

/-- A uniform root bound lifts to a comparison at all nodes, given one
more hard heap per requested move and closure of the set of shapes. -/
theorem depth_aux {P : List Nat → Prop} {K L Q r : Nat}
    (wide : ∀ {Y}, P Y → Y.length ≤ K)
    (closed : ∀ {Y i b}, P Y → i ∈ Y → b < i+2 → P (nextX Y i b))
    (stable : ∀ {Y m u}, P Y → Valid Y → Y.length+m ≤ L → r < Y.length+m+u →
      Y.length+m+u-r ≤ Q → K ≤ min (Y.length+m) r →
      grundy r (board Y m u) = grundy (r+2) (board Y (m+2) u))
    {X : List Nat} {m u d : Nat} (core : P X) (ok : Valid X)
    (high : X.length+m ≤ L) (small : X.length+m+u-r ≤ Q)
    (room : K+d ≤ min (X.length+m) r) :
    Obs d r X m u (r+2) X (m+2) u := by
  induction d generalizing X m u with
  | zero =>
    by_cases live : r < X.length+m+u
    · exact stable core ok high live small room
    · change grundy _ _ = grundy _ _
      rw [grundy_at_terminal,grundy_at_terminal] <;> rw [board_positive] <;> omega
  | succ d ih =>
    refine ⟨?_, fun a b => ⟨?_,?_⟩⟩
    · by_cases live : r < X.length+m+u
      · exact stable core ok high live small (by omega)
      · rw [grundy_at_terminal,grundy_at_terminal] <;> rw [board_positive] <;> omega
    · have len := wide core
      have mp : 0 < m := by omega
      unfold Legal
      simp only [mp,show 0<m+2 by omega,show (r+2 < X.length+(m+2)+u) ↔
          (r < X.length+m+u) by omega]
    · intro leg
      have len := wide core
      have step := step_bounds leg
      have move : P (playX X a b) ∧ Valid (playX X a b) := by
        unfold playX
        split
        · exact ⟨core,ok⟩
        next big =>
          have mem := leg.2.2
          rw [ite_eq_right (show a ≠ 1 by omega),ite_eq_right (show a ≠ 2 by omega)] at mem
          have lt := leg.2.1
          exact ⟨closed core mem (by omega),valid_next ok⟩
      rw [show playM (m+2) a b = playM m a b + 2 by unfold playM; split_ifs <;> omega]
      exact ih move.1 move.2 (by omega) (by omega) (by omega)

section Semantics

variable {a b : Nat}

/-- The domain of the tree consists of exactly the legal height labels
on the original live position. -/
theorem legal_iff (ok : Valid X) :
    Legal r X m u a b ↔
    r < positiveCount (board X m u) ∧ b < a ∧ a ∈ board X m u := by
  rw [board_positive]
  simp only [Legal,board,List.mem_append,List.mem_replicate,List.mem_map]
  constructor
  · rintro ⟨live,lt,h⟩
    refine ⟨by omega, lt, ?_⟩
    split at h
    · exact .inl ⟨by omega,by omega⟩
    split at h
    · exact .inr (.inl ⟨by omega,by omega⟩)
    exact .inr (.inr ⟨a-2,h,by omega⟩)
  · rintro ⟨live,lt,mem⟩
    refine ⟨by omega,lt,?_⟩
    rcases mem with ⟨hu,rfl⟩|⟨hm,rfl⟩|⟨i,mem,rfl⟩
    · simp; omega
    · simp; omega
    · have pos := ok i mem
      simp [Nat.ne_of_gt pos,mem]

/-- Put back an emptied heap to compare the lists without taking a
quotient by the number of zero heaps. -/
def keepZero (b : Nat) (xs : List Nat) : List Nat :=
  if b=0 then 0::xs else xs

private theorem putBack (b m u : Nat) (Z : List Nat) :
    (b::board Z m u).Perm (keepZero b
      (board (if b≤2 then Z else (b-2)::Z) (if b=2 then m+1 else m)
        (if b=1 then u+1 else u))) := by
  rcases b with _ | _ | _ | b
  · exact .rfl
  · simp [keepZero,board,List.replicate_succ]
  · exact (board_two (X:=Z) (m:=m+1) (u:=u) (by omega)).symm
  · simp only [keepZero,Nat.succ_ne_zero,ite_false,show ¬ b+3 ≤ 2 by omega,
      show b+3≠2 by omega,show b+3≠1 by omega,board,List.map_cons]
    rw [←List.append_assoc,←List.append_assoc]
    exact List.Perm.symm List.perm_middle

/-- After moving the selected heap to the head, performing the reduction
and regrouping gives exactly the recursive child used in Obs. -/
theorem Legal.regroup (leg : Legal r X m u a b) {W : List Nat}
    (choose : (board X m u).Perm (a::W)) :
    (b::W).Perm (keepZero b (board (playX X a b) (playM m a b) (playU u a b))) := by
  have lt := leg.2.1
  have mem := leg.2.2
  by_cases one : a = 1
  · subst a
    have hu : 0<u := mem
    have eq := (choose.symm.trans (board_one hu)).cons_inv
    rw [show b=0 by omega]
    exact eq.cons 0
  by_cases two : a = 2
  · subst a
    have hm : 0<m := mem
    have eq := (choose.symm.trans (board_two hm)).cons_inv
    have nxt := (eq.cons b).trans (putBack b (m-1) u X)
    simpa [playX,playM,playU,lt.le,lt.ne] using nxt
  simp only [ite_eq_right one,ite_eq_right two] at mem
  have perm : (board X m u).Perm (a::board (X.erase (a-2)) m u) := by
    have p := board_big (m:=m) (u:=u) mem
    rw [show a-2+2=a by omega] at p
    exact p
  have eq := (choose.symm.trans perm).cons_inv
  simp only [playX,playM,playU,ite_eq_right one,ite_eq_right two,
    ite_eq_right (show ¬a≤2 by omega),nextX]
  exact (eq.cons b).trans (putBack b m u (X.erase (a-2)))

theorem Legal.realize (ok : Valid X) (leg : Legal r X m u a b) :
    ∃ ys ∈ reductions (board X m u),
      ys.Perm (keepZero b (board (playX X a b) (playM m a b) (playU u a b))) := by
  have choose := List.perm_cons_erase ((legal_iff ok).mp leg).2.2
  obtain ⟨ys,edge,perm⟩ := reductions_perm choose.symm (b::(board X m u).erase a)
    (by simp [reductions,leg.2.1])
  exact ⟨ys,edge,perm.symm.trans (leg.regroup choose)⟩

theorem reductions_complete (ok : Valid X) (live : r < positiveCount (board X m u))
    {ys : List Nat} (edge : ys ∈ reductions (board X m u)) :
    ∃ a b, Legal r X m u a b ∧
      ys.Perm (keepZero b (board (playX X a b) (playM m a b) (playU u a b))) := by
  obtain ⟨a,b,W,p,lt,q⟩ := move_heights edge
  have leg := (legal_iff (r:=r) (a:=a) (b:=b) (m:=m) (u:=u) ok).mpr
    ⟨live,lt,p.mem_iff.mpr (by simp)⟩
  exact ⟨a,b,leg,q.trans (leg.regroup p)⟩

theorem regroup_value {ys : List Nat} (r : Nat)
    (p : ys.Perm (keepZero b (board X m u))) :
    grundy r ys = grundy r (board X m u) := by
  rw [grundy_perm r _ _ p,keepZero]
  split
  · exact grundy_zero_cons _ _
  · rfl

end Semantics

#print axioms legal_iff
#print axioms Legal.regroup
#print axioms Legal.realize
#print axioms reductions_complete
#print axioms regroup_value
#print axioms Obs.twos
#print axioms Obs.trans
#print axioms depth_aux

end GalesNim.Threshold.Dam
