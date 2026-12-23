module
public import GalesNimDamBase

@[expose] public section
namespace GalesNim.Threshold.Dam

private theorem pos_repeat (n h : Nat) (pos : h ≠ 0) (tail : List Nat) :
    positiveCount (List.replicate n h ++ tail) = n + positiveCount tail := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,positiveCount,pos,ih,Nat.add_right_comm]

theorem board_positive (X : List Nat) (m u : Nat) :
    positiveCount (board X m u) = u+m+X.length := by
  have large : positiveCount (X.map (·+2)) = X.length := by
    induction X with
    | nil => rfl
    | cons x xs ih => simp [positiveCount, ih]
  rw [board, pos_repeat u 1 (by decide), pos_repeat m 2 (by decide), large, Nat.add_assoc]

theorem board_hard (X : List Nat) (m u : Nat) :
    hardCount (board X m u) = m+X.length := by
  rw [board,hardCount_unit_prefix]
  induction m with
  | zero =>
    simp only [List.replicate_zero,List.nil_append,Nat.zero_add]
    induction X with
    | nil => rfl
    | cons x xs ih => simp [hardCount, ih]
  | succ m ih => simp [List.replicate_succ, hardCount, ih, Nat.succ_add]

/-- Description of an elementary reduction that forgets the chosen
occurrence of its source height but keeps every other heap intact. -/
theorem move_heights {xs ys : List Nat} (step : ys ∈ reductions xs) :
    ∃ a b W, xs.Perm (a::W) ∧ b < a ∧ ys.Perm (b::W) := by
  induction xs generalizing ys with
  | nil => simp [reductions] at step
  | cons x xs ih =>
    simp only [reductions,List.mem_append,List.mem_map,List.mem_range] at step
    rcases step with ⟨b,lt,rfl⟩ | ⟨zs,move,rfl⟩
    · exact ⟨x,b,xs,.rfl,lt,.rfl⟩
    · obtain ⟨a,b,W,p,lt,q⟩ := ih move
      exact ⟨a,b,x::W,(p.cons x).trans (.swap _ _ _),lt,
        (q.cons x).trans (.swap _ _ _)⟩

theorem option_of_head {r a b : Nat} {xs W : List Nat} (p : xs.Perm (a::W)) (lt : b<a) :
    grundy r (b::W) ∈ optionValues r xs := by
  obtain ⟨ys,step,q⟩ := reductions_perm p.symm (b::W) (by simp [reductions,lt])
  exact mem_optionValues.mpr ⟨ys,step,grundy_perm _ _ _ q.symm⟩

theorem board_one {X : List Nat} {m u : Nat} (hu : 0 < u) :
    (board X m u).Perm (1 :: board X m (u-1)) := by
  cases u with
  | zero => omega
  | succ u => simp [board,List.replicate_succ]

theorem board_two {X : List Nat} {m u : Nat} (hm : 0 < m) :
    (board X m u).Perm (2 :: board X (m-1) u) := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [board,List.replicate_succ,List.cons_append,Nat.succ_sub_one]
    exact List.perm_middle

theorem board_big {X : List Nat} {m u i : Nat} (mem : i ∈ X) :
    (board X m u).Perm ((i+2) :: board (X.erase i) m u) := by
  have p := (List.perm_cons_erase mem).map (·+2)
  rw [List.map_cons] at p
  unfold board
  exact (((p.append_left _).trans List.perm_middle).append_left _).trans List.perm_middle

/-- After lowering a large heap to b there are four possible kinds of
target. The empty heap may be dropped without changing the value. -/
theorem insert_value (X : List Nat) (m u r b : Nat) :
    grundy r (b :: board X m u) =
      grundy r (board (if b≤2 then X else (b-2)::X)
        (if b=2 then m+1 else m) (if b=1 then u+1 else u)) := by
  rcases b with _ | _ | _ | b
  · simpa using grundy_zero_cons r (board X m u)
  · simp [board,List.replicate_succ]
  · simp [board,List.replicate_succ,grundy_at_heap]
  · simp [board]
    rw [←List.append_assoc, ←List.append_assoc, grundy_at_heap]

/-- Every numerical successor is obtained by changing the count of ones,
changing the count of twos, or replacing one positive excess. No sorting,
uniqueness of heights, or restriction to a full rectangle is required. -/
theorem board_menu (X : List Nat) (m u r v : Nat) (_ok : Valid X) :
    v ∈ optionValues r (board X m u) ↔
      (0<u ∧ v=grundy r (board X m (u-1))) ∨
      (0<m ∧ (v=grundy r (board X (m-1) u) ∨ v=grundy r (board X (m-1) (u+1)))) ∨
      (∃ i ∈ X, ∃ b < i+2, v = grundy r (board (if b≤2 then X.erase i else (b-2)::X.erase i)
        (if b=2 then m+1 else m) (if b=1 then u+1 else u))) := by
  constructor
  · intro hv
    obtain ⟨ys,step,ev⟩ := mem_optionValues.mp hv
    obtain ⟨a,b,W,p,lt,q⟩ := move_heights step
    have read {Y : List Nat} {c d : Nat} (py : (board X m u).Perm (a::board Y c d)) :
        v = grundy r (b::board Y c d) :=
      ev.symm.trans (grundy_perm _ _ _ (q.trans ((p.symm.trans py).cons_inv.cons b)))
    have mem : a ∈ board X m u := p.mem_iff.mpr (by simp)
    simp only [board,List.mem_append,List.mem_replicate,List.mem_map] at mem
    rcases mem with ⟨hu,rfl⟩ | ⟨hm,rfl⟩ | ⟨i,hi,rfl⟩
    ·
      have eq := read (board_one (by omega))
      rw [show b=0 by omega,grundy_zero_cons] at eq
      exact Or.inl ⟨by omega,eq⟩
    · have eq := read (board_two (by omega))
      rw [insert_value] at eq
      refine Or.inr (Or.inl ⟨by omega,?_⟩)
      rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
      · exact Or.inl (by simpa using eq)
      · exact Or.inr (by simpa using eq)
    · exact Or.inr (Or.inr ⟨i,hi,b,lt,(read (board_big hi)).trans (insert_value _ _ _ _ _)⟩)
  · rintro (⟨hu,rfl⟩ | ⟨hm,rfl | rfl⟩ | ⟨i,hi,b,lt,rfl⟩)
    · rw [←grundy_zero_cons]
      exact option_of_head (board_one hu) (by decide)
    · rw [←grundy_zero_cons]
      exact option_of_head (board_two hm) (by decide)
    · have hv := option_of_head (r:=r) (board_two (X:=X) (u:=u) hm) (show 1<2 by decide)
      rw [insert_value] at hv
      simpa using hv
    · rw [←insert_value]
      exact option_of_head (board_big hi) lt

#print axioms board_positive
#print axioms board_hard
#print axioms board_menu

end GalesNim.Threshold.Dam
