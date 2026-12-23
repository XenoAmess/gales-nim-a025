module
public import GalesNimDamBase
public import GalesNimDamMenu
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace GalesNim.Threshold.Dam
open Finset

/-- The area budget supports a largest staircase of distinct positive parts. -/
theorem exists_tri (A : Nat) : ∃ D, Tri A D := by
  let P (n : Nat) := n*(n+1) ≤ 2*A
  let : DecidablePred P := fun _ => inferInstanceAs (Decidable (_ ≤ _))
  let D := Nat.findGreatest P (2*A)
  have bd : P D := Nat.findGreatest_spec (Nat.zero_le _) (show P 0 by simp [P])
  refine ⟨D, bd, ?_⟩
  apply lt_of_not_ge
  intro hi
  have one : D+1 ≤ 2*A := by
    have := Nat.mul_le_mul_left (D+1) (show 1 ≤ D+2 by omega)
    rw [Nat.mul_one] at this
    omega
  exact Nat.findGreatest_is_greatest (P := P) (show D < D+1 by omega) one hi

theorem exists_triK (A k : Nat) : ∃ j, TriK A k j := by
  let P (n : Nat) := n*(n-1) ≤ 2*(A-k)
  let : DecidablePred P := fun _ => inferInstanceAs (Decidable (_ ≤ _))
  let j := Nat.findGreatest P k
  have le : j ≤ k := Nat.findGreatest_le _
  have bd : P j := Nat.findGreatest_spec (Nat.zero_le _) (show P 0 by simp [P])
  refine ⟨j, le, bd, ?_⟩
  by_cases eq : j=k
  · exact .inl eq
  right
  have hi : ¬P (j+1) :=
    Nat.findGreatest_is_greatest (P := P) (show j < j+1 by omega) (by omega)
  simpa only [P,Nat.add_sub_cancel,Nat.mul_comm (j+1) j,not_le] using hi

/-- Each extra copy contributes at least one unit to the total area. -/
theorem excess_distinct {X : List Nat} (ok : Valid X) :
    (∑ i ∈ X.toFinset, i) + X.length ≤ X.sum + X.toFinset.card := by
  induction X with
  | nil => simp
  | cons x xs ih =>
    have pos := ok x (by simp)
    have h := ih (fun i hi => ok i (List.mem_cons_of_mem _ hi))
    rw [List.sum_cons, List.length_cons,List.toFinset_cons]
    by_cases mem : x ∈ xs.toFinset
    · rw [insert_eq_of_mem mem]
      omega
    · rw [card_insert_of_notMem mem,sum_insert mem]
      omega

/-- Remove the tallest distinct part. Its height is at least the number of parts. -/
theorem staircase (s : Finset Nat) (pos : ∀ i ∈ s, 0<i) :
    s.card*(s.card+1) ≤ 2 * ∑ i ∈ s, i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · let x := s.max' ne
      have mx : x ∈ s := s.max'_mem ne
      have sub : insert 0 s ⊆ range (x+1) := by
        intro a ha
        rw [mem_range]
        rcases mem_insert.mp ha with rfl | ha
        · omega
        · exact Nat.lt_succ_of_le (s.le_max' a ha)
      have hi := card_le_card sub
      have miss : 0 ∉ s := fun hz => (Nat.lt_irrefl 0) (pos _ hz)
      rw [card_insert_of_notMem miss, card_range] at hi
      have sm := ih (s.erase x) (erase_ssubset mx) (fun i h => pos _ (erase_subset _ _ h))
      have total := sum_erase_add s (fun i => i) mx
      have len := card_erase_add_one mx
      rw [← len, Nat.succ_mul, Nat.mul_succ (s.erase x).card ((s.erase x).card+1)]
      omega
    · simp [not_nonempty_iff_eq_empty.mp ne]

theorem distinct_bound {X : List Nat} {A k D j : Nat}
    (ok : Valid X) (len : X.length ≤ k) (deduct : X.sum - X.length ≤ A-k)
    (budget : k ≤ A) (tri : Tri A D) (trk : TriK A k j) :
    (∑ i ∈ X.toFinset, i) + 2 * X.toFinset.card ≤ min (A+2*D) (A-k+3*j) := by
  let d := X.toFinset.card
  have shape := excess_distinct ok
  have area := staircase X.toFinset (fun i hi => ok i (List.mem_toFinset.mp hi))
  have small : d ≤ X.length := X.toFinset_card_le
  have one : d ≤ D := by
    by_contra! h
    have high := Nat.mul_le_mul (show D+1 ≤ d from h) (show D+2 ≤ d+1 by omega)
    dsimp [d] at high
    have := tri.2
    omega
  have two : d ≤ j := by
    by_contra! h
    have high := Nat.mul_le_mul (show j+1 ≤ d from h) (show j ≤ d-1 by omega)
    rw [Nat.mul_comm (j+1) j,Nat.mul_sub d d 1,Nat.mul_one] at high
    dsimp [d] at high
    rw [Nat.mul_succ] at area
    rcases trk.2.2 with eq | limit <;> omega
  omega

/-- A source height is counted once, even if it occurs repeatedly. The
three extra slots cover all moves from heights one and two. -/
theorem menu_card {X : List Nat} (r m u : Nat) (ok : Valid X) :
    (optionValues r (board X m u)).card ≤
    (∑ i ∈ X.toFinset, i) + 2*X.toFinset.card + 3 := by
  let pick (i b : Nat) := grundy r (b :: board (X.erase i) m u)
  let raw (i : Nat) := (range (i+2)).image (pick i)
  let big := X.toFinset.biUnion raw
  let p := grundy r (board X m (u-1))
  let q := grundy r (board X (m-1) u)
  let w := grundy r (board X (m-1) (u+1))
  have sub : optionValues r (board X m u) ⊆ insert p (insert q (insert w big)) := by
    intro v hv
    simp only [mem_insert]
    rcases (board_menu X m u r v ok).mp hv with ⟨_,h⟩ | ⟨_,h|h⟩ | ⟨i,hi,b,hb,ev⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · rw [←insert_value] at ev
      exact .inr (.inr (.inr (mem_biUnion.mpr
        ⟨i,List.mem_toFinset.mpr hi,mem_image.mpr ⟨b,mem_range.mpr hb,ev.symm⟩⟩)))
  have bd : big.card ≤ (∑ i ∈ X.toFinset, i) + 2 * X.toFinset.card := by
    calc
      _ ≤ ∑ i ∈ X.toFinset, (raw i).card := card_biUnion_le
      _ ≤ ∑ i ∈ X.toFinset, (i+2) := sum_le_sum fun i _ =>
        card_image_le.trans (card_range (i+2)).le
      _ = _ := by
        rw [sum_add_distrib,sum_const_nat (m:=2) (fun _ _ => rfl),Nat.mul_comm 2]
  have a := card_insert_le w big
  have b := card_insert_le q (insert w big)
  have c := card_insert_le p (insert q (insert w big))
  have d := card_le_card sub
  omega

/-- Joint height bound for arbitrary surplus, including the fringe of
the table. Only a length bound and an area-minus-length bound are needed. -/
theorem cap {X : List Nat} {A k D j r m u : Nat}
    (ok : Valid X) (len : X.length ≤ k) (deduct : X.sum - X.length ≤ A-k)
    (budget : k ≤ A) (tri : Tri A D) (trk : TriK A k j) :
    grundy r (board X m u) ≤ min (A+2*D+3) (A-k+3*j+3) := by
  by_cases live : r < positiveCount (board X m u)
  · rw [grundy_at_live live]
    have high := (mex_le_card _).trans (menu_card r m u ok)
    have charge := distinct_bound ok len deduct budget tri trk
    omega
  · rw [grundy_at_terminal (Nat.le_of_not_gt live)]
    exact Nat.zero_le _

#print axioms exists_tri
#print axioms exists_triK
#print axioms excess_distinct
#print axioms staircase
#print axioms distinct_bound
#print axioms menu_card
#print axioms cap
end GalesNim.Threshold.Dam
