module
public import GalesNimThresholdBoundarySlack
import all GalesNimThresholdTwosMenu

@[expose] public section
namespace GalesNim.Threshold.Boundary
open Finset

def lowTwo (k u : Nat) (xs : List Nat) : Nat :=
  min 2 (g 1 (k+u+xs.length-2) (List.replicate k 2 ++ (List.replicate u 1 ++ xs)))

def lowMex (vs : List Nat) : Nat :=
  if vs.contains 0 then (if vs.contains 1 then 2 else 1) else 0

def dropLow (k : Nat) (ys : List Nat) : Nat :=
  if ((k%2) ^^^ residual ys) == 0 then 0 else 2

def lowMenu (F : Nat → Nat → List Nat → Nat) (k u : Nat) (xs : List Nat) : List Nat :=
  (if 0 < k then [dropLow (k-1) xs, F (k-1) (u+1) xs] else []) ++
    (if 0 < u then [dropLow k xs] else []) ++
    (reductions xs).map (fun ys => if ys.contains 0 then dropLow k ys else F k u ys)

theorem lowTwo_perm (k u : Nat) {xs ys : List Nat} (perm : xs.Perm ys) :
    lowTwo k u xs = lowTwo k u ys := by
  unfold lowTwo
  rw [perm.length_eq, g_perm 1 _ _ _ ((perm.append_left _).append_left _)]

private def board (k u : Nat) (xs : List Nat) := List.replicate k 2 ++ (List.replicate u 1 ++ xs)

private theorem count_board (k u : Nat) (xs : List Nat) :
    positiveCount (board k u xs) = k+u+positiveCount xs := by
  rw [board, positiveCount_repeat _ _ (by decide), positiveCount_repeat _ _ (by decide)]
  omega

private theorem positive_length {xs : List Nat} (pos : ∀ x ∈ xs, 0 < x) :
    positiveCount xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have nonzero := Nat.ne_of_gt (pos x (by simp))
    rw [positiveCount, ite_eq_right nonzero, ih (fun z hz => pos z (List.mem_cons_of_mem _ hz))]
    rfl

private theorem count_le_length (xs : List Nat) : positiveCount xs ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [positiveCount, List.length_cons]
    split <;> omega

private theorem count_lt_length {xs : List Nat} (zero : 0 ∈ xs) :
    positiveCount xs < xs.length := by
  induction xs with
  | nil => simp at zero
  | cons x xs ih =>
    by_cases head : x = 0
    · subst x
      simpa [positiveCount] using Nat.lt_succ_of_le (count_le_length xs)
    · have tail : 0 ∈ xs := (List.mem_cons.mp zero).resolve_left (Ne.symm head)
      simpa [positiveCount, head] using Nat.add_lt_add_right (ih tail) 1

private theorem reduction_length {xs ys : List Nat} (move : ys ∈ reductions xs) :
    ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp [reductions] at move
  | cons x xs ih =>
    simp only [reductions, List.mem_append, List.mem_map, List.mem_range] at move
    rcases move with ⟨_, _, rfl⟩ | ⟨zs, next, rfl⟩
    · rfl
    · rw [List.length_cons, List.length_cons, ih next]

private theorem clear_count {xs ys : List Nat} (pos : ∀ x ∈ xs, 0 < x)
    (move : ys ∈ reductions xs) (zero : 0 ∈ ys) : positiveCount ys+1 = xs.length := by
  have first := reductions_positive_count_ge move
  have second := count_lt_length zero
  rw [positive_length pos] at first
  rw [reduction_length move] at second
  omega

private theorem residual_cons (x : Nat) (xs : List Nat) :
    residual (x :: xs) = (x-1) ^^^ residual xs := rfl

private theorem residual_ones (u : Nat) (xs : List Nat) :
    residual (List.replicate u 1 ++ xs) = residual xs := by
  induction u with
  | zero => rfl
  | succ u ih => rw [List.replicate_succ, List.cons_append, residual_cons, ih]; simp

private theorem parity_step (k : Nat) : 1^^^(k%2) = (k+1)%2 := by
  rcases (show k%2=0 ∨ k%2=1 by omega) with even | odd
  · rw [even]
    change 1 = (k+1)%2
    omega
  · rw [odd]
    change 0 = (k+1)%2
    omega

private theorem residual_twos (k : Nat) (xs : List Nat) :
    residual (List.replicate k 2 ++ xs) = (k%2)^^^residual xs := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, residual_cons, ih, ← Nat.xor_assoc,
      show 2-1=1 by decide, parity_step]

private theorem residual_board (k u : Nat) (xs : List Nat) :
    residual (board k u xs) = (k%2)^^^residual xs := by
  rw [board, residual_twos, residual_ones]

private theorem drop_formula {r k : Nat} {xs ys : List Nat}
    (one : positiveCount xs = r+1) (rem : residual xs = (k%2)^^^residual ys) :
    min 2 (g 1 r xs) = dropLow k ys := by
  rw [g_slack_one 1 one]
  unfold dropLow
  simp only [beq_iff_eq, ← rem]
  by_cases zero : residual xs = 0
  · simp [zero]
  · have large : ¬ residual xs < 1 := by omega
    rw [ite_eq_right large, ite_eq_right zero]
    omega

private theorem clear_two {k u : Nat} {xs : List Nat} (len : 2 ≤ xs.length)
    (pos : ∀ x ∈ xs, 0 < x) (hk : 0 < k) :
    min 2 (g 1 (k+u+xs.length-2) (0 :: board (k-1) u xs)) = dropLow (k-1) xs := by
  apply drop_formula
  · simp only [positiveCount, ite_true, Nat.add_zero, count_board, positive_length pos]
    omega
  · rw [residual_cons, residual_board]
    simp

private theorem lower_two {k u : Nat} {xs : List Nat} (hk : 0 < k) :
    min 2 (g 1 (k+u+xs.length-2) (1 :: board (k-1) u xs)) = lowTwo (k-1) (u+1) xs := by
  have perm : (1 :: board (k-1) u xs).Perm (board (k-1) (u+1) xs) := by
    unfold board
    rw [List.replicate_succ, List.cons_append]
    exact List.perm_middle.symm
  rw [g_perm 1 _ _ _ perm, lowTwo, show k+u+xs.length-2=(k-1)+(u+1)+xs.length-2 by omega]
  rfl

private theorem clear_unit {k u : Nat} {xs : List Nat} (len : 2 ≤ xs.length)
    (pos : ∀ x ∈ xs, 0 < x) (hu : 0 < u) :
    min 2 (g 1 (k+u+xs.length-2) (List.replicate k 2 ++ (0 :: (List.replicate (u-1) 1 ++ xs)))) =
      dropLow k xs := by
  apply drop_formula
  · rw [positiveCount_repeat _ _ (by decide)]
    simp only [positiveCount, ite_true, Nat.add_zero]
    rw [positiveCount_repeat _ _ (by decide), positive_length pos]
    omega
  · rw [residual_twos, residual_cons, residual_ones]
    simp

private theorem slot_value {k u : Nat} {xs ys : List Nat} (len : 2 ≤ xs.length)
    (pos : ∀ x ∈ xs, 0 < x) (move : ys ∈ reductions xs) :
    min 2 (g 1 (k+u+xs.length-2) (board k u ys)) =
      if ys.contains 0 then dropLow k ys else lowTwo k u ys := by
  by_cases zero : 0 ∈ ys
  · rw [List.contains_iff_mem.mpr zero]
    change min 2 (g 1 (k+u+xs.length-2) (board k u ys)) = dropLow k ys
    apply drop_formula
    · rw [count_board]
      have count := clear_count pos move zero
      omega
    · exact residual_board k u ys
  · have missing : ys.contains 0 = false := by
      cases h : ys.contains 0
      · rfl
      · exact (zero (List.contains_iff_mem.mp h)).elim
    rw [missing]
    change min 2 (g 1 (k+u+xs.length-2) (board k u ys)) = lowTwo k u ys
    rw [lowTwo, reduction_length move]
    rfl

/-- The three blocks of the low menu give exactly the truncated options. -/
theorem mem_lowMenu (k u : Nat) (xs : List Nat) (len : 2 ≤ xs.length)
    (pos : ∀ x ∈ xs, 0 < x) (v : Nat) :
    v ∈ lowMenu lowTwo k u xs ↔
      ∃ ys ∈ reductions (List.replicate k 2 ++ (List.replicate u 1 ++ xs)),
        min 2 (g 1 (k+u+xs.length-2) ys) = v := by
  let r := k+u+xs.length-2
  have twos : (0 < k ∧ ∃ t < 2, min 2 (g 1 r (t :: board (k-1) u xs)) = v) ↔
      v ∈ (if 0 < k then [dropLow (k-1) xs, lowTwo (k-1) (u+1) xs] else []) := by
    by_cases hk : 0 < k
    · simp only [hk, true_and, ite_eq_left, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨t, small, eq⟩
        rcases (show t=0 ∨ t=1 by omega) with rfl | rfl
        · exact Or.inl (eq.symm.trans (clear_two len pos hk))
        · exact Or.inr (eq.symm.trans (lower_two hk))
      · rintro (eq | eq)
        · exact ⟨0, by decide, (clear_two len pos hk).trans eq.symm⟩
        · exact ⟨1, by decide, (lower_two hk).trans eq.symm⟩
    · simp [hk]
  have units : (0 < u ∧ ∃ t < 1,
      min 2 (g 1 r (List.replicate k 2 ++ (t :: (List.replicate (u-1) 1 ++ xs)))) = v) ↔
      v ∈ (if 0 < u then [dropLow k xs] else []) := by
    by_cases hu : 0 < u
    · simp only [hu, true_and, ite_eq_left, List.mem_singleton]
      constructor
      · rintro ⟨t, small, eq⟩
        obtain rfl : t=0 := Nat.lt_one_iff.mp small
        exact eq.symm.trans (clear_unit len pos hu)
      · intro eq
        exact ⟨0, by decide, (clear_unit len pos hu).trans eq.symm⟩
    · simp [hu]
  have free : (∃ ys ∈ reductions xs, min 2 (g 1 r (board k u ys)) = v) ↔
      v ∈ (reductions xs).map (fun ys => if ys.contains 0 then dropLow k ys else lowTwo k u ys) := by
    rw [List.mem_map]
    exact exists_congr fun ys => and_congr_right fun move => by rw [slot_value len pos move]
  unfold lowMenu
  rw [List.mem_append, List.mem_append]
  rw [reductions_replicate_iff (fun _ _ p => by rw [g_perm 1 _ _ _ p])]
  rw [reductions_replicate_iff (fun _ _ p => by rw [g_perm 1 _ _ _ (p.append_left (List.replicate k 2))])]
  dsimp only [r, board] at twos units free
  rw [twos, units, free]
  exact or_assoc

private theorem clipped_mex (M : Finset Nat) (vs : List Nat)
    (same : ∀ v < 2, v ∈ vs ↔ v ∈ M) : min 2 (mex M) = lowMex vs := by
  unfold lowMex
  by_cases h0 : 0 ∈ M
  · have zero : vs.contains 0 = true := List.contains_iff_mem.mpr ((same 0 (by decide)).mpr h0)
    rw [zero]
    by_cases h1 : 1 ∈ M
    · have one : vs.contains 1 = true := List.contains_iff_mem.mpr ((same 1 (by decide)).mpr h1)
      rw [one]
      change min 2 (mex M) = 2
      apply min_eq_left
      by_contra! below
      rcases (show mex M = 0 ∨ mex M = 1 by omega) with eq | eq
      · exact mex_not_mem M (eq ▸ h0)
      · exact mex_not_mem M (eq ▸ h1)
    · have one : vs.contains 1 = false := by
        cases h : vs.contains 1
        · rfl
        · exact (h1 ((same 1 (by decide)).mp (List.contains_iff_mem.mp h))).elim
      rw [one]
      have mexOne : mex M = 1 := mex_eq_iff.mpr ⟨h1, fun n below => by
        obtain rfl : n=0 := Nat.lt_one_iff.mp below
        exact h0⟩
      rw [mexOne]
      rfl
  · have zero : vs.contains 0 = false := by
      cases h : vs.contains 0
      · rfl
      · exact (h0 ((same 0 (by decide)).mp (List.contains_iff_mem.mp h))).elim
    rw [zero, (mex_eq_zero_iff M).mpr h0]
    rfl

theorem lowTwo_eq (k u : Nat) (xs : List Nat) (len : 2 ≤ xs.length)
    (pos : ∀ x ∈ xs, 0 < x) : lowTwo k u xs = lowMex (lowMenu lowTwo k u xs) := by
  let r := k+u+xs.length-2
  have live : r < positiveCount (board k u xs) := by
    rw [count_board, positive_length pos]
    dsimp only [r]
    omega
  change min 2 (g 1 r (board k u xs)) = _
  rw [g_at_live 1 live]
  apply clipped_mex
  intro v small
  dsimp only [r]
  rw [mem_lowMenu k u xs len pos, mem_gOptions]
  constructor
  · rintro ⟨ys, move, eq⟩
    exact ⟨ys, move, by omega⟩
  · rintro ⟨ys, move, eq⟩
    exact ⟨ys, move, by omega⟩

#print axioms lowTwo_perm
#print axioms mem_lowMenu
#print axioms lowTwo_eq

end GalesNim.Threshold.Boundary
