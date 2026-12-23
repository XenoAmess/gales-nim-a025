module

public import GalesNimDamBase
public import GalesNimThresholdBoundaryFront

@[expose] public section

namespace GalesNim.Threshold.Dam

/-- Subdiagrams of the excess partition (6,3), in either order. -/
def Under63 : List Nat → Prop
  | [] => True
  | [x] => x ≤ 6
  | [x,y] => x ≤ 6 ∧ y ≤ 6 ∧ (x ≤ 3 ∨ y ≤ 3)
  | _ => False

theorem Under63.length_le {X : List Nat} (small : Under63 X) : X.length ≤ 2 := by
  match X with
  | [] | [_] | [_,_] => simp
  | _::_::_::_ => exact False.elim small

private def slots (k u a b : Nat) :=
  List.replicate u 1 ++ (List.replicate k 2 ++ [a,b])

private theorem slot_hard (k u a b : Nat) : hardCount (slots k u a b) ≤ k+2 := by
  rw [slots,hardCount_unit_prefix]
  induction k with
  | zero =>
    simp only [List.replicate_zero,List.nil_append,hardCount]
    split_ifs <;> omega
  | succ k ih => simp [List.replicate_succ,hardCount]; omega

private theorem slot_positive (k u a b : Nat) :
    positiveCount (slots k u a b) ≤ k+2+u := by
  rw [slots,positiveCount_unit_prefix]
  have t : positiveCount (List.replicate k 2 ++ [a,b]) ≤ k+2 := by
    induction k with
    | zero =>
      simp only [List.replicate_zero,List.nil_append,positiveCount]
      split_ifs <;> omega
    | succ k ih => simp [List.replicate_succ,positiveCount]; omega
  omega

private theorem unpad (k u a b p : Nat) :
    grundy (k+2+p) (slots k u a b) = twosRow k (u-p) a b := by
  by_cases cp : p ≤ u
  · have decomp : slots k u a b = List.replicate p 1 ++ slots k (u-p) a b := by
      simp only [slots,← List.append_assoc,← List.replicate_add, Nat.add_sub_of_le cp]
    rw [decomp,grundy_pad_units _ _ _ (slot_hard k (u-p) a b)]
    rfl
  · have stop := slot_positive k u a b
    have empty := slot_positive k (u-p) a b
    refine (grundy_at_terminal (by omega : positiveCount (slots k u a b) ≤ k+2+p)).trans ?_
    exact (grundy_at_terminal (by omega : positiveCount (slots k (u-p) a b) ≤ k+2)).symm

private theorem slots_repeat (k u a b r : Nat) (ha : a ≤ 5) (hb : b ≤ 8)
    (high : k+2 ≤ r) (bound : u ≤ r) :
    grundy r (slots k u a b) = grundy (r+2) (slots (k+2) u a b) := by
  let p := r-(k+2)
  have l := unpad k u a b p
  have h := unpad (k+2) u a b p
  rw [show k+2+p=r by unfold p; omega] at l
  rw [show k+2+2+p=r+2 by unfold p; omega] at h
  rw [l,h,twos_identification k _ a b ha hb,twos_identification (k+2) _ a b ha hb]
  have shift : twosFront k (u-p) = twosFront (k+2) (u-p) := by
    have lim : u-p ≤ k+2 := by unfold p; omega
    unfold twosFront
    split_ifs <;> omega
  simp only [twosCandidate,shift,show (k+2)%2=k%2 by omega]

private theorem one_slot (m u x : Nat) :
    board [x] (m+1) u = slots m u 2 (x+2) := by
  simp only [board,slots,List.map_cons,List.map_nil,List.replicate_add,
    List.append_assoc,List.replicate_one,List.cons_append,List.nil_append]

private theorem no_slot (m u : Nat) :
    board [] (m+2) u = slots m u 2 2 := by
  simp only [board,slots,List.map_nil,List.replicate_add,List.append_nil]
  rfl

private theorem swap_slot (m u x y : Nat) :
    (board [x,y] m u).Perm (slots m u (y+2) (x+2)) := by
  exact ((List.Perm.swap _ _ []).append_left _).append_left _

/-- The actual values on every subdiagram repeat at distance two when
the hard count is at least the current surplus and at least two. -/
theorem sharp_values {X : List Nat} {m u r : Nat} (small : Under63 X)
    (two : 2 ≤ X.length+m) (sat : X.length+m ≤ r) (late : u ≤ r) :
    grundy r (board X m u) = grundy (r+2) (board X (m+2) u) := by
  match X with
  | [] =>
    simp only [List.length_nil] at two sat
    obtain ⟨k,rfl⟩ : ∃ k : Nat, m = k+2 := ⟨m-2,by omega⟩
    rw [no_slot,no_slot]
    exact slots_repeat k u 2 2 r (by decide) (by decide) (by omega) late
  | [x] =>
    simp only [List.length_nil,List.length_cons] at two sat
    change x ≤ 6 at small
    obtain ⟨k,rfl⟩ : ∃ k : Nat, m = k+1 := ⟨m-1,by omega⟩
    rw [one_slot,one_slot]
    exact slots_repeat k u 2 (x+2) r (by decide) (by omega) (by omega) late
  | [x,y] =>
    simp only [List.length_nil,List.length_cons] at sat
    rcases small with ⟨hx,hy,hx'|hy'⟩
    · exact slots_repeat m u (x+2) (y+2) r (by omega) (by omega) (by omega) late
    · rw [grundy_perm _ _ _ (swap_slot m u x y),grundy_perm _ _ _ (swap_slot (m+2) u x y)]
      exact slots_repeat m u (y+2) (x+2) r (by omega) (by omega) (by omega) late
  | _::_::_::_ => exact False.elim small

/-- The terminal nodes of the lower-bound test path lie on opposite
sides of the moving diagonal, after deleting the unit padding. -/
theorem sharp_fail (k d : Nat) :
    grundy (k+2+d) (board [3,6] k (k+3+d)) ≠
      grundy (k+2+d+2) (board [3,6] (k+2) (k+3+d)) := by
  change grundy (k+2+d) (slots k (k+3+d) 5 8) ≠
    grundy (k+2+d+2) (slots (k+2) (k+3+d) 5 8)
  rw [show k+2+d+2=k+2+2+d by omega,unpad,unpad,
    Nat.add_sub_cancel,twos_front_exact,twos_front_exact]
  have sep := (Boundary.front_step 0 (by decide) k (k+3)).mpr rfl
  simpa only [Boundary.front_eq 0 (by decide),ite_true] using sep

#print axioms sharp_values
#print axioms sharp_fail

end GalesNim.Threshold.Dam
