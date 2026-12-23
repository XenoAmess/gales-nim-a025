module
public import GalesNimThresholdBoundarySound

@[expose] public section
namespace GalesNim.Threshold.Boundary

def lowFold (k : Nat) : Nat :=
  if k < 2 then k else 2 + k%2

def lowFn (H : Nat → Nat → List Nat → Nat) (k u : Nat) (xs : List Nat) : Nat :=
  H (lowFold k) (min u 1) xs

def lowGrid (H : Nat → Nat → List Nat → Nat) (q : Nat) (xs : List Nat) : Bool :=
  (List.range q).all (fun k => lowCheck (lowFn H) k 0 xs && lowCheck (lowFn H) k 1 xs)

private theorem check_transfer (H : Nat → Nat → List Nat → Nat) (k l u : Nat) (xs : List Nat)
    (present : 0 < k ↔ 0 < l) (parity : k%2 = l%2)
    (curr : lowFold k = lowFold l) (prev : lowFold (k-1) = lowFold (l-1)) :
    lowCheck (lowFn H) k u xs = lowCheck (lowFn H) l (min u 1) xs := by
  have prior : (k-1)%2 = (l-1)%2 := by omega
  have units : 0 < min u 1 ↔ 0 < u := by omega
  have next : min (min u 1 + 1) 1 = min (u+1) 1 := by omega
  have now : min (min u 1) 1 = min u 1 := by omega
  simp only [lowCheck, lowMenu, lowFn, dropLow, parity, prior, curr, prev, present, units, next, now]

/-- Beyond the first three levels, both the current and preceding rows fold
with period two. Checking through row four therefore covers every level. -/
theorem lowFinite {b : List Nat} (len : 2 ≤ b.length) (H : Nat → Nat → List Nat → Nat)
    (symm : ∀ k u xs ys, xs.Perm ys → H k u xs = H k u ys)
    (q : Nat) (test : (boxes b).all (lowGrid H q) = true)
    (k : Nat) (bound : k < q ∨ 5 ≤ q) (u : Nat) (xs : List Nat) (inside : Box b xs) :
    lowTwo k u xs = lowFn H k u xs := by
  refine lowSound (K := fun i => i < q ∨ 5 ≤ q) len (by intros; omega) (lowFn H)
    (fun _ _ ys zs perm => symm _ _ ys zs perm) ?_ k bound u xs inside
  intro i hi v ys inBox
  let l := if i < 5 then i else 4 - i%2
  have lt : l < q := by unfold l; split <;> omega
  have hp : 0 < i ↔ 0 < l := by unfold l; split <;> omega
  have par : i%2 = l%2 := by unfold l; split <;> omega
  have curr : lowFold i = lowFold l := by unfold lowFold l; split_ifs <;> omega
  have prev : lowFold (i-1) = lowFold (l-1) := by unfold lowFold l; split_ifs <;> omega
  rw [check_transfer H i l v ys hp par curr prev]
  have all := List.all_eq_true.mp test ys (mem_boxes.mpr inBox)
  have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all l (List.mem_range.mpr lt))
  rcases (show min v 1 = 0 ∨ min v 1 = 1 by omega) with h | h
  · rw [h]; exact both.1
  · rw [h]; exact both.2

#print axioms lowFinite

end GalesNim.Threshold.Boundary
