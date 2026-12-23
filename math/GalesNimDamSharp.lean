module

public import GalesNimDamSharpValues
public import GalesNimDamObs

@[expose] public section
namespace GalesNim.Threshold.Dam

theorem Under63.closed {X : List Nat} {i b : Nat} (s : Under63 X)
    (mem : i ∈ X) (lt : b < i+2) : Under63 (nextX X i b) := by
  match X with
  | [] => contradiction
  | [x] =>
    simp only [List.mem_singleton] at mem
    subst i
    change x ≤ 6 at s
    unfold nextX
    rw [List.erase_cons_head]
    split <;> simp only [Under63]; omega
  | [x,y] =>
    change x ≤ 6 ∧ y ≤ 6 ∧ (x ≤ 3 ∨ y ≤ 3) at s
    simp at mem
    by_cases first : x=i
    · subst i
      unfold nextX
      rw [List.erase_cons_head]
      split <;> simp only [Under63] <;> omega
    · have sy : i=y := mem.resolve_left (Ne.symm first)
      subst i
      unfold nextX
      rw [List.erase_cons_tail (by simpa using first : ¬(x == y) = true),List.erase_cons_head]
      split <;> simp only [Under63] <;> omega
  | _::_::_::_ => exact False.elim s

/-- From one step below the proposed cutoff, d moves from two to one
reach roots of different values. This also covers the empty path. -/
theorem sharp_failure (Q d : Nat) (hq : 3 ≤ Q) :
    ¬ Obs d (Q+d-1) [3,6] (Q+d-1-2) Q (Q+d-1+2) [3,6] (Q+d-1) Q := by
  intro o
  have fail := sharp_fail (Q-3) d
  rw [show Q-3+2+d=Q+d-1 by omega,show Q-3+3=Q by omega] at fail
  have eq := (o.twos (by simp; omega) (by omega)).2
  rw [show Q+d-1-2-d=Q-3 by omega,show Q+d-1-d=Q-3+2 by omega] at eq
  exact fail eq

/-- Over the whole order ideal, each surplus is bounded by the hard
count at every node that can occur before the prescribed horizon. -/
theorem sharp_success (Q d h : Nat) (hq : 3 ≤ Q) (late : Q+d ≤ h) :
    Obs d h [3,6] (h-2) Q (h+2) [3,6] h Q := by
  have stable : ∀ {Y : List Nat} {m u : Nat}, Under63 Y → Valid Y → Y.length+m ≤ h →
      h < Y.length+m+u → Y.length+m+u-h ≤ Q → Q ≤ min (Y.length+m) h →
      grundy h (board Y m u) = grundy (h+2) (board Y (m+2) u) := by
    intro Y m u small _ sat _ surplus high
    exact sharp_values small (by omega) sat (by omega)
  have eq := depth_aux (P:=Under63) (K:=Q) (L:=h) (Q:=Q) (r:=h)
    (fun s => s.length_le.trans (by omega)) Under63.closed stable
    (X:=[3,6]) (m:=h-2) (u:=Q) (d:=d)
    (by simp [Under63]) (by simp [Valid]) (by simp;omega)
    (by simp;omega) (by simp;omega)
  rw [show h-2+2=h by omega] at eq
  exact eq

/-- Theorem 16. In the family with one heap each of heights five and
eight, r=h and u=Q, the least uniform two-step onset is exactly Q+d.
The comparison tests all height-labelled plays, with SG values at all
nodes including the root. It makes no assertion about isolated matches. -/
theorem sharp_depth (Q d M : Nat) (hq : 3 ≤ Q) :
    (2 ≤ M ∧ ∀ h ≥ M, Obs d h [3,6] (h-2) Q (h+2) [3,6] h Q) ↔ Q+d ≤ M := by
  constructor
  · intro claim
    by_contra short
    exact sharp_failure Q d hq (claim.2 (Q+d-1) (by omega))
  · intro late
    exact ⟨by omega,fun h hh => sharp_success Q d h hq (by omega)⟩

#print axioms sharp_failure
#print axioms sharp_success
#print axioms sharp_depth

end GalesNim.Threshold.Dam
