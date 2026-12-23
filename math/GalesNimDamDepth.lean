module
public import GalesNimDamObs
import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section
namespace GalesNim.Threshold.Dam

section Observations
open scoped Classical

/-- Follow a word of source/destination height pairs. Failure denotes an
illegal path, while some 0 is a legal path ending at value zero. -/
noncomputable def readPath (r : Nat) : List (Nat × Nat) → List Nat → Nat → Nat → Option Nat
  | [],X,m,u => some (grundy r (board X m u))
  | (a,b)::rest,X,m,u =>
      if Legal r X m u a b then
        readPath r rest (playX X a b) (playM m a b) (playU u a b)
      else none

/-- Comparing truncated trees is exactly equality of every height-labelled
path observation of length at most d. Taking each prefix also tests the
value at each intermediate node. -/
theorem obs_iff_all_paths {X Y : List Nat} {d r m u s n v : Nat} :
    Obs d r X m u s Y n v ↔
      ∀ path : List (Nat × Nat), path.length ≤ d →
      readPath r path X m u = readPath s path Y n v := by
  induction d generalizing X Y m u n v with
  | zero =>
    constructor
    · intro obs path len
      have empty : path = [] := List.length_eq_zero_iff.mp (by omega)
      simpa only [empty,readPath,Option.some.injEq] using obs.root
    · intro all
      simpa only [Obs,readPath,Option.some.injEq] using all [] (by simp)
  | succ d ih =>
    constructor
    · intro obs path len
      cases path with
      | nil => exact congrArg some obs.root
      | cons h rest =>
        obtain ⟨a,b⟩ := h
        have step := obs.2 a b
        rw [readPath,readPath,←step.1]
        split
        next h => exact (ih.mp (step.2 h)) rest (by simp only [List.length_cons] at len;omega)
        · rfl
    · intro all
      have root := all [] (by simp)
      refine ⟨by simpa only [readPath,Option.some.injEq] using root, fun a b => ?_⟩
      have one := all [(a,b)] (by simp)
      by_cases l : Legal r X m u a b <;> by_cases h : Legal s Y n v a b
      · refine ⟨iff_of_true l h,fun _ => ih.mpr ?_⟩
        intro path short
        have both := all ((a,b)::path) (by simpa using short)
        simpa only [readPath,ite_eq_left l,ite_eq_left h] using both
      · simp [readPath,l,h] at one
      · simp [readPath,l,h] at one
      · exact ⟨iff_of_false l h,fun bad => False.elim (l bad)⟩

#print axioms obs_iff_all_paths
end Observations

/-- A bound suited to a single pair of twos lifts to any depth.
The root bound may use the original shape budgets at every node. -/
theorem depth_lift {A k Q K r : Nat} (wide : k ≤ K)
    (stable : ∀ {Y : List Nat} {n v : Nat}, Valid Y → Y.length ≤ k →
      Y.sum-Y.length ≤ A-k → r < Y.length+n+v → Y.length+n+v-r ≤ Q →
      K ≤ min (Y.length+n) r →
      grundy r (board Y n v) = grundy (r+2) (board Y (n+2) v))
    {X : List Nat} {m u d : Nat} (ok : Valid X) (len : X.length ≤ k)
    (area : X.sum-X.length ≤ A-k) (small : X.length+m+u-r ≤ Q)
    (room : K+d ≤ min (X.length+m) r) :
    Obs d r X m u (r+2) X (m+2) u := by
  let P (Y : List Nat) := Valid Y ∧ Y.length ≤ k ∧ Y.sum-Y.length ≤ A-k
  have closed : ∀ {Y i b}, P Y → i ∈ Y → b < i+2 → P (nextX Y i b) := by
    intro Y i b p mem lt
    obtain ⟨pos,bound,mass⟩ := p
    refine ⟨valid_next pos,?_⟩
    have hp := pos i mem
    have le := (List.perm_cons_erase mem).length_eq
    have se := (List.perm_cons_erase mem).sum_eq
    simp only [List.length_cons,List.sum_cons] at le se
    unfold nextX
    split
    · omega
    · simp only [List.length_cons,List.sum_cons]; omega
  apply depth_aux (P:=P) (K:=K) (L:=X.length+m) (Q:=Q)
    (fun p => p.2.1.trans wide) closed _ ⟨ok,len,area⟩ ok le_rfl small room
  intro Y n v p valid _ live q high
  exact stable valid p.2.1 p.2.2 live q high

/-- Keep the surplus fixed while inserting t pairs of twos. -/
theorem depth_many {A k Q K : Nat} (wide : k ≤ K)
    (stable : ∀ {Y : List Nat} {r n v : Nat}, Valid Y → Y.length ≤ k →
      Y.sum-Y.length ≤ A-k → r < Y.length+n+v → Y.length+n+v-r ≤ Q →
      K ≤ min (Y.length+n) r →
      grundy r (board Y n v) = grundy (r+2) (board Y (n+2) v))
    {X : List Nat} {m u d r : Nat} (ok : Valid X) (len : X.length ≤ k)
    (area : X.sum-X.length ≤ A-k) (small : X.length+m+u-r ≤ Q)
    (room : K+d ≤ min (X.length+m) r) (t : Nat) :
    Obs d r X m u (r+2*t) X (m+2*t) u := by
  induction t with
  | zero =>
    simpa using Obs.refl d r X m u
  | succ t ih =>
    have next := depth_lift (A:=A) (Q:=Q) (r:=r+2*t) (m:=m+2*t) (d:=d) (u:=u)
      wide stable ok len area (by omega) (by omega)
    rw [show r+2*(t+1)=r+2*t+2 by omega,show m+2*(t+1)=m+2*t+2 by omega]
    exact ih.trans next

/-- An integer allowance C works at every positive depth at area A. -/
def AreaLaw (A : Nat) (C : Int) : Prop :=
  ∀ {X : List Nat} {m u r d : Nat}, Valid X → X.sum = A →
    0 < d → r < X.length+m+u →
    (↑(X.length+m+u-r) : Int) + ↑d + C ≤ ↑(min (X.length+m) r) →
    Obs d r X m u (r+2) X (m+2) u

/-- With d-1 twos the d-th move from two to one is unavailable.
The surplus is one throughout the common prefix. This is purely a
label obstruction, hence no lower bound at depth zero follows. -/
theorem area_counter (A d : Nat) (pos : 0 < d) :
    ¬ Obs d (A+d-1) (List.replicate A 1) (d-1) 1
      (A+d-1+2) (List.replicate A 1) (d-1+2) 1 := by
  intro eq
  have enough := (eq.symm.twos (by rw [List.length_replicate];omega) (by omega)).1
  omega

theorem area_lower {A : Nat} {C : Int} (law : AreaLaw A C) : (A : Int) - 1 ≤ C := by
  by_contra small
  have mass : (List.replicate A 1).sum = A := by
    rw [List.sum_const_nat, Nat.mul_one]
  exact area_counter A 1 (by decide) (law (by simp [Valid,List.mem_replicate]) mass
    (by decide) (by rw [List.length_replicate];omega) (by rw [List.length_replicate];omega))

#print axioms depth_lift
#print axioms depth_many
#print axioms area_counter
#print axioms area_lower

end GalesNim.Threshold.Dam
