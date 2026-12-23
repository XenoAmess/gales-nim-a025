module

public import Mathlib.Data.Finset.Max

public import Mathlib.Data.List.Basic
public import Mathlib.Order.Bounds.Defs

@[expose] public section
-- Comparator specification only. No solution module imports this file.
namespace GalesNim.Threshold

open Finset

theorem mex_range_nonempty (options : Finset Nat) :
    ((range (options.card + 1)) \ options).Nonempty := by sorry

def mex (options : Finset Nat) : Nat :=
  ((range (options.card + 1)) \ options).min' (mex_range_nonempty options)

def positiveCount : List Nat → Nat
  | [] => 0
  | x :: xs => positiveCount xs + if x = 0 then 0 else 1

/-- All outcomes of reducing exactly one heap, before testing the stop rule. -/
def reductions : List Nat → List (List Nat)
  | [] => []
  | x :: xs =>
    ((List.range x).map fun y => y :: xs) ++ ((reductions xs).map fun ys => x :: ys)

theorem reductions_sum_lt {xs ys : List Nat} (h : ys ∈ reductions xs) :
    ys.sum < xs.sum := by sorry

def grundy (r : Nat) (xs : List Nat) : Nat :=
  if positiveCount xs ≤ r then 0
  else mex (((reductions xs).attach.map fun ⟨ys, _⟩ => grundy r ys).toFinset)
termination_by xs.sum
decreasing_by exact reductions_sum_lt ‹_›

namespace Dam

def Valid (X : List Nat) : Prop := ∀ x ∈ X, 0 < x

def board (X : List Nat) (m u : Nat) : List Nat :=
  List.replicate u 1 ++ (List.replicate m 2 ++ X.map (· + 2))

def G (r h : Nat) (X : List Nat) (q : Nat) : Nat :=
  grundy r (board X (h-X.length) (r+q-h))

def Tri (A D : Nat) : Prop := D*(D+1) ≤ 2*A ∧ 2*A < (D+1)*(D+2)
def TriK (A k j : Nat) : Prop :=
  j ≤ k ∧ j*(j-1) ≤ 2*(A-k) ∧ (j = k ∨ 2*(A-k) < j*(j+1))

def B (A k Q D : Nat) := k+A+Q+min (A+Q) (A+2*D+3)
def Star (A k Q j : Nat) := min (k+2*(A+Q)) (2*A+Q+3*j+3)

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

def AreaLaw (A : Nat) (C : Int) : Prop :=
  ∀ {X : List Nat} {m u r d : Nat}, Valid X → X.sum = A →
    0 < d → r < X.length+m+u →
    (↑(X.length+m+u-r) : Int) + ↑d + C ≤ ↑(min (X.length+m) r) →
    Obs d r X m u (r+2) X (m+2) u

variable {X : List Nat} {A k D j m u r Q d s : Nat}

theorem remove_depth (ok : Valid X) (td : Tri X.sum D)
    (q : Q = X.length+m+u-r) (ev : s%2 = 0)
    (room : B X.sum X.length Q D + d + s ≤ min (X.length+m) r) :
    Obs d r X m u (r-s) X (m-s) u := by sorry

theorem remove_depth_star (ok : Valid X) (tj : TriK X.sum X.length j)
    (q : Q = X.length+m+u-r) (ev : s%2 = 0)
    (room : Star X.sum X.length Q j + d + s ≤ min (X.length+m) r) :
    Obs d r X m u (r-s) X (m-s) u := by sorry

theorem sharp_depth (Q d M : Nat) (hq : 3 ≤ Q) :
    (2 ≤ M ∧ ∀ h ≥ M, Obs d h [3,6] (h-2) Q (h+2) [3,6] h Q) ↔ Q+d ≤ M := by sorry

theorem area_cost (td : Tri A D) :
    ∃ C : Int, IsLeast {z | AreaLaw A z} C ∧
      (A : Int)-1 ≤ C ∧ C ≤ 2*(A:Int)+3*(D:Int)+3 := by sorry

def RootAreaLaw (A C : Nat) : Prop :=
  ∀ {X : List Nat} {m u r : Nat}, Valid X → X.sum = A → r < X.length+m+u →
    (X.length+m+u-r)+C ≤ min (X.length+m) r →
    grundy r (board X m u) = grundy (r+2) (board X (m+2) u)

theorem root_area_cost (td : Tri A D) :
    ∃ C : Nat, IsLeast {z | RootAreaLaw A z} C ∧ C ≤ 2*A+3*D+3 ∧
      (8≤A → A≤C+4) ∧ (7≤A → A%2=1 → A≤C+3) := by sorry

end Dam
end GalesNim.Threshold
