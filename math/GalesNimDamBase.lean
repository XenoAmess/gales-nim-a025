module
public import GalesNimThresholdPadding
public import GalesNimLayerPeriod

@[expose] public section
namespace GalesNim.Threshold.Dam

/-- Lists record excesses over two. Order is immaterial. -/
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

end GalesNim.Threshold.Dam
