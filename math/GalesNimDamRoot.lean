module
public import GalesNimDamPaired
public import GalesNimDamCap
public import GalesNimDamFringe

@[expose] public section
namespace GalesNim.Threshold.Dam

theorem dk_le {A k D j : Nat} (td : Tri A D) (tj : TriK A k j) (ka : k ≤ A) :
    j ≤ D := by
  by_contra! lt
  obtain ⟨le,lim,_⟩ := tj
  have bd := Nat.mul_le_mul (show D+1 ≤ j by omega) (show D+2 ≤ j+1 by omega)
  rw [Nat.mul_sub,Nat.mul_one] at lim
  rw [Nat.mul_succ j] at bd
  have := td.2
  omega

theorem star_le {A k Q D j : Nat} (td : Tri A D) (tj : TriK A k j) (ka : k ≤ A) :
    Star A k Q j ≤ B A k Q D := by
  have := dk_le td tj ka
  have := tj.1
  unfold Star B
  omega

theorem k_le_star {A k Q j : Nat} (ka : k ≤ A) : k ≤ Star A k Q j := by
  unfold Star; omega

/-- The two rank bounds specialized to actual positions in the common rectangle. -/
theorem onsets {k r h q : Nat} {X : List Nat}
    (ok : Valid X) (len : X.length ≤ k) (live : 0 < q) (hi : h+2 ≤ r)
    (large : k+2*(X.sum+q) ≤ h ∨
      k+(X.sum+q)+min (G r h X q) (G r (h+2) X q) ≤ h) :
    G r h X q = G r (h+2) X q := by
  let x : Label k := ⟨X,q,ok,len,live⟩
  rcases large with a | a
  · exact GaleLayers.doubleRank (Label.paired k r) (X.sum+q) x le_rfl h a hi
  · let v := min (G r h X q) (G r (h+2) X q)
    exact GaleLayers.targetRank (Label.paired k r) (X.sum+q+v) x v le_rfl h
      (by unfold v; omega) hi le_rfl

theorem rectangle_period {A k Q D j r h q : Nat} {X : List Nat}
    (ok : Valid X) (len : X.length ≤ k) (area : X.sum-X.length ≤ A-k)
    (ka : k ≤ A) (td : Tri A D) (tj : TriK A k j) (live : 0 < q) (small : q ≤ Q)
    (room : Star A k Q j ≤ h) (hi : h+2 ≤ r) :
    G r h X q = G r (h+2) X q := by
  apply onsets ok len live hi
  have bd : G r h X q ≤ min (A+2*D+3) (A-k+3*j+3) := cap ok len area ka td tj
  unfold Star at room
  omega

theorem root_inside {A k Q D j r m u : Nat} {X : List Nat}
    (ok : Valid X) (len : X.length ≤ k) (area : X.sum-X.length ≤ A-k)
    (ka : k ≤ A) (td : Tri A D) (tj : TriK A k j) (live : r < X.length+m+u)
    (small : X.length+m+u-r ≤ Q) (room : Star A k Q j ≤ X.length+m)
    (inside : X.length+m ≤ r) :
    grundy r (board X m u) = grundy (r+2) (board X (m+2) u) := by
  let h := X.length+m
  let q := X.length+m+u-r
  have eq := rectangle_period (r:=r+2) (h:=h) (q:=q) ok len area ka td tj
    (by unfold q; omega) small room (by unfold h; omega)
  have pad := grundy_pad_units r 2 (board X m u) (by rw [board_hard]; omega)
  have join : List.replicate 2 1 ++ board X m u = board X m (u+2) := by
    simp [board,List.replicate_succ]
  rw [join] at pad
  unfold G at eq
  rw [show h-X.length=m by unfold h; omega,
      show r+2+q-h=u+2 by unfold h q; omega,
      show h+2-X.length=m+2 by unfold h; omega,
      show r+2+q-(h+2)=u by unfold h q; omega] at eq
  exact pad.symm.trans eq

/-- Adding two twos and raising the stopping threshold by two. A single
budget works throughout the down-set, also when the root is in the fringe. -/
theorem root_period {A k Q D j r m u : Nat} {X : List Nat}
    (ok : Valid X) (len : X.length ≤ k) (area : X.sum-X.length ≤ A-k)
    (ka : k ≤ A) (td : Tri A D) (tj : TriK A k j) (live : r < X.length+m+u)
    (small : X.length+m+u-r ≤ Q) (room : Star A k Q j ≤ min (X.length+m) r) :
    grundy r (board X m u) = grundy (r+2) (board X (m+2) u) :=
  lift_fringe (k_le_star ka)
    (fun v l a => root_inside v l a ka td tj)
    ok len area live small room

#print axioms star_le
#print axioms onsets
#print axioms rectangle_period
#print axioms root_period
end GalesNim.Threshold.Dam
