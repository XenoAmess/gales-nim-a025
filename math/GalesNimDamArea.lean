module
public import GalesNimDamDepth
public import GalesNimDamRoot
import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section
namespace GalesNim.Threshold.Dam

variable {X : List Nat} {A k D j m u r Q d s : Nat}

/-- Prescribed observation depth at the refined cutoff, for any
number of inserted pairs. The initial budgets apply to all children. -/
theorem depth_star (ok : Valid X) (len : X.length ≤ k) (area : X.sum-X.length ≤ A-k)
    (ka : k ≤ A) (tj : TriK A k j) (small : X.length+m+u-r ≤ Q)
    (room : Star A k Q j+d ≤ min (X.length+m) r) (t : Nat) :
    Obs d r X m u (r+2*t) X (m+2*t) u := by
  obtain ⟨D,td⟩ := exists_tri A
  apply depth_many (A:=A) (K:=Star A k Q j) (k_le_star ka) _ ok len area small room t
  intro Y r' n v valid count mass live q fit
  exact root_period valid count mass ka td tj live q fit

theorem depth_B (ok : Valid X) (len : X.length ≤ k) (area : X.sum-X.length ≤ A-k)
    (ka : k ≤ A) (td : Tri A D) (small : X.length+m+u-r ≤ Q)
    (room : B A k Q D+d ≤ min (X.length+m) r) (t : Nat) :
    Obs d r X m u (r+2*t) X (m+2*t) u := by
  obtain ⟨j,tj⟩ := exists_triK A k
  have cmp := star_le (Q:=Q) td tj ka
  exact depth_star ok len area ka tj small (by omega) t

/-- Corollary 15, in the removal direction stated in the paper. -/
theorem remove_depth (ok : Valid X) (td : Tri X.sum D)
    (q : Q = X.length+m+u-r) (ev : s%2 = 0)
    (room : B X.sum X.length Q D + d + s ≤ min (X.length+m) r) :
    Obs d r X m u (r-s) X (m-s) u := by
  have ka : X.length ≤ X.sum := List.length_le_sum_of_one_le X ok
  have wide : X.length ≤ B X.sum X.length Q D := by unfold B;omega
  have o := depth_B (m:=m-s) (u:=u) (r:=r-s) (Q:=Q) (d:=d) ok le_rfl le_rfl
    ka td (by omega) (by omega) (s/2)
  rw [show r-s+2*(s/2)=r by omega,show m-s+2*(s/2)=m by omega] at o
  exact o.symm

/-- Removal remains valid for the smaller cutoff. -/
theorem remove_depth_star (ok : Valid X) (tj : TriK X.sum X.length j)
    (q : Q = X.length+m+u-r) (ev : s%2 = 0)
    (room : Star X.sum X.length Q j + d + s ≤ min (X.length+m) r) :
    Obs d r X m u (r-s) X (m-s) u := by
  have ka : X.length ≤ X.sum := List.length_le_sum_of_one_le X ok
  have wide := k_le_star (Q:=Q) (j:=j) ka
  have o := depth_star (m:=m-s) (u:=u) (r:=r-s) (Q:=Q) (d:=d) ok le_rfl le_rfl
    ka tj (by omega) (by omega) (s/2)
  rw [show r-s+2*(s/2)=r by omega,show m-s+2*(s/2)=m by omega] at o
  exact o.symm

theorem area_upper (td : Tri A D) : AreaLaw A (2*(A:Int)+3*(D:Int)+3) := by
  intro X m u r d ok mass _ _ room
  have ka : X.length ≤ A := (List.length_le_sum_of_one_le X ok).trans mass.le
  obtain ⟨j,tj⟩ := exists_triK A X.length
  have bound := dk_le td tj ka
  exact depth_star (Q:=X.length+m+u-r) (d:=d) ok le_rfl (by omega) ka tj le_rfl
    (by unfold Star;omega) 1

/-- Existence of the least *integer* allowance, including the case A=0.
Shift by one before using Nat.find so that no negative optimum is lost. -/
theorem area_cost (td : Tri A D) :
    ∃ C : Int, IsLeast {z | AreaLaw A z} C ∧
      (A : Int)-1 ≤ C ∧ C ≤ 2*(A:Int)+3*(D:Int)+3 := by
  classical
  let p (n : Nat) := AreaLaw A ((n:Int)-1)
  have exists_p : ∃ n, p n := by
    refine ⟨2*A+3*D+4,?_⟩
    unfold p
    rw [show ((↑(2*A+3*D+4) : Int)-1) = 2*(A:Int)+3*(D:Int)+3 by omega]
    exact area_upper td
  have law : AreaLaw A (↑(Nat.find exists_p)-1) := Nat.find_spec exists_p
  have least : ∀ z, AreaLaw A z → ↑(Nat.find exists_p)-1 ≤ z := by
    intro z hz
    have low := area_lower hz
    have ht : p (z+1).toNat := by
      unfold p
      rw [show (↑(z+1).toNat : Int)-1=z by omega]
      exact hz
    have cmp := Nat.find_min' exists_p ht
    omega
  exact ⟨_,⟨law,fun z hz => least z hz⟩,area_lower law,least _ (area_upper td)⟩

#print axioms depth_star
#print axioms depth_B
#print axioms remove_depth
#print axioms remove_depth_star
#print axioms area_upper
#print axioms area_cost

end GalesNim.Threshold.Dam
