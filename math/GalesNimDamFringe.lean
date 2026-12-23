module
public import GalesNimDamMenu
import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section
namespace GalesNim.Threshold.Dam

/-- Transfer agreement in the full rectangle to its fringe. In the
fringe a two is always present on the shorter side. A single move can
decrease the hard count by only one, so it leaves at least K hard heaps.
The induction measure is the total number of stones on the shorter side. -/
theorem lift_fringe {A k Q K : Nat} (wide : k ≤ K)
    (inside : ∀ {X : List Nat} {m u r : Nat}, Valid X → X.length ≤ k →
      X.sum-X.length ≤ A-k → r < X.length+m+u → X.length+m+u-r ≤ Q →
      K ≤ X.length+m → X.length+m ≤ r →
      grundy r (board X m u) = grundy (r+2) (board X (m+2) u))
    {X : List Nat} {m u r : Nat} (ok : Valid X) (len : X.length ≤ k)
    (area : X.sum-X.length ≤ A-k) (live : r < X.length+m+u)
    (small : X.length+m+u-r ≤ Q) (room : K ≤ min (X.length+m) r) :
    grundy r (board X m u) = grundy (r+2) (board X (m+2) u) := by
  generalize weight : X.sum + 2*(X.length + m) + u = n
  induction n using Nat.strongRecOn generalizing X m u with
  | ind n ih =>
    by_cases inner : X.length+m ≤ r
    · exact inside ok len area live small (by omega) inner
    have hm : 0 < m := by omega
    have child (Y : List Nat) (c d : Nat) (valid : Valid Y)
        (length : Y.length ≤ k) (cap : Y.sum-Y.length ≤ A-k)
        (pos : Y.length+c+d ≤ X.length+m+u)
        (hard : K ≤ Y.length+c) (drop : Y.sum + 2*(Y.length+c) + d < n) :
        grundy r (board Y c d) = grundy (r+2) (board Y (c+2) d) := by
      by_cases active : r < Y.length+c+d
      · exact ih _ drop valid length cap active (by omega) (by omega) rfl
      rw [grundy_at_terminal (by rw [board_positive]; omega : positiveCount (board Y c d) ≤ r),
          grundy_at_terminal (by rw [board_positive]; omega)]
    have one : r < positiveCount (board X m u) := by rw [board_positive]; omega
    have two : r+2 < positiveCount (board X (m+2) u) := by rw [board_positive]; omega
    rw [grundy_at_live one,grundy_at_live two]
    congr 1
    ext v
    rw [board_menu X _ _ _ _ ok,board_menu X _ _ _ _ ok]
    refine or_congr (and_congr_right fun hu => ?_) (or_congr ?_ ?_)
    · rw [child X m (u-1) ok len area (by omega) (by omega) (by omega)]
    · rw [and_iff_right hm,and_iff_right (show 0<m+2 by omega),
          child X (m-1) u ok len area (by omega) (by omega) (by omega),
          child X (m-1) (u+1) ok len area (by omega) (by omega) (by omega),
          show m+2-1=m-1+2 by omega]
    · refine exists_congr fun i => and_congr_right fun hi =>
        exists_congr fun b => and_congr_right fun lt => ?_
      have ihigh : 0 < i := ok i hi
      have le := (List.perm_cons_erase hi).length_eq
      have se := (List.perm_cons_erase hi).sum_eq
      simp only [List.length_cons, List.sum_cons] at le se
      have valid : Valid (X.erase i) := fun j hj => ok j (List.mem_of_mem_erase hj)
      by_cases little : b ≤ 2
      · rw [ite_eq_left little]
        have shift : (if b=2 then m+2+1 else m+2) = (if b=2 then m+1 else m) + 2 := by
          split <;> omega
        rw [shift,child (X.erase i) (if b=2 then m+1 else m) (if b=1 then u+1 else u)
          valid (by omega) (by omega) (by split_ifs <;> omega) (by split <;> omega)
          (by split_ifs <;> omega)]
      · rw [ite_eq_right little, ite_eq_right (show b≠2 by omega), ite_eq_right (show b≠1 by omega),
          ite_eq_right (show b≠2 by omega)]
        have large : Valid ((b-2)::X.erase i) := by
          intro j mem
          rcases List.mem_cons.mp mem with rfl | mem
          · omega
          exact valid _ mem
        rw [child ((b-2)::X.erase i) m u large
          (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons,List.sum_cons]; omega)
          (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons,List.sum_cons]; omega)]

#print axioms lift_fringe

end GalesNim.Threshold.Dam
