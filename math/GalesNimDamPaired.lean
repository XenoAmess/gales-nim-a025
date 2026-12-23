module
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import GalesNimDamMenu

@[expose] public section
namespace GalesNim.Threshold.Dam

/-- One type works for every rectangle with at most k large heaps. It need
not be finite: the rank proofs only inspect descendants of a given label. -/
structure Label (k : Nat) where
  X : List Nat
  q : Nat
  valid : Valid X
  fits : X.length ≤ k
  live : 0 < q

namespace Label
variable {k : Nat}

def rank (x : Label k) := x.X.sum + x.q
def read (r h : Nat) (x : Label k) := G r h x.X x.q

def down (x : Label k) (a : 1 < x.q) : Label k :=
  ⟨x.X, x.q-1, x.valid, x.fits, by omega⟩

def remove (x : Label k) {i : Nat} (m : i ∈ x.X) : Label k :=
  ⟨x.X.erase i, x.q, fun y hy => x.valid y (List.mem_of_mem_erase hy),
    by rw [List.length_erase_of_mem m]; have := x.fits; omega, x.live⟩

def shrink (x : Label k) {i : Nat} (m : i ∈ x.X) (b : Nat) (p : 0 < b) : Label k :=
  ⟨b :: x.X.erase i, x.q, by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|h
    · exact p
    · exact x.valid a (List.mem_of_mem_erase h),
    by rw [List.length_cons,List.length_erase_of_mem m]
       have := x.fits
       have : 0 < x.X.length := List.length_pos_of_mem m
       omega, x.live⟩

def now (x y : Label k) : Prop :=
  (∃ h, y = x.down h) ∨
  (∃ i, ∃ m : i ∈ x.X, y = x.remove m) ∨
  (∃ i, ∃ m : i ∈ x.X, ∃ b, ∃ p : 0 < b, b < i ∧ y = x.shrink m b p)
def lag (x y : Label k) : Prop :=
  (∃ h, y = x.down h) ∨
  (∃ i, ∃ m : i ∈ x.X, y = x.remove m) ∨
  (∃ i, ∃ m : i ∈ x.X, ∃ h, y = (x.remove m).down h)
def fixed (x : Label k) (v : Nat) := x.q = 1 ∧ v = 0

def side (r h : Nat) (x : Label k) (v : Nat) :=
  fixed x v ∨ (∃ y, now x y ∧ read r h y = v) ∨
    ∃ y, lag x y ∧ read r (h-1) y = v

theorem low (x y : Label k) (hy : now x y) : rank y < rank x := by
  rcases hy with ⟨h,rfl⟩ | ⟨i,m,rfl⟩ | ⟨i,m,b,p,l,rfl⟩
  · simp only [rank,down]; omega
  · have := (List.perm_cons_erase m).sum_eq
    have := x.valid i m
    simp only [rank,remove,List.sum_cons] at *
    omega
  · have := (List.perm_cons_erase m).sum_eq
    simp only [rank,shrink,List.sum_cons] at *
    omega

theorem pair (x y : Label k) (hy : lag x y) : now x y ∨ rank y + 2 ≤ rank x := by
  rcases hy with a | a | ⟨i,m,h,rfl⟩
  · exact .inl (.inl a)
  · exact .inl (.inr (.inl a))
  · right
    have := (List.perm_cons_erase m).sum_eq
    have := x.valid i m
    change 1 < x.q at h
    simp only [rank,remove,down,List.sum_cons] at *
    omega

theorem terminal {r h : Nat} (x : Label k) (hk : k ≤ h) (hr : h ≤ r) :
    G r h x.X 0 = 0 := by
  apply grundy_at_terminal
  rw [board_positive]
  have := x.fits
  omega

theorem menu {r h : Nat} (x : Label k) (hk : k < h) (hr : h ≤ r) (v : Nat) :
    v ∈ optionValues r (board x.X (h-x.X.length) (r+x.q-h)) ↔
      GaleLayers.add (side r h x) (read r (h-1) x) v := by
  have L := x.fits
  have Q := x.live
  have one : 0 < r+x.q-h := by omega
  have two : 0 < h-x.X.length := by omega
  have del (y : Label k) {t : Nat} (lo : k ≤ t) (hi : t ≤ r) :
      G r t y.X (y.q-1) = grundy r (board y.X (t-y.X.length) (r+y.q-t-1)) := by
    rw [G,show r+(y.q-1)-t=r+y.q-t-1 by have := y.live; omega]
  have twoDrop : G r (h-1) x.X (x.q-1) =
      grundy r (board x.X (h-x.X.length-1) (r+x.q-h)) := by
    rw [G,show h-1-x.X.length=h-x.X.length-1 by omega,
      show r+(x.q-1)-(h-1)=r+x.q-h by omega]
  have self : read r (h-1) x =
      grundy r (board x.X (h-x.X.length-1) (r+x.q-h+1)) := by
    rw [read,G,show h-1-x.X.length=h-x.X.length-1 by omega,
      show r+x.q-(h-1)=r+x.q-h+1 by omega]
  have big {i : Nat} (m : i ∈ x.X) :
      G r (h-1) (x.X.erase i) (x.q-1) =
        grundy r (board (x.X.erase i) (h-x.X.length) (r+x.q-h)) ∧
      read r (h-1) (x.remove m) =
        grundy r (board (x.X.erase i) (h-x.X.length) (r+x.q-h+1)) ∧
      read r h (x.remove m) =
        grundy r (board (x.X.erase i) (h-x.X.length+1) (r+x.q-h)) ∧
      ∀ b (p : 0<b), read r h (x.shrink m b p) =
        grundy r (board (b::x.X.erase i) (h-x.X.length) (r+x.q-h)) := by
    have : 0 < x.X.length := List.length_pos_of_mem m
    simp only [read,G,remove,shrink,List.length_cons,List.length_erase_of_mem m,
      show h-1-(x.X.length-1)=h-x.X.length by omega,
      show r+(x.q-1)-(h-1)=r+x.q-h by omega,
      show r+x.q-(h-1)=r+x.q-h+1 by omega,
      show h-(x.X.length-1)=h-x.X.length+1 by omega,
      show x.X.length-1+1=x.X.length by omega]
    simp
  rw [board_menu _ _ _ _ _ x.valid]
  constructor
  · rintro (⟨_,e⟩|⟨_,e|e⟩|⟨i,m,b,lt,e⟩)
    · rw [←del x (le_of_lt hk) hr] at e
      by_cases pos : 1 < x.q
      · exact .inl (.inr (.inl ⟨x.down pos,.inl ⟨pos,rfl⟩,e.symm⟩))
      · rw [show x.q-1=0 by omega,terminal x (by omega) hr] at e
        exact .inl (.inl ⟨by omega,e⟩)
    · rw [←twoDrop] at e
      by_cases pos : 1 < x.q
      · exact .inl (.inr (.inr ⟨x.down pos,.inl ⟨pos,rfl⟩,e.symm⟩))
      · rw [show x.q-1=0 by omega,terminal x (by omega) (by omega)] at e
        exact .inl (.inl ⟨by omega,e⟩)
    · exact .inr (e.trans self.symm)
    · obtain ⟨b0,b1,b2,b3⟩ := big m
      rcases b with _|_|_|a
      · simp only [show 0 ≤ 2 by decide,ite_true,show (0:Nat)≠2 by decide,
          show (0:Nat)≠1 by decide,ite_false,←b0] at e
        by_cases pos : 1 < x.q
        · exact .inl (.inr (.inr ⟨(x.remove m).down pos,
            .inr (.inr ⟨i,m,pos,rfl⟩),e.symm⟩))
        · have z := terminal (x.remove m) (r:=r) (h:=h-1) (by omega) (by omega)
          rw [show x.q-1=0 by omega] at e
          exact .inl (.inl ⟨by omega,e.trans z⟩)
      · simp at e
        exact .inl (.inr (.inr ⟨x.remove m,.inr (.inl ⟨i,m,rfl⟩),b1.trans e.symm⟩))
      · simp at e
        exact .inl (.inr (.inl ⟨x.remove m,.inr (.inl ⟨i,m,rfl⟩),b2.trans e.symm⟩))
      · have ep := b3 (a+1) (by omega)
        simp at e
        exact .inl (.inr (.inl ⟨x.shrink m (a+1) (by omega),
          .inr (.inr ⟨i,m,a+1,by omega,by omega,rfl⟩),ep.trans e.symm⟩))
  · rintro ((⟨eq,rfl⟩|⟨y,hy,e⟩|⟨y,hy,e⟩)|e)
    · refine .inl ⟨one,?_⟩
      rw [←del x (by omega) hr,show x.q-1=0 by omega,terminal x (by omega) hr]
    · rcases hy with ⟨a,rfl⟩|⟨i,m,rfl⟩|⟨i,m,b,p,l,rfl⟩
      · exact .inl ⟨one,e.symm.trans (del x (by omega) hr)⟩
      · refine .inr (.inr ⟨i,m,2,by have := x.valid i m; omega,?_⟩)
        simpa using e.symm.trans (big m).2.2.1
      · refine .inr (.inr ⟨i,m,b+2,by omega,?_⟩)
        simp only [ite_eq_right (show ¬b+2≤2 by omega), ite_eq_right (show b+2≠2 by omega),
          ite_eq_right (show b+2≠1 by omega),Nat.add_sub_cancel]
        exact e.symm.trans ((big m).2.2.2 b p)
    · rcases hy with ⟨a,rfl⟩|⟨i,m,rfl⟩|⟨i,m,a,rfl⟩
      · exact .inr (.inl ⟨two,.inl (e.symm.trans twoDrop)⟩)
      · refine .inr (.inr ⟨i,m,1,by omega,?_⟩)
        simpa using e.symm.trans (big m).2.1
      · refine .inr (.inr ⟨i,m,0,by omega,?_⟩)
        simpa using e.symm.trans (big m).1
    · exact .inr (.inl ⟨two,.inr (e.trans self)⟩)

def paired (k r : Nat) :
    GaleLayers.Paired k r rank (read (k:=k) r) (side r) where
  pos x := by unfold rank; have := x.live; omega
  rule h hk hr x := by
    have ok : r < positiveCount (board x.X (h-x.X.length) (r+x.q-h)) := by
      rw [board_positive]; have := x.live; have := x.fits; omega
    unfold GaleLayers.Mex
    simp_rw [←menu x hk hr]
    exact mex_eq_iff.mp (grundy_at_live ok).symm
  fixed := fixed
  now := now
  lag := lag
  low := low
  paired := pair
  side _ _ _ _ _ := Iff.rfl

#print axioms menu
#print axioms paired
end Label
end GalesNim.Threshold.Dam
