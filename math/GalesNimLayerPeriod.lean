module

public import Init

@[expose] public section
/-!
A rank bound for a triangular system of mex updates. At one coordinate,
one option is its own value one step ago. The remaining option set is
determined by lower ranks at the new and preceding steps. Time is the
hard-heap count in the application. No assumption about a period of the
system is needed. The application to boards is proved in the article.
-/
namespace GaleLayers

def Mex (s : Nat → Prop) (m : Nat) : Prop := ¬s m ∧ ∀ j, j < m → s j

theorem unique {s : Nat → Prop} {a b : Nat} (ha : Mex s a) (hb : Mex s b) : a = b := by
  rcases Nat.lt_trichotomy a b with l | e | g
  · exact False.elim (ha.1 (hb.2 a l))
  · exact e
  · exact False.elim (hb.1 (ha.2 b g))

theorem first {s : Nat → Prop} (n : Nat) (miss : ¬s n) : ∃ a, Mex s a := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ j, j < n ∧ ¬s j
    · obtain ⟨j,h,m⟩ := earlier
      exact ih j h m
    · refine ⟨n,miss,fun j h => ?_⟩
      exact Classical.byContradiction fun m => earlier ⟨j,h,m⟩

def bounded (s : Nat → Prop) := ∃ n, ∀ j, n ≤ j → ¬s j

def add (s : Nat → Prop) (v i : Nat) : Prop := s i ∨ i=v

theorem omissions {s : Nat → Prop} (h : bounded s) :
    ∃ a b, a < b ∧ Mex s a ∧ Mex (add s a) b := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨a,ha⟩ := first n (hn n (Nat.le_refl _))
  have miss : ¬add s a (n+a+1) := by
    rintro (u|u)
    · exact hn _ (by omega) u
    · omega
  obtain ⟨b,hb⟩ := first _ miss
  refine ⟨a,b,?_,ha,hb⟩
  by_cases lt : b<a
  · exact False.elim (hb.1 (Or.inl (ha.2 b lt)))
  have ne : b≠a := fun e => hb.1 (Or.inr e)
  omega

def response (a b x : Nat) := if x=a then b else a

theorem step {s : Nat → Prop} {a b x y : Nat} (ha : Mex s a) (hb : Mex (add s a) b)
    (hy : Mex (add s x) y) : y = response a b x := by
  unfold response
  split
  · subst x
    exact unique hy hb
  · rename_i ne
    exact unique hy ⟨fun h => h.elim ha.1 (fun e => ne e.symm), fun j l => Or.inl (ha.2 j l)⟩

theorem five {a b c d x : Nat} (ab : a<b) (cd : c<d) :
    let f := response a b
    let g := response c d
    f (g (f (g (f x)))) = f (g (f x)) := by
  simp only [response]
  repeat' first | omega | split

theorem alternating {s t : Nat → Prop} {x u v w y z : Nat}
    (hs : bounded s) (ht : bounded t)
    (a : Mex (add s x) u) (b : Mex (add t u) v) (c : Mex (add s v) w)
    (d : Mex (add t w) y) (e : Mex (add s y) z) : w=z := by
  obtain ⟨p,q,pq,hp,hq⟩ := omissions hs
  obtain ⟨i,j,ij,hi,hj⟩ := omissions ht
  rw [step hp hq e, step hi hj d, step hp hq c, step hi hj b, step hp hq a]
  exact (five pq ij).symm

variable {ι : Type} {k T : Nat} {rank : ι → Nat}
    {G : Nat → ι → Nat} {S : Nat → ι → Nat → Prop}

/-- All assumptions apply solely on the finite rectangular band. -/
structure Sweep (k T : Nat) (rank : ι → Nat) (G : Nat → ι → Nat)
    (S : Nat → ι → Nat → Prop) : Prop where
  pos : ∀ x, 0 < rank x
  finite : ∀ i, k ≤ i → i+1 ≤ T → ∀ x, bounded (S (i+1) x)
  rule : ∀ i, k ≤ i → i+1 ≤ T → ∀ x, Mex (add (S (i+1) x) (G i x)) (G (i+1) x)
  lower : ∀ i, k ≤ i → i+3 ≤ T → ∀ x,
    (∀ y, rank y < rank x → G i y = G (i+2) y ∧ G (i+1) y = G (i+3) y) →
    S (i+1) x = S (i+3) x

theorem periodic (a : Sweep k T rank G S) (n : Nat) :
    ∀ x, rank x ≤ n → ∀ h, k+3*n ≤ h → h+2 ≤ T → G h x = G (h+2) x := by
  induction n with
  | zero =>
    intro x hx
    have := a.pos x
    omega
  | succ n ih =>
    intro x hx h lo hi
    let i := h-3
    have base : k+3*n ≤ i := by omega
    have shift : ∀ j, i ≤ j → j ≤ i+2 → S (j+1) x = S (j+3) x := by
      intro j l r
      apply a.lower j (by omega) (by omega)
      intro y hy
      exact ⟨ih y (by omega) j (by omega) (by omega),
             ih y (by omega) (j+1) (by omega) (by omega)⟩
    have s13 := shift i (by omega) (by omega)
    have s24 := shift (i+1) (by omega) (by omega)
    have s35 := shift (i+2) (by omega) (by omega)
    have s3 := a.rule (i+2) (by omega) (by omega) x
    have s4 := a.rule (i+3) (by omega) (by omega) x
    have s5 := a.rule (i+4) (by omega) (by omega) x
    change S (i+2) x = S (i+4) x at s24
    change S (i+3) x = S (i+5) x at s35
    rw [← s13] at s3
    rw [← s24] at s4
    rw [← s35, ← s13] at s5
    have eq := alternating (a.finite i (by omega) (by omega) x)
      (a.finite (i+1) (by omega) (by omega) x)
      (a.rule i (by omega) (by omega) x) (a.rule (i+1) (by omega) (by omega) x)
      s3 s4 s5
    rwa [show h=i+3 by omega]

/-- Reaching an equal rectangle exactly two layers back permits even advances
up to the end of the common update range. -/
theorem jump {α : Type} {F : α → α} {v : Nat → α} {h limit : Nat}
    (rule : ∀ i, h ≤ i → i < limit → v (i+1) = F (v i))
    (seen : v h = v (h+2)) (t : Nat) (le : h+2*t ≤ limit) :
    v (h+2*t) = v h := by
  induction t with
  | zero => simp
  | succ t ih =>
    have lt : h+2*t+1 < limit := by omega
    have a := rule (h+2*t) (by omega) (by omega)
    have b := rule (h+2*t+1) (by omega) lt
    rw [show h+2*(t+1)=h+2*t+1+1 by omega, b, a, ih (by omega)]
    rw [← rule h (by omega) (by omega), ← rule (h+1) (by omega) (by omega)]
    exact seen.symm

#print axioms unique
#print axioms first
#print axioms omissions
#print axioms step
#print axioms five
#print axioms jump
#print axioms alternating
#print axioms periodic

/-- In the heap recurrence every lagged lower-rank dependency is also
available in the same row, or costs at least two ranks. -/
structure Paired (k T : Nat) (rank : ι → Nat) (G : Nat → ι → Nat)
    (S : Nat → ι → Nat → Prop) where
  pos : ∀ x, 0 < rank x
  rule : ∀ h, k < h → h ≤ T → ∀ x, Mex (add (S h x) (G (h-1) x)) (G h x)
  fixed : ι → Nat → Prop
  now : ι → ι → Prop
  lag : ι → ι → Prop
  low : ∀ x y, now x y → rank y < rank x
  paired : ∀ x y, lag x y → now x y ∨ rank y + 2 ≤ rank x
  side : ∀ h, k < h → h ≤ T → ∀ x v, S h x v ↔
    fixed x v ∨ (∃ y, now x y ∧ G h y = v) ∨ (∃ y, lag x y ∧ G (h-1) y = v)

/-- At a discrepancy the smaller value forces a still smaller discrepancy
one row earlier, assuming only stability of the indicated lower targets. -/
theorem retreat (a : Paired k T rank G S) {h v : Nat} {x : ι}
    (lo : k < h) (hi : h+2 ≤ T)
    (base : h=k+1 → rank x=1)
    (diff : G h x ≠ G (h+2) x) (val : min (G h x) (G (h+2) x) = v)
    (lower : ∀ y, rank y < rank x → ∀ j, j ≤ h → h ≤ j+1 ∨
      (h ≤ j+2 ∧ rank y + 2 ≤ rank x) → (G j y = v ↔ G (j+2) y = v)) :
    G (h-1) x = v ∧ G (h+1) x < v ∧ v < G h x := by
  have l := a.rule h lo (by omega) x
  have m := a.rule (h+1) (by omega) (by omega) x
  have r := a.rule (h+2) (by omega) hi x
  rw [show h+1-1=h by omega] at m
  rw [show h+2-1=h+1 by omega] at r
  have ne : G (h+1) x ≠ v := by
    have p : G (h+1) x ≠ G h x := fun e => m.1 (Or.inr e)
    have q : G (h+2) x ≠ G (h+1) x := fun e => r.1 (Or.inr e)
    omega
  have stable : S h x v ↔ S (h+2) x v := by
    rw [a.side h lo (by omega), a.side (h+2) (by omega) hi]
    apply or_congr Iff.rfl
    apply or_congr
    · apply exists_congr
      intro y
      exact and_congr_right fun e => lower y (a.low x y e) h (by omega) (Or.inl (by omega))
    · apply exists_congr
      intro y
      apply and_congr_right
      intro e
      have lt : rank y < rank x := by
        rcases a.paired x y e with p|p
        · exact a.low x y p
        · omega
      rw [show h+2-1=h-1+2 by omega]
      exact lower y lt (h-1) (by omega) (Or.inl (by omega))
  have high : v < G h x := by
    apply Classical.byContradiction
    intro bad
    have hv : G h x = v := by omega
    have miss : ¬S h x v := fun e => l.1 (Or.inl (hv.symm ▸ e))
    exact (r.2 v (by omega)).elim (fun e => miss (stable.mpr e)) (fun e => ne e.symm)
  have vr : G (h+2) x = v := by omega
  have miss : ¬S h x v := fun e => r.1 (Or.inl (vr.symm ▸ stable.mp e))
  have back : G (h-1) x = v := ((l.2 v high).resolve_left miss).symm
  have avoid (y : ι) (lt : rank y < rank x) : ¬S (h-1) x v := by
    have p := a.pos y
    have early := a.rule (h-1) (by omega) (by omega) x
    rw [back] at early
    exact fun e => early.1 (Or.inl e)
  have no : ¬S (h+1) x v := by
    intro e
    rcases (a.side (h+1) (by omega) (by omega) x v).mp e with f | ⟨y,u,yv⟩ | ⟨y,u,yv⟩
    · exact miss ((a.side h lo (by omega) x v).mpr (.inl f))
    · have lt := a.low x y u
      have p := a.pos y
      apply avoid y lt
      apply (a.side (h-1) (by omega) (by omega) x v).mpr
      rw [show h+1=h-1+2 by omega] at yv
      exact .inr (.inl ⟨y,u,(lower y lt (h-1) (by omega) (Or.inl (by omega))).mpr yv⟩)
    · rw [show h+1-1=h by omega] at yv
      rcases a.paired x y u with z|z
      · exact miss ((a.side h lo (by omega) x v).mpr (.inr (.inl ⟨y,z,yv⟩)))
      · have p := a.pos y
        apply avoid y (by omega)
        apply (a.side (h-1) (by omega) (by omega) x v).mpr
        refine .inr (.inr ⟨y,u,?_⟩)
        apply (lower y (by omega) (h-1-1) (by omega) (Or.inr ⟨by omega,z⟩)).mpr
        rwa [show h-1-1+2=h by omega]
  refine ⟨back,?_,high⟩
  apply Classical.byContradiction
  intro bad
  exact (m.2 v (by omega)).elim no (by omega)

/-- A target-independent onset with coefficient two. -/
theorem doubleRank (a : Paired k T rank G S) (n : Nat) :
    ∀ x, rank x ≤ n → ∀ h, k+2*n ≤ h → h+2 ≤ T → G h x = G (h+2) x := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x hx h lo hi
    have pos := a.pos x
    have cut (i : Nat) (ci : h-1 ≤ i) (di : i ≤ h) (diff : G i x ≠ G (i+2) x) :=
      retreat a (h:=i) (x:=x) (by omega) (by omega)
        (fun e => by have := a.pos x; omega) diff rfl (by
          intro y lt j j1 j2
          have u := a.pos y
          rw [ih (rank y) (by omega) y (Nat.le_refl _) j (by omega) (by omega)])
    apply Classical.byContradiction
    intro d
    obtain ⟨b,c,f⟩ := cut h (by omega) (by omega) d
    have p := cut (h-1) (by omega) (by omega) (by rw [show h-1+2=h+1 by omega]; omega)
    rw [show h-1+1=h by omega,show h-1+2=h+1 by omega] at p
    omega

/-- The surplus coefficient can be reduced to one for bounded target levels. -/
theorem targetRank (a : Paired k T rank G S) (n : Nat) :
    ∀ x v, rank x + v ≤ n → ∀ h, k+n ≤ h → h+2 ≤ T →
      min (G h x) (G (h+2) x) ≤ v → G h x = G (h+2) x := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x v nv h lo hi small
    have pos := a.pos x
    apply Classical.byContradiction
    intro d
    let m := min (G h x) (G (h+2) x)
    have mv : m ≤ v := small
    have cut := retreat a (h:=h) (x:=x) (v:=m) (by omega) (by omega)
      (fun e => by omega) d rfl (by
        intro y lt j j1 j2
        by_cases p : min (G j y) (G (j+2) y) ≤ m
        · rw [ih (rank y+m) (by omega) y m (by omega) j (by omega) (by omega) p]
        · omega)
    have p := ih (rank x + G (h+1) x) (by omega) x (G (h+1) x) (by omega)
      (h-1) (by omega) (by omega) (by rw [show h-1+2=h+1 by omega]; omega)
    rw [show h-1+2=h+1 by omega] at p
    omega

#print axioms retreat
#print axioms doubleRank
#print axioms targetRank
end GaleLayers
