module

public import GalesNimThresholdHalfWeight

@[expose] public section
namespace GalesNim.Threshold

/-- A labelled acyclic graph with finite sets of option values.
The target label b denotes the pair {2b,2b+1}. -/
structure PairRegion (α : Type*) where
  edge : α → α → Prop
  rank : α → Nat
  value : α → Nat
  menu : α → Finset Nat
  label : α → Nat
  good : α → Prop
  down : ∀ {x y}, edge x y → rank y < rank x
  rule : ∀ x, value x = mex (menu x)
  options : ∀ x v, v ∈ menu x ↔ ∃ y, edge x y ∧ value y = v
  /-- Off-label options remain in the controlled region. -/
  retain : ∀ {x y}, good x → edge x y → label y ≠ label x → good y
  /-- Each lower label has two comparable options. -/
  cover : ∀ {x}, good x → ∀ k < label x, ∃ y z,
    edge x y ∧ edge x z ∧ label y = k ∧ label z = k ∧ (edge y z ∨ edge z y)
  /-- Same-label options are equivalent or have a common, controlled successor.
  The same-label options themselves need not be controlled. -/
  meet : ∀ {x y z}, good x → edge x y → edge x z →
    label y = label x → label z = label x → value y = value z ∨
      ∃ w, edge y w ∧ edge z w ∧ good w ∧ label w = label x

namespace PairRegion
variable {α : Type*} (P : PairRegion α) {x y : α}

theorem separate (e : P.edge x y) : P.value x ≠ P.value y := by
  intro h
  exact mex_not_mem (P.menu x) ((P.options _ _).mpr ⟨y,e,h.symm.trans (P.rule x)⟩)

/-- The three local graph conditions determine all but one bit of the value. -/
theorem high (x : α) (h : P.good x) : P.value x / 2 = P.label x := by
  suffices e : mex (P.menu x) / 2 = (2*P.label x)/2 by
    rw [P.rule x]
    omega
  rw [mex_pair_iff]
  constructor
  · intro v hv
    have lt : v/2<P.label x := by omega
    obtain ⟨y,z,l,r,ly,lz,link⟩ := P.cover h _ lt
    have hy := high y (P.retain h l (by omega))
    have hz := high z (P.retain h r (by omega))
    refine ⟨P.value y,(P.options _ _).mpr ⟨y,l,rfl⟩,P.value z,
      (P.options _ _).mpr ⟨z,r,rfl⟩,hy.trans ly,hz.trans lz,?_⟩
    exact link.elim (fun e=>P.separate e) (fun e=>(P.separate e).symm)
  · intro v hv t ht lv lt
    obtain ⟨y,l,rfl⟩ := (P.options _ _).mp hv
    obtain ⟨z,r,rfl⟩ := (P.options _ _).mp ht
    have ly : P.label y=P.label x := by
      by_contra ne
      have := high y (P.retain h l ne)
      omega
    have lz : P.label z=P.label x := by
      by_contra ne
      have := high z (P.retain h r ne)
      omega
    rcases P.meet h l r ly lz with eq|⟨w,le,re,ok,lab⟩
    · exact eq
    have hw := high w ok
    have nl := P.separate le
    have nr := P.separate re
    omega
termination_by P.rank x
decreasing_by
  all_goals first | exact P.down (by assumption) | exact (P.down le).trans (P.down l)

end PairRegion

#print axioms PairRegion.high
end GalesNim.Threshold
