module
public import GalesNimThresholdBoundaryValue

@[expose] public section
namespace GalesNim.Threshold.Boundary
open Finset

/-- The SG recursion with the same nimber at every stopped board. -/
def g (c r : Nat) (xs : List Nat) : Nat :=
  (value r (fun _ => some c) xs).getD 0

theorem value_g (c r : Nat) (xs : List Nat) :
    value r (fun _ => some c) xs = some (g c r xs) := by
  unfold g
  by_cases stop : positiveCount xs ≤ r
  · rw [value_stop _ stop]; rfl
  rw [value_live _ (Nat.lt_of_not_ge stop)]; rfl

def gOptions (c r : Nat) (xs : List Nat) : Finset Nat :=
  values r (fun _ => some c) xs

theorem g_at_terminal (c : Nat) {r : Nat} {xs : List Nat} (stop : positiveCount xs ≤ r) :
    g c r xs = c :=
  Option.some.inj ((value_g c r xs).symm.trans (value_stop _ stop))

theorem g_at_live (c : Nat) {r : Nat} {xs : List Nat} (live : r < positiveCount xs) :
    g c r xs = mex (gOptions c r xs) :=
  Option.some.inj ((value_g c r xs).symm.trans (value_live _ live))

theorem mem_gOptions {c r v : Nat} {xs : List Nat} :
    v ∈ gOptions c r xs ↔ ∃ ys ∈ reductions xs, g c r ys = v := by
  simp only [gOptions, mem_values, value_g, Option.some.injEq]

theorem g_perm (c r : Nat) (xs ys : List Nat) (p : xs.Perm ys) :
    g c r xs = g c r ys := by
  unfold g
  rw [value_perm (B := fun _ => some c) (fun _ => rfl) p]

theorem g_zero_cons (c r : Nat) (xs : List Nat) :
    g c r (0 :: xs) = g c r xs := by
  unfold g
  rw [value_const_zero_cons]

theorem g_distinct_live_child (c : Nat) {r : Nat} {xs ys : List Nat} (live : r < positiveCount xs)
    (step : ys ∈ reductions xs) : g c r xs ≠ g c r ys := by
  rw [g_at_live c live]
  intro h
  exact mex_not_mem _ (mem_gOptions.mpr ⟨ys,step,h.symm⟩)

theorem g_zero (r : Nat) (xs : List Nat) : g 0 r xs = grundy r xs :=
  Option.some.inj ((value_g 0 r xs).symm.trans (value_grundy r xs))

#print axioms value_g
#print axioms g_at_terminal
#print axioms g_at_live
#print axioms mem_gOptions
#print axioms g_perm
#print axioms g_zero_cons
#print axioms g_distinct_live_child
#print axioms g_zero
end GalesNim.Threshold.Boundary
