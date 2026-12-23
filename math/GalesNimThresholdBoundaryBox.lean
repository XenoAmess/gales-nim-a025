module
public import GalesNimThresholdBoundaryClass
public import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Sort

@[expose] public section
namespace GalesNim.Threshold.Boundary

/-- Positive, nondecreasing vectors bounded by `b` in each coordinate. -/
def Box (b xs : List Nat) : Prop :=
  xs.Pairwise (·≤·) ∧ (∀ x∈xs, 0<x) ∧ List.Forall₂ (·≤·) xs b

/-- Enumerate prefixes in increasing order, taking their lower bound from the previous entry. -/
def boxesFrom (lo : Nat) : List Nat → List (List Nat)
  | [] => [[]]
  | top :: rest =>
    (List.range (top+1-lo)).flatMap fun i =>
      (boxesFrom (lo+i) rest).map (List.cons (lo+i))

def boxes (b : List Nat) : List (List Nat) := boxesFrom 1 b

private theorem mem_boxesFrom {lo : Nat} {b xs : List Nat} :
    xs ∈ boxesFrom lo b ↔
      xs.Pairwise (·≤·) ∧ (∀ x∈xs, lo≤x) ∧ List.Forall₂ (·≤·) xs b := by
  induction b generalizing lo xs with
  | nil => cases xs <;> simp [boxesFrom]
  | cons top tail ih =>
    cases xs with
    | nil => simp [boxesFrom]
    | cons x xs =>
      simp only [boxesFrom, List.mem_flatMap, List.mem_range, List.mem_map,
        List.cons.injEq, List.pairwise_cons, List.forall₂_cons]
      constructor
      · rintro ⟨i, hi, rest, inside, rfl, rfl⟩
        obtain ⟨order, above, bounded⟩ := ih.mp inside
        refine ⟨⟨above, order⟩, ?_, by omega, bounded⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | later
        · omega
        · have := above y later
          omega
      · rintro ⟨⟨above, order⟩, lower, boundedHead, boundedTail⟩
        have head := lower x List.mem_cons_self
        refine ⟨x-lo, by omega, xs, ih.mpr ⟨order, ?_, boundedTail⟩, by omega, rfl⟩
        intro y hy
        have := above y hy
        omega

theorem mem_boxes {b xs : List Nat} : xs ∈ boxes b ↔ Box b xs := by
  simpa only [boxes, Box, Nat.succ_le_iff] using (mem_boxesFrom (lo := 1) (b := b) (xs := xs))

private theorem reduction_le {xs ys : List Nat} (step : ys∈reductions xs) :
    List.Forall₂ (·≤·) ys xs := by
  induction xs generalizing ys with
  | nil => simp [reductions] at step
  | cons x xs ih =>
    simp only [reductions, List.mem_append, List.mem_map, List.mem_range] at step
    rcases step with ⟨y, small, rfl⟩ | ⟨zs, next, rfl⟩
    · exact .cons small.le (List.forall₂_refl xs)
    · exact .cons (Nat.le_refl x) (ih next)

private theorem insert_le {ys xs : List Nat} (bound : List.Forall₂ (·≤·) ys xs)
    {y x : Nat} (head : y≤x) (sorted : (x::xs).Pairwise (·≤·)) :
    List.Forall₂ (·≤·) (ys.orderedInsert (·≤·) y) (x::xs) := by
  induction bound generalizing x with
  | nil =>
    rw [List.orderedInsert_nil]
    exact .cons head .nil
  | @cons y' x' ys xs pair tail ih =>
    by_cases before : y≤y'
    · rw [List.orderedInsert_cons_of_le _ _ before]
      exact .cons head (.cons pair tail)
    · rw [List.orderedInsert_of_not_le _ _ before]
      have rest := List.pairwise_cons.mp sorted
      exact .cons (by omega) (ih (head.trans (rest.1 x' List.mem_cons_self)) rest.2)

private theorem sorted_le {ys xs : List Nat} (bound : List.Forall₂ (·≤·) ys xs)
    (sorted : xs.Pairwise (·≤·)) : List.Forall₂ (·≤·) (ys.insertionSort (·≤·)) xs := by
  induction bound with
  | nil =>
    rw [List.insertionSort_nil]
    exact .nil
  | @cons y x ys xs head _ ih =>
    rw [List.insertionSort_cons]
    exact insert_le (ih (List.pairwise_cons.mp sorted).2) head sorted

private theorem bounds_trans {xs ys zs : List Nat} (first : List.Forall₂ (·≤·) xs ys)
    (second : List.Forall₂ (·≤·) ys zs) : List.Forall₂ (·≤·) xs zs := by
  induction first generalizing zs with
  | nil =>
    cases second
    exact .nil
  | cons head tail ih =>
    cases second with
    | cons next tail' => exact .cons (head.trans next) (ih tail')

/-- A move preserving positivity has a sorted representative in the original box. -/
theorem Box.shrink {b xs ys : List Nat} (h : Box b xs) (step : ys∈reductions xs)
    (pos : ∀ y∈ys, 0<y) : ∃ zs, Box b zs ∧ ys.Perm zs := by
  let zs := ys.insertionSort (·≤·)
  have perm : zs.Perm ys := List.perm_insertionSort (·≤·) ys
  refine ⟨zs, ⟨List.pairwise_insertionSort (·≤·) ys, ?_,
    bounds_trans (sorted_le (reduction_le step) h.1) h.2.2⟩, perm.symm⟩
  exact fun z hz => pos z (perm.mem_iff.mp hz)

#print axioms mem_boxes
#print axioms Box.shrink
end GalesNim.Threshold.Boundary
