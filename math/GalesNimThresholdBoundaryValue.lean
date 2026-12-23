module
public import GalesNimThresholdSymmetry

@[expose] public section
namespace GalesNim.Threshold.Boundary

/-- A boundary condition supplies optional values at stopped boards;
    an absent value contributes no option to a live board. -/
def value (r : Nat) (B : List Nat → Option Nat) (xs : List Nat) : Option Nat :=
  if positiveCount xs ≤ r then B xs
  else some (mex (((reductions xs).attach.filterMap fun ⟨ys, _⟩ => value r B ys).toFinset))
termination_by xs.sum
decreasing_by exact reductions_sum_lt ‹_›

def values (r : Nat) (B : List Nat → Option Nat) (xs : List Nat) : Finset Nat :=
  ((reductions xs).filterMap (value r B)).toFinset

theorem value_live {r : Nat} {xs : List Nat} (B : List Nat → Option Nat)
    (live : r < positiveCount xs) : value r B xs = some (mex (values r B xs)) := by
  rw [value, ite_eq_right (Nat.not_le_of_gt live)]
  simp [values]

theorem value_stop {r : Nat} {xs : List Nat} (B : List Nat → Option Nat)
    (stop : positiveCount xs ≤ r) : value r B xs = B xs := by
  rw [value, ite_eq_left stop]

theorem mem_values {r : Nat} {B : List Nat → Option Nat} {xs : List Nat} {v : Nat} :
    v ∈ values r B xs ↔ ∃ ys ∈ reductions xs, value r B ys = some v := by
  simp [values, List.mem_filterMap]

/-- A permutation-invariant boundary condition induces permutation-invariant values. -/
theorem value_perm {r : Nat} {B : List Nat → Option Nat} {xs ys : List Nat}
    (symm : ∀ {xs ys : List Nat}, xs.Perm ys → B xs = B ys)
    (perm : xs.Perm ys) : value r B xs = value r B ys := by
  have count := positiveCount_perm perm
  by_cases stop : positiveCount xs ≤ r
  · rw [value_stop B stop, value_stop B (count ▸ stop), symm perm]
  rw [value_live B (by omega : r < positiveCount xs),
    value_live B (by omega : r < positiveCount ys)]
  apply congrArg some
  apply congrArg mex
  ext v
  simp only [mem_values]
  constructor
  · rintro ⟨u, move, hu⟩
    obtain ⟨w, next, movePerm⟩ := reductions_perm perm u move
    exact ⟨w, next, (value_perm symm movePerm).symm.trans hu⟩
  · rintro ⟨w, move, hw⟩
    obtain ⟨u, next, movePerm⟩ := reductions_perm perm.symm w move
    exact ⟨u, next, (value_perm symm movePerm.symm).trans hw⟩
termination_by xs.sum
decreasing_by all_goals exact reductions_sum_lt ‹_›

theorem value_const_zero_cons (c : Option Nat) (r : Nat) (xs : List Nat) :
    value r (fun _ => c) (0 :: xs) = value r (fun _ => c) xs := by
  let B : List Nat → Option Nat := fun _ => c
  change value r B (0 :: xs) = value r B xs
  have count : positiveCount (0 :: xs) = positiveCount xs := by simp [positiveCount]
  by_cases stop : positiveCount xs ≤ r
  · rw [value_stop B (count.symm ▸ stop), value_stop B stop]
  rw [value_live B (by omega : r < positiveCount (0 :: xs)), value_live B (by omega)]
  apply congrArg some
  apply congrArg mex
  ext v
  simp only [mem_values, reductions, List.range_zero, List.map_nil, List.nil_append, List.mem_map]
  constructor
  · rintro ⟨_, ⟨ys, move, rfl⟩, h⟩
    exact ⟨ys, move, (value_const_zero_cons c r ys).symm.trans h⟩
  · rintro ⟨ys, move, h⟩
    exact ⟨0 :: ys, ⟨ys, move, rfl⟩, (value_const_zero_cons c r ys).trans h⟩
termination_by xs.sum
decreasing_by all_goals exact reductions_sum_lt ‹_›

theorem value_zero_cons (r : Nat) (xs : List Nat) :
    value r (fun _ => none) (0 :: xs) = value r (fun _ => none) xs :=
  value_const_zero_cons none r xs

/-- The identically zero boundary gives the ordinary threshold game. -/
theorem value_grundy (r : Nat) (xs : List Nat) :
    value r (fun _ => some 0) xs = some (grundy r xs) := by
  let B : List Nat → Option Nat := fun _ => some 0
  change value r B xs = some (grundy r xs)
  by_cases stop : positiveCount xs ≤ r
  · rw [value_stop B stop, grundy_at_terminal stop]
  have live : r < positiveCount xs := Nat.lt_of_not_ge stop
  rw [value_live B live, grundy_at_live live]
  apply congrArg some
  apply congrArg mex
  ext v
  simp only [mem_values, mem_optionValues]
  constructor
  · rintro ⟨ys, move, h⟩
    have known : value r B ys = some (grundy r ys) := value_grundy r ys
    exact ⟨ys, move, Option.some.inj (known.symm.trans h)⟩
  · rintro ⟨ys, move, h⟩
    exact ⟨ys, move, (value_grundy r ys).trans (congrArg some h)⟩
termination_by xs.sum
decreasing_by all_goals exact reductions_sum_lt ‹_›

#print axioms value
#print axioms value_live
#print axioms value_stop
#print axioms mem_values
#print axioms value_perm
#print axioms value_const_zero_cons
#print axioms value_zero_cons
#print axioms value_grundy

end GalesNim.Threshold.Boundary
