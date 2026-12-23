module

public import GalesNimThresholdGame

@[expose] public section
namespace GalesNim.Threshold

theorem positiveCount_perm {xs ys : List Nat} (p : xs.Perm ys) :
    positiveCount xs = positiveCount ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [positiveCount, ih]
  | swap => simp only [positiveCount]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem reductions_perm {xs ys : List Nat} (p : xs.Perm ys) :
    ∀ u ∈ reductions xs, ∃ v ∈ reductions ys, u.Perm v := by
  induction p with
  | nil => simp [reductions]
  | @cons x xs ys p ih =>
    intro u h
    simp only [reductions, List.mem_append, List.mem_map, List.mem_range] at h ⊢
    rcases h with ⟨z, lt, rfl⟩ | ⟨z, move, rfl⟩
    · exact ⟨z :: ys, Or.inl ⟨z, lt, rfl⟩, .cons _ p⟩
    · obtain ⟨v, next, perm⟩ := ih z move
      exact ⟨x :: v, Or.inr ⟨v, next, rfl⟩, .cons _ perm⟩
  | swap x y xs =>
    intro u h
    simp only [reductions, List.mem_append, List.mem_map, List.mem_range] at h ⊢
    rcases h with ⟨z, lt, rfl⟩ | ⟨_, ⟨z, lt, rfl⟩ | ⟨z, move, rfl⟩, rfl⟩
    · exact ⟨x :: z :: xs, Or.inr ⟨_, Or.inl ⟨z, lt, rfl⟩, rfl⟩, .swap _ _ _⟩
    · exact ⟨z :: y :: xs, Or.inl ⟨z, lt, rfl⟩, .swap _ _ _⟩
    · exact ⟨x :: y :: z, Or.inr ⟨_, Or.inr ⟨z, move, rfl⟩, rfl⟩, .swap _ _ _⟩
  | trans _ _ ih₁ ih₂ =>
    intro u h
    obtain ⟨v, move, p⟩ := ih₁ u h
    obtain ⟨w, step, q⟩ := ih₂ v move
    exact ⟨w, step, p.trans q⟩

theorem grundy_perm (r : Nat) (xs ys : List Nat) (p : xs.Perm ys) :
    grundy r xs = grundy r ys := by
  have count := positiveCount_perm p
  by_cases stop : positiveCount xs ≤ r
  · rw [grundy_at_terminal stop, grundy_at_terminal (count ▸ stop)]
  rw [grundy_at_live (by omega), grundy_at_live (by omega : r < positiveCount ys)]
  congr 1
  ext n
  simp only [mem_optionValues]
  constructor
  · rintro ⟨u, move, rfl⟩
    obtain ⟨v, next, perm⟩ := reductions_perm p u move
    exact ⟨v, next, (grundy_perm r u v perm).symm⟩
  · rintro ⟨v, move, rfl⟩
    obtain ⟨u, next, perm⟩ := reductions_perm p.symm v move
    exact ⟨u, next, grundy_perm r u v perm.symm⟩
termination_by xs.sum
decreasing_by all_goals exact reductions_sum_lt ‹_›

theorem grundy_zero_cons (r : Nat) (xs : List Nat) :
    grundy r (0 :: xs) = grundy r xs := by
  have count : positiveCount (0 :: xs) = positiveCount xs := by simp [positiveCount]
  by_cases stop : positiveCount xs ≤ r
  · rw [grundy_at_terminal stop, grundy_at_terminal (count.symm ▸ stop)]
  rw [grundy_at_live (by omega : r < positiveCount (0 :: xs)), grundy_at_live (by omega)]
  congr 1
  ext n
  simp only [mem_optionValues, reductions, List.range_zero, List.map_nil, List.nil_append,
    List.mem_map]
  constructor
  · rintro ⟨_, ⟨u, move, rfl⟩, h⟩
    exact ⟨u, move, (grundy_zero_cons r u).symm.trans h⟩
  · rintro ⟨u, move, h⟩
    exact ⟨0 :: u, ⟨u, move, rfl⟩, (grundy_zero_cons r u).trans h⟩
termination_by xs.sum
decreasing_by all_goals exact reductions_sum_lt ‹_›

/-- Bring a specified heap to the front. Occurrences of equal heap sizes
still correspond to distinct choices of the prefix. -/
theorem grundy_at_heap (r x : Nat) (left right : List Nat) :
    grundy r (left ++ x :: right) = grundy r (x :: (left ++ right)) :=
  grundy_perm r _ _ List.perm_middle

theorem winning_move_iff {r x y : Nat} {left right : List Nat}
    (live : r < positiveCount (left ++ x :: right)) :
    (y < x ∧ grundy r (left ++ y :: right) = 0) ↔
      y < x ∧ y = grundy r (left ++ right) := by
  have front : r < positiveCount (x :: (left ++ right)) := by
    rwa [←positiveCount_perm (List.perm_middle (a := x) (l₁ := left) (l₂ := right))]
  rw [grundy_at_heap]
  exact winning_head_iff front

#print axioms grundy_perm
#print axioms grundy_zero_cons
#print axioms winning_move_iff

end GalesNim.Threshold
