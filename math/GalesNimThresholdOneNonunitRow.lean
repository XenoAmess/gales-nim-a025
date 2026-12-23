module

public import GalesNimThresholdPairXor

@[expose] public section
namespace GalesNim.Threshold

open Finset

private theorem hard_reduction_unit_prefix {b : Nat} {xs zs : List Nat} :
    (zs ∈ reductions (List.replicate b 1 ++ xs) ∧
      hardMass zs < hardMass (List.replicate b 1 ++ xs)) ↔
    ∃ ys ∈ reductions xs, hardMass ys < hardMass xs ∧ zs = List.replicate b 1 ++ ys := by
  induction b generalizing zs with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, reductions, List.range_one,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.mem_map]
    constructor
    · rintro ⟨rfl | ⟨vs, next, rfl⟩, drop⟩
      · simp [hardMass] at drop
      · obtain ⟨ys, step, small, rfl⟩ := ih.mp ⟨next, by simpa [hardMass] using drop⟩
        exact ⟨ys, step, small, rfl⟩
    · rintro ⟨ys, step, small, rfl⟩
      obtain ⟨hit, drop⟩ := ih.mpr ⟨ys, step, small, rfl⟩
      exact ⟨Or.inr ⟨_, hit, rfl⟩, by simpa [hardMass] using drop⟩

theorem unit_prefix_pair_hard_values {r b a x v : Nat} (ha : 1<a) (hx : 1<x) :
    v ∈ hardValues r (List.replicate b 1 ++ [a,x]) ↔
      (∃ a'<a, grundy r (List.replicate b 1 ++ [a',x])=v) ∨
      (∃ x'<x, grundy r (List.replicate b 1 ++ [a,x'])=v) := by
  rw [mem_hardValues]
  have reductionsPair (ys : List Nat) :
      ys ∈ reductions [a,x] ↔ (∃ a'<a, ys=[a',x]) ∨ (∃ x'<x, ys=[a,x']) := by
    simp only [reductions, List.map_nil, List.append_nil, List.mem_append, List.mem_map, List.mem_range]
    constructor
    · rintro (⟨a', lt, rfl⟩ | ⟨_, ⟨x', lt, rfl⟩, rfl⟩)
      · exact Or.inl ⟨a', lt, rfl⟩
      · exact Or.inr ⟨x', lt, rfl⟩
    · rintro (⟨a', lt, rfl⟩ | ⟨x', lt, rfl⟩)
      · exact Or.inl ⟨a', lt, rfl⟩
      · exact Or.inr ⟨_, ⟨x', lt, rfl⟩, rfl⟩
  constructor
  · rintro ⟨zs, step, drop, eq⟩
    obtain ⟨ys, move, _, rfl⟩ := hard_reduction_unit_prefix.mp ⟨step, drop⟩
    rcases (reductionsPair ys).mp move with ⟨a', lt, rfl⟩ | ⟨x', lt, rfl⟩
    · exact Or.inl ⟨a', lt, eq⟩
    · exact Or.inr ⟨x', lt, eq⟩
  · rintro (⟨a', lt, eq⟩ | ⟨x', lt, eq⟩)
    · obtain ⟨step, drop⟩ := hard_reduction_unit_prefix.mpr
        ⟨[a',x], (reductionsPair _).mpr (Or.inl ⟨a', lt, rfl⟩), by
          simp only [hardMass, ite_eq_left ha, ite_eq_left hx]; split <;> omega, rfl⟩
      exact ⟨_, step, drop, eq⟩
    · obtain ⟨step, drop⟩ := hard_reduction_unit_prefix.mpr
        ⟨[a,x'], (reductionsPair _).mpr (Or.inr ⟨x', lt, rfl⟩), by
          simp only [hardMass, ite_eq_left ha, ite_eq_left hx]; split <;> omega, rfl⟩
      exact ⟨_, step, drop, eq⟩

theorem grundy_ordinary_unit_pair (b a x : Nat) :
    grundy 0 (List.replicate b 1 ++ [a,x]) = (a ^^^ x) ^^^ (b%2) := by
  induction b with
  | zero => simpa using grundy_ordinary_pair a x
  | succ b ih =>
    rw [List.replicate_succ, List.cons_append, grundy_without_cutoff_add_unit,
      ih, flipParity_eq_xor_one, Nat.xor_assoc]
    have turn : (b%2)^^^1 = (b+1)%2 := by
      by_cases even : b%2=0
      · rw [even, Nat.zero_xor, show (b+1)%2=1 by omega]
      · rw [show b%2=1 by omega, Nat.xor_self, show (b+1)%2=0 by omega]
    rw [turn]

private theorem unit_pair_boundary_left (n x : Nat) :
    grundy 1 (List.replicate (n+1) 1 ++ [0,x]) = (0^^^x)^^^(n%2) := by
  have swap : (List.replicate (n+1) 1 ++ [0,x]).Perm (0 :: (List.replicate (n+1) 1 ++ [x])) :=
    List.perm_middle
  rw [grundy_perm 1 _ _ swap, grundy_zero_cons, grundy_pure_unit_row (by omega : 1≤n+1)]
  simp only [Nat.zero_xor, Nat.add_sub_cancel]
  by_cases even : n%2=0
  · rw [even, ite_eq_left rfl, Nat.xor_zero]
  · rw [ite_eq_right even, show n%2=1 by omega, flipParity_eq_xor_one]

private theorem unit_pair_boundary_one (n x : Nat) :
    grundy 1 (List.replicate (n+1) 1 ++ [1,x]) = (1^^^x)^^^(n%2) := by
  rw [show (List.replicate (n+1) 1 ++ [1,x]) = List.replicate (n+2) 1 ++ [x] by
    change List.replicate (n+1) 1 ++ (List.replicate 1 1 ++ [x]) =
      List.replicate (n+2) 1 ++ [x]
    rw [←List.append_assoc, ←List.replicate_add]]
  rw [grundy_pure_unit_row (by omega : 1≤n+2), show n+2-1=n+1 by omega]
  rw [Nat.xor_comm 1 x,Nat.xor_assoc]
  by_cases even : n%2=0
  · rw [even, Nat.xor_zero, show (n+1)%2=1 by omega, ite_eq_right (by decide : ¬ (1:Nat)=0),
      flipParity_eq_xor_one]
  · rw [show n%2=1 by omega, Nat.xor_self, Nat.xor_zero, show (n+1)%2=0 by omega, ite_eq_left rfl]

private theorem pair_prefix_swap (b a x : Nat) :
    (List.replicate b 1 ++ [a,x]).Perm (List.replicate b 1 ++ [x,a]) :=
  (List.Perm.swap x a []).append_left _

/-- With at least one unit heap and threshold one, two other heaps obey
the ordinary xor rule with a phase depending on the unit count. -/
theorem grundy_one_threshold_unit_pair (n a x : Nat) :
    grundy 1 (List.replicate (n+1) 1 ++ [a,x]) = (a^^^x)^^^(n%2) := by
  by_cases aTwo : 1<a
  swap
  · rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
    · exact unit_pair_boundary_left n x
    · exact unit_pair_boundary_one n x
  by_cases xTwo : 1<x
  swap
  · rw [grundy_perm 1 _ _ (pair_prefix_swap _ _ _), Nat.xor_comm a x]
    rcases (show x=0 ∨ x=1 by omega) with rfl|rfl
    · exact unit_pair_boundary_left n a
    · exact unit_pair_boundary_one n a
  have aPos : 0<a := by omega
  have xPos : 0<x := by omega
  let p := n%2
  let v := (a^^^x)^^^p
  have recurrence : grundy 1 (List.replicate (n+1) 1 ++ [a,x]) =
      mex (insert (grundy 1 (List.replicate n 1 ++ [a,x]))
        (hardValues 1 (List.replicate (n+1) 1 ++ [a,x]))) := by
    simpa only [List.replicate_succ, List.cons_append] using
      grundy_unit_cons_step (xs:=List.replicate n 1 ++ [a,x])
        (by simp [positiveCount_unit_prefix, positiveCount, aPos.ne', xPos.ne']; omega)
  rw [recurrence, mex_eq_iff]
  have left (z : Nat) (lt : z<a) :
      grundy 1 (List.replicate (n+1) 1 ++ [z,x]) = (z^^^x)^^^p :=
    grundy_one_threshold_unit_pair n z x
  have right (z : Nat) (lt : z<x) :
      grundy 1 (List.replicate (n+1) 1 ++ [a,z]) = (a^^^z)^^^p :=
    grundy_one_threshold_unit_pair n a z
  have prev (h : 0<n) :
      grundy 1 (List.replicate n 1 ++ [a,x]) = (a^^^x)^^^((n-1)%2) := by
    have recVal := grundy_one_threshold_unit_pair (n-1) a x
    rwa [show n-1+1=n by omega] at recVal
  change v ∉ _ ∧ ∀ z<v, z ∈ _
  constructor
  · rw [mem_insert, unit_prefix_pair_hard_values aTwo xTwo]
    rintro (same | ⟨z, lt, eq⟩ | ⟨z, lt, eq⟩)
    · by_cases z : n=0
      · subst n
        simp [v,p] at same
        exact last_deletion_pair_ne_xor aPos xPos same.symm
      · rw [prev (by omega)] at same
        have eq : (a^^^x)^^^p = (a^^^x)^^^((n-1)%2) := same
        rw [Nat.xor_comm (a^^^x) p, Nat.xor_comm (a^^^x) ((n-1)%2)] at eq
        have := xor_fixed_right_injective (a^^^x) eq
        dsimp [p] at this
        omega
    · rw [left _ lt] at eq
      exact lt.ne (xor_fixed_right_injective x (xor_fixed_right_injective p eq))
    · rw [right _ lt] at eq
      have eq' := xor_fixed_right_injective p eq
      change a^^^z=a^^^x at eq'
      rw [Nat.xor_comm a z, Nat.xor_comm a x] at eq'
      exact lt.ne (xor_fixed_right_injective a eq')
  · intro z lt
    rw [mem_insert, unit_prefix_pair_hard_values aTwo xTwo]
    rcases Nat.lt_xor_cases lt with onPair|onPhase
    · rcases Nat.lt_xor_cases onPair with l|r
      · refine Or.inr (Or.inl ⟨_, l, ?_⟩)
        rw [left _ l, xor_cancel_suffix, xor_cancel_suffix]
      · refine Or.inr (Or.inr ⟨_, r, ?_⟩)
        rw [right _ r, Nat.xor_comm a, xor_cancel_suffix, xor_cancel_suffix]
    · have pOne : p=1 := by dsimp [p] at *; omega
      have zp : z^^^(a^^^x)=0 := by omega
      have zValue : z=a^^^x := by
        have split := congrArg (fun t : Nat => t^^^(a^^^x)) zp
        simpa only [xor_cancel_suffix,Nat.zero_xor] using split
      have nPos : 0<n := by dsimp [p] at pOne; omega
      left
      rw [prev nPos, show (n-1)%2=0 by dsimp [p] at pOne; omega, Nat.xor_zero]
      exact zValue
termination_by (n, a+x)
decreasing_by all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

/-- A row with one nonunit fixed heap is exactly xor at every free address
once the fixed part has at least one deletion remaining. -/
theorem grundy_one_nonunit_row {r b : Nat} (start : r≤b) (a x : Nat) :
    grundy r (List.replicate b 1 ++ [a,x]) = (a^^^x)^^^((b-r)%2) := by
  by_cases zero : r=0
  · subst r
    simpa using grundy_ordinary_unit_pair b a x
  have bsplit : r-1 + ((b-r)+1)=b := by omega
  have cap : hardCount (List.replicate ((b-r)+1) 1 ++ [a,x]) ≤ 1+1 := by
    rw [hardCount_unit_prefix]
    simp only [hardCount]
    split <;> split <;> omega
  have take := grundy_pad_units_near 1 (r-1) (List.replicate ((b-r)+1) 1 ++ [a,x]) cap
  rw [show 1+(r-1)=r by omega, ←List.append_assoc, ←List.replicate_add, bsplit] at take
  exact take.trans (grundy_one_threshold_unit_pair (b-r) a x)

theorem grundy_one_nonunit_row_two {r b : Nat} (start : r≤b) (a x : Nat) :
    grundy r (List.replicate (b+2) 1 ++ [a,x]) =
      grundy r (List.replicate b 1 ++ [a,x]) := by
  rw [grundy_one_nonunit_row (by omega : r≤b+2), grundy_one_nonunit_row start,
    show (b+2-r)%2=(b-r)%2 by omega]

#print axioms grundy_one_threshold_unit_pair
#print axioms grundy_one_nonunit_row
#print axioms grundy_one_nonunit_row_two

end GalesNim.Threshold
