module

public import GalesNimThresholdPadding

@[expose] public section
namespace GalesNim.Threshold

open Finset

/-- A Gale section with k repeated two-heaps and its saturated threshold. -/
def twosRow (k u a b : Nat) : Nat :=
  grundy (k+2) (List.replicate u 1 ++ (List.replicate k 2 ++ [a,b]))

def twosLive (u a b : Nat) : Prop :=
  2 < u + positiveCount [a,b]

instance (u a b : Nat) : Decidable (twosLive u a b) :=
  inferInstanceAs (Decidable (2 < u + positiveCount [a,b]))

def twosMenu (F : Nat → Nat → Nat → Nat → Nat) (k u a b : Nat) : Finset Nat :=
  ((Finset.range a).image (fun i=>F k u i b) ∪ (Finset.range b).image (fun j=>F k u a j)) ∪
    ({F k (u-1) a b} ∪ (if 0<k then {F (k-1) u a b,F (k-1) (u-1) a b} else ∅))

private theorem reductions_replicate_iff {n h : Nat} {tail : List Nat}
    {P : List Nat → Prop}
    (perm : ∀ ⦃xs ys⦄, xs.Perm ys → (P xs ↔ P ys)) :
    (∃ ys∈reductions (List.replicate n h ++ tail), P ys) ↔
      (0<n ∧ ∃ t<h, P (t :: (List.replicate (n-1) h ++ tail))) ∨
      (∃ ys∈reductions tail, P (List.replicate n h ++ ys)) := by
  induction n generalizing P with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, reductions, List.mem_append,
      List.mem_map, List.mem_range, Nat.succ_sub_one]
    constructor
    · rintro ⟨_, ⟨t, lo, rfl⟩ | ⟨ys, step, rfl⟩, yes⟩
      · exact Or.inl ⟨by omega,t,lo,yes⟩
      rcases (ih (P:=fun zs=>P (h::zs)) (fun _ _ p=>perm (.cons h p))).mp ⟨ys,step,yes⟩ with
        ⟨existsHeap,t,lo,yes⟩ | ⟨zs,step,yes⟩
      · refine Or.inl ⟨by omega,t,lo,?_⟩
        have counts : n=(n-1)+1 := by omega
        conv_rhs => rw [counts, List.replicate_succ, List.cons_append]
        exact (perm (List.Perm.swap t h _)).mp yes
      · exact Or.inr ⟨zs,step,yes⟩
    · rintro (⟨_,t,lo,yes⟩ | ⟨zs,step,yes⟩)
      · exact ⟨_,Or.inl ⟨t,lo,rfl⟩,yes⟩
      · obtain ⟨ys,step,yes⟩ := (ih (P:=fun ws=>P (h::ws))
          (fun _ _ p=>perm (.cons h p))).mpr (Or.inr ⟨zs,step,yes⟩)
        exact ⟨_,Or.inr ⟨ys,step,rfl⟩,yes⟩

private theorem positiveCount_repeat (n h : Nat) (pos : h≠0) (tail : List Nat) :
    positiveCount (List.replicate n h ++ tail)=n+positiveCount tail := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,positiveCount,pos,ih,Nat.add_right_comm]

private theorem twos_hard_cap (k u a b : Nat) :
    hardCount (List.replicate u 1 ++ (List.replicate k 2 ++ [a,b]))≤k+2 := by
  rw [hardCount_unit_prefix]
  induction k with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, hardCount]
    split <;> split <;> omega
  | succ k ih => simpa [List.replicate_succ, hardCount] using Nat.succ_le_succ ih

private theorem twos_clear_two {k u a b : Nat} (hk : 0<k) (hu : 0<u) :
    grundy (k+2) (List.replicate u 1 ++ (0 :: (List.replicate (k-1) 2 ++ [a,b]))) =
      twosRow (k-1) (u-1) a b := by
  rw [grundy_at_heap,grundy_zero_cons,twosRow]
  have units : List.replicate u 1=1 :: List.replicate (u-1) 1 := by
    conv_lhs => rw [show u=(u-1)+1 by omega, List.replicate_succ]
  rw [units,List.cons_append,show k+2=(k-1+2)+1 by omega]
  exact grundy_pad_unit _ _ (twos_hard_cap (k-1) (u-1) a b)

private theorem twos_lower_two {k u a b : Nat} (hk : 0<k) :
    grundy (k+2) (List.replicate u 1 ++ (1 :: (List.replicate (k-1) 2 ++ [a,b]))) =
      twosRow (k-1) u a b := by
  rw [grundy_at_heap,twosRow,show k+2=(k-1+2)+1 by omega]
  exact grundy_pad_unit _ _ (twos_hard_cap (k-1) u a b)

private theorem twos_option_values {k u a b : Nat} (hu : 0<u) :
    optionValues (k+2) (List.replicate u 1 ++ (List.replicate k 2 ++ [a,b])) =
      twosMenu twosRow k u a b := by
  ext v
  simp only [mem_optionValues]
  rw [reductions_replicate_iff (fun _ _ p=>by rw [grundy_perm _ _ _ p])]
  have unit : (0<u ∧ ∃ t<1,
      grundy (k+2) (t::(List.replicate (u-1) 1 ++ (List.replicate k 2 ++ [a,b])))=v) ↔
      v=twosRow k (u-1) a b := by
    simp [hu, Nat.lt_one_iff, grundy_zero_cons, twosRow, eq_comm]
  rw [unit, reductions_replicate_iff
    (fun _ _ p=>by rw [grundy_perm _ _ _ (p.append_left (List.replicate u 1))])]
  have two : (0<k ∧ ∃ t<2,
      grundy (k+2) (List.replicate u 1 ++ (t::(List.replicate (k-1) 2 ++ [a,b])))=v) ↔
      v∈(if 0<k then {twosRow (k-1) u a b,twosRow (k-1) (u-1) a b} else ∅ : Finset Nat) := by
    by_cases live : 0<k
    · simp only [live, true_and, ite_true, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨t,low,eq⟩
        rcases (show t=0 ∨ t=1 by omega) with rfl | rfl
        · rw [twos_clear_two live hu] at eq
          exact Or.inr eq.symm
        · rw [twos_lower_two live] at eq
          exact Or.inl eq.symm
      · rintro (rfl | rfl)
        · exact ⟨1,by decide,twos_lower_two live⟩
        · exact ⟨0,by decide,twos_clear_two live hu⟩
    · simp [live]
  rw [two]
  have distinguished : (∃ ys∈reductions [a,b],
      grundy (k+2) (List.replicate u 1 ++ (List.replicate k 2 ++ ys))=v) ↔
      v∈((Finset.range a).image (fun i=>twosRow k u i b) ∪
        (Finset.range b).image (fun j=>twosRow k u a j)) := by
    simp only [reductions, List.map_nil, List.append_nil, List.mem_append, List.mem_map,
      List.mem_range, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨_, ⟨i,lo,rfl⟩ | ⟨_,⟨j,lo,rfl⟩,rfl⟩, eq⟩
      · exact Or.inl ⟨i,lo,eq⟩
      · exact Or.inr ⟨j,lo,eq⟩
    · rintro (⟨i,lo,eq⟩ | ⟨j,lo,eq⟩)
      · exact ⟨_,Or.inl ⟨i,lo,rfl⟩,eq⟩
      · exact ⟨_,Or.inr ⟨_,⟨j,lo,rfl⟩,rfl⟩,eq⟩
  rw [distinguished]
  simp only [twosMenu,Finset.mem_union,Finset.mem_singleton]
  tauto

/-- The exact mex recurrence also covers zero and unit distinguished heaps. -/
theorem twos_rule (k u a b : Nat) :
    twosRow k u a b = if twosLive u a b then mex (twosMenu twosRow k u a b) else 0 := by
  have count : positiveCount (List.replicate u 1 ++ (List.replicate k 2 ++ [a,b])) =
      u + (k + positiveCount [a,b]) := by
    rw [positiveCount_repeat u 1 (by decide),positiveCount_repeat k 2 (by decide)]
  by_cases live : twosLive u a b
  · have cap : positiveCount [a,b]≤2 := by
      simp only [positiveCount]
      split <;> split <;> omega
    have room : 2<u+positiveCount [a,b] := live
    rw [ite_eq_left live,twosRow,grundy_at_live (by omega),twos_option_values (by omega)]
  · have stop : ¬ 2<u+positiveCount [a,b] := live
    rw [ite_eq_right live,twosRow,grundy_at_terminal (by omega)]

#print axioms twos_rule

end GalesNim.Threshold
