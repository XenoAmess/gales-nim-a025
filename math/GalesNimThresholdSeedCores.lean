module

public import GalesNimThresholdHighXor
public import GalesNimThresholdPadding

@[expose] public section
namespace GalesNim.Threshold

def SeedCore (xs : List Nat) : Prop :=
  xs.Pairwise (· ≤ ·) ∧ ∀ h∈xs, 2≤h

/-- A nonempty core spends h-1 units of budget at its first heap h.
Subsequent heaps must be at least h. -/
def seedCoresFrom : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | D+1, lower =>
    [] :: (List.range (D+1)).flatMap (fun i=>
      if lower≤i+2 then (seedCoresFrom (D-i) (i+2)).map (List.cons (i+2)) else [])
termination_by D _ => D
decreasing_by omega

def seedCores (D : Nat) : List (List Nat) :=
  seedCoresFrom D 2

private theorem length_le_seed_sum {xs : List Nat} (hard : ∀ h∈xs, 2≤h) :
    xs.length≤xs.sum := by
  induction xs with
  | nil => simp
  | cons h xs ih =>
    have head := hard h (by simp)
    have tail := ih (fun x hx=>hard x (by simp [hx]))
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem mem_seedCoresFrom {D lower : Nat} {xs : List Nat} :
    xs ∈ seedCoresFrom D lower ↔
      SeedCore xs ∧ (∀ h∈xs, lower≤h) ∧ xs.sum-xs.length≤D := by
  induction D using Nat.strong_induction_on generalizing lower xs with
  | ind D ih =>
    cases xs with
    | nil =>
      cases D <;> simp [seedCoresFrom,SeedCore]
    | cons h xs =>
      cases D with
      | zero =>
        simp only [seedCoresFrom, List.mem_singleton, List.cons_ne_nil, false_iff]
        rintro ⟨⟨_, hard⟩, _, budget⟩
        have first := hard h (by simp)
        have tail := length_le_seed_sum (xs:=xs) (fun x hx=>hard x (List.mem_cons_of_mem _ hx))
        simp only [List.sum_cons,List.length_cons] at budget
        omega
      | succ D =>
        rw [seedCoresFrom]
        simp only [List.mem_cons, List.cons_ne_nil, false_or, List.mem_flatMap, List.mem_range]
        constructor
        · rintro ⟨i, allowed, mem⟩
          split at mem
          · rename_i headLower
            obtain ⟨ys, inside, equal⟩ := List.mem_map.mp mem
            obtain ⟨rfl,rfl⟩ := List.cons.inj equal
            obtain ⟨⟨order, hard⟩, tailLower, spent⟩ :=
              (ih (D-i) (by omega) (lower:=i+2)).mp inside
            have tail := length_le_seed_sum hard
            refine ⟨⟨List.pairwise_cons.mpr ⟨tailLower,order⟩, ?_⟩, ?_, ?_⟩
            · intro x member
              rcases List.mem_cons.mp member with rfl | next
              · omega
              · exact hard x next
            · intro x member
              rcases member with rfl | next
              · exact headLower
              · exact headLower.trans (tailLower x next)
            · simp only [List.sum_cons, List.length_cons]
              omega
          · simp at mem
        · rintro ⟨⟨order,hard⟩,bound,budget⟩
          have hLo : 2≤h := hard h (by simp)
          have lowerH := bound h (by simp)
          have tailHard : ∀ x∈xs, 2≤x := fun x hx=>hard x (by simp [hx])
          have tail := length_le_seed_sum tailHard
          have ⟨headOrder,tailOrder⟩ := List.pairwise_cons.mp order
          simp only [List.sum_cons,List.length_cons] at budget
          refine ⟨h-2,by omega,?_⟩
          rw [show h-2+2=h by omega, ite_eq_left lowerH]
          apply List.mem_map.mpr
          exact ⟨xs,(ih (D-(h-2)) (by omega) (lower:=h)).mpr
            ⟨⟨tailOrder,tailHard⟩,headOrder,by omega⟩,rfl⟩

theorem mem_seedCores {D : Nat} {xs : List Nat} :
    xs ∈ seedCores D ↔ SeedCore xs ∧ xs.sum-xs.length≤D := by
  rw [seedCores,mem_seedCoresFrom]
  exact ⟨fun ⟨core,_,budget⟩=>⟨core,budget⟩,
    fun ⟨core,budget⟩=>⟨core,core.2,budget⟩⟩

private theorem seed_partition (xs : List Nat) :
    ∃ (z n : Nat) (hard : List Nat), (∀ h∈hard, 2≤h) ∧
      xs.Perm (List.replicate z 0 ++ (List.replicate n 1 ++ hard)) := by
  induction xs with
  | nil => exact ⟨0,0,[],by simp,.nil⟩
  | cons x xs ih =>
    obtain ⟨z,n,hard,values,perm⟩ := ih
    by_cases zero : x=0
    · subst x
      exact ⟨z+1,n,hard,values,by
        simpa only [List.replicate_succ,List.cons_append] using .cons 0 perm⟩
    by_cases unit : x=1
    · subst x
      refine ⟨z,n+1,hard,values,?_⟩
      simpa only [List.replicate_succ,List.cons_append] using
        (List.Perm.cons 1 perm).trans List.perm_middle.symm
    refine ⟨z,n,x::hard,?_,(List.Perm.cons x perm).trans ?_⟩
    · intro h member
      rcases List.mem_cons.mp member with rfl | mem
      · omega
      · exact values h mem
    rw [← List.append_assoc (List.replicate z 0),← List.append_assoc (List.replicate z 0)]
    exact List.perm_middle.symm

private theorem seed_prefix_count (n h : Nat) (xs : List Nat) :
    positiveCount (List.replicate n h ++ xs)=positiveCount xs+(if h=0 then 0 else n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,positiveCount,ih]
    split <;> omega

private theorem seed_hard_count {xs : List Nat} (hard : ∀ h∈xs, 2≤h) :
    positiveCount xs=xs.length := by
  induction xs with
  | nil => rfl
  | cons h xs ih =>
    have first := hard h (by simp)
    have tail := ih (fun x hx=>hard x (by simp [hx]))
    simp [positiveCount,show h≠0 by omega,tail]

private theorem seed_high_prefix (n h : Nat) (xs : List Nat) (small : h<2) :
    heapXor (List.replicate n h ++ xs)/2=heapXor xs/2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ,heapXor,Nat.xor_div_two,show h/2=0 by omega,ih]

private theorem seed_grundy_zero_prefix (r n : Nat) (xs : List Nat) :
    grundy r (List.replicate n 0 ++ xs)=grundy r xs := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.cons_append,grundy_zero_cons,ih]

private theorem seed_hard_le_length (xs : List Nat) : hardCount xs≤xs.length := by
  induction xs with
  | nil => rfl
  | cons h xs ih =>
    simp only [List.length_cons,hardCount]
    split <;> omega

def seedKey : List Nat → Nat
  | [] => 0
  | x::xs => seedKey xs + (if x<2 then 0 else 16^(x-2))

theorem seedKey_perm {xs ys : List Nat} (perm : xs.Perm ys) : seedKey xs=seedKey ys := by
  induction perm with
  | nil => rfl
  | cons x _ ih => simp only [seedKey,ih]
  | swap x y xs => simp only [seedKey,Nat.add_right_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem seed_key_prefix (n h : Nat) (xs : List Nat) (small : h<2) :
    seedKey (List.replicate n h ++ xs)=seedKey xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,seedKey,small,ih]

private theorem seed_hard_prefix (n h : Nat) (xs : List Nat) (small : h≤1) :
    hardCount (List.replicate n h ++ xs)=hardCount xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,hardCount,show ¬1<h by omega,ih]

private theorem seed_hard_length {xs : List Nat} (hard : ∀ h∈xs, 2≤h) :
    hardCount xs=xs.length := by
  induction xs with
  | nil => rfl
  | cons h xs ih =>
    have first := hard h (by simp)
    have tail := ih (fun x hx=>hard x (List.mem_cons_of_mem _ hx))
    simp [hardCount,show 1<h by omega,tail]

/-- Removing zeros, sorting hard heaps and cancelling excess unit heaps
paired with the threshold preserves all the listed exact invariants. -/
theorem seed_normalize (r : Nat) (xs : List Nat) (live : r ≤ positiveCount xs) :
    ∃ (ys : List Nat) (u t : Nat), SeedCore ys ∧ t ≤ ys.length ∧
      grundy r xs = grundy t (List.replicate u 1 ++ ys) ∧
      (heapXor xs)/2 = (heapXor ys)/2 ∧
      xs.sum-positiveCount xs=ys.sum-ys.length ∧
      positiveCount xs-r = u+ys.length-t ∧ t≤u+ys.length ∧
      ys.length=hardCount xs ∧ t=min r ys.length ∧ seedKey ys=seedKey xs := by
  obtain ⟨z,n,hard,values,partition⟩ := seed_partition xs
  let ys := hard.mergeSort (fun a b=>decide (a≤b))
  have sorted : ys.Perm hard := List.mergeSort_perm _ _
  have core : SeedCore ys := by
    refine ⟨?_,fun h mem=>values h (sorted.mem_iff.mp mem)⟩
    simpa only [ys,decide_eq_true_eq] using
      (List.pairwise_mergeSort (le:=fun a b : Nat=>decide (a≤b))
        (fun a b c ab bc=>by simp at ab bc ⊢; omega)
        (fun a b=>by simp; omega) hard)
  have perm := partition.trans ((sorted.symm.append_left (List.replicate n 1)).append_left
    (List.replicate z 0))
  have count : positiveCount xs=n+ys.length := by
    rw [positiveCount_perm perm,seed_prefix_count,seed_prefix_count,seed_hard_count core.2]
    simp [Nat.add_comm]
  have value : grundy r xs=grundy r (List.replicate n 1 ++ ys) :=
    (grundy_perm _ _ _ perm).trans (seed_grundy_zero_prefix r z _)
  have band : (heapXor xs)/2=(heapXor ys)/2 := by
    have xor := grundy_perm 0 _ _ perm
    rw [grundy_ordinary_xor,grundy_ordinary_xor] at xor
    rw [xor,seed_high_prefix z 0 _ (by decide),seed_high_prefix n 1 _ (by decide)]
  have excess : xs.sum-positiveCount xs=ys.sum-ys.length := by
    rw [perm.sum_nat,count]
    simp only [List.sum_append,List.sum_replicate_nat,Nat.mul_zero,Nat.mul_one,zero_add]
    omega
  have countHard : ys.length=hardCount xs := by
    rw [hardCount_perm perm,seed_hard_prefix z 0 _ (by decide),
      seed_hard_prefix n 1 _ (by decide),seed_hard_length core.2]
  have key : seedKey ys=seedKey xs := by
    rw [seedKey_perm perm,seed_key_prefix z 0 _ (by decide),seed_key_prefix n 1 _ (by decide)]
  by_cases low : r≤ys.length
  · exact ⟨ys,n,r,core,low,value,band,excess,by omega,by omega,countHard,
      (min_eq_left low).symm,key⟩
  let d := r-ys.length
  let u := n-d
  have split : n=d+u := by dsimp [d,u]; omega
  have threshold : r=ys.length+d := by dsimp [d]; omega
  have padded : grundy r (List.replicate n 1 ++ ys)=
      grundy ys.length (List.replicate u 1 ++ ys) := by
    conv_lhs => rw [threshold,split,List.replicate_add,List.append_assoc]
    exact grundy_pad_units ys.length d _ (by
      rw [hardCount_unit_prefix]
      exact seed_hard_le_length ys)
  exact ⟨ys,u,ys.length,core,le_rfl,value.trans padded,band,excess,
    by dsimp [u,d]; omega,by omega,countHard,(min_eq_right (by omega)).symm,key⟩

#print axioms mem_seedCores
#print axioms seedKey_perm
#print axioms seed_normalize

end GalesNim.Threshold
