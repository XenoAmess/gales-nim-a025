module

public import GalesNimThresholdPadding

@[expose] public section
namespace GalesNim.Threshold

theorem positiveCount_unit_prefix (t : Nat) (xs : List Nat) :
    positiveCount (List.replicate t 1 ++ xs) = positiveCount xs + t := by
  induction t with
  | zero => simp
  | succ t ih => simp [List.replicate_succ, positiveCount, ih, Nat.add_assoc]

theorem hardMass_unit_prefix (t : Nat) (xs : List Nat) :
    hardMass (List.replicate t 1 ++ xs) = hardMass xs := by
  induction t with
  | zero => rfl
  | succ t ih => simp [List.replicate_succ, hardMass, ih]

theorem grundy_pad_unit_pairs (r t : Nat) (xs : List Nat)
    (ready : r + hardMass xs + 1 ≤ positiveCount xs) :
    grundy r (List.replicate (2*t) 1 ++ xs) = grundy r xs := by
  induction t with
  | zero => rfl
  | succ j ih =>
    rw [show 2*(j+1)=2+2*j by omega, List.replicate_add, List.append_assoc]
    change grundy r (1 :: 1 :: (List.replicate (2*j) 1 ++ xs)) = grundy r xs
    rw [grundy_add_two_units r _ (by rw [hardMass_unit_prefix, positiveCount_unit_prefix]; omega), ih]

/-- Keep a small slack exactly. Otherwise retain the least slack at or
above the proved stability onset with the requested parity. -/
def compactSlack (M s : Nat) : Nat :=
  if s ≤ M+2 then s else M+1+(s-(M+1))%2

theorem compactSlack_le (M s : Nat) : compactSlack M s ≤ M+2 := by
  unfold compactSlack
  split <;> omega

theorem hardCount_le_mass (xs : List Nat) : hardCount xs ≤ hardMass xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [hardCount, hardMass]
    split <;> omega

/-- The fixed part can have zero placeholders but contains no unit heaps.
Compute with just the fixed part and an explicitly supplied unit count. -/
theorem grundy_compressed (r b : Nat) (core : List Nat)
    (coreCount : positiveCount core = hardCount core) (valid : r ≤ positiveCount core+b) :
    let M := hardMass core
    let c := hardCount core
    let r₀ := min r c
    let s₀ := compactSlack M (c+b-r)
    let b₀ := r₀+s₀-c
    grundy r (List.replicate b 1 ++ core) =
      grundy r₀ (List.replicate b₀ 1 ++ core) ∧ b₀≤M+2 ∧
      positiveCount (List.replicate b₀ 1 ++ core)-r₀=s₀ := by
  dsimp only
  rw [coreCount] at valid
  let M := hardMass core
  let c := hardCount core
  let s := c+b-r
  let r₀ := min r c
  let b₁ := b-(r-r₀)
  let s₀ := compactSlack M s
  let b₀ := r₀+s₀-c
  change grundy r (List.replicate b 1 ++ core) = grundy r₀ (List.replicate b₀ 1 ++ core) ∧
    b₀≤M+2 ∧ positiveCount (List.replicate b₀ 1 ++ core)-r₀=s₀
  have thresholdBound : r₀ ≤ c := Nat.min_le_right _ _
  have rf : r₀ ≤ r := Nat.min_le_left _ _
  have bSplit : b = (r-r₀)+b₁ := by
    dsimp [b₁,r₀]
    omega
  have sameSlack : c+b₁=r₀+s := by dsimp [s,b₁]; omega
  have removeThreshold : grundy r (List.replicate b 1 ++ core) =
      grundy r₀ (List.replicate b₁ 1 ++ core) := by
    by_cases small : r ≤ c
    · have eq : r₀=r := Nat.min_eq_left small
      have bu : b₁=b := by dsimp [b₁]; omega
      rw [eq,bu]
    · have eq : r₀=c := Nat.min_eq_right (by omega)
      have cap : hardCount (List.replicate b₁ 1 ++ core) ≤ r₀ := by
        rw [hardCount_unit_prefix,eq]
      have v := grundy_pad_units r₀ (r-r₀) (List.replicate b₁ 1 ++ core) cap
      rw [show r₀+(r-r₀)=r by omega, ←List.append_assoc, ←List.replicate_add, ←bSplit] at v
      exact v
  rw [removeThreshold, positiveCount_unit_prefix, coreCount]
  change grundy r₀ (List.replicate b₁ 1 ++ core) = grundy r₀ (List.replicate b₀ 1 ++ core) ∧
    b₀≤M+2 ∧ c+b₀-r₀=s₀
  by_cases small : s ≤ M+2
  · have eq : s₀=s := by simp [s₀,compactSlack,small]
    have same : b₀=b₁ := by dsimp [b₀]; omega
    simp [same, eq, show b₁≤M+2 by omega, show c+b₁-r₀=s by omega]
  · have mature : M+1≤s₀ := by simp [s₀,compactSlack,small]
    have bound := compactSlack_le M s
    change s₀≤M+2 at bound
    have hardLe : c≤M := hardCount_le_mass core
    have valid₀ : c+b₀=r₀+s₀ := by dsimp [b₀]; omega
    have size : b₀≤M+2 := by omega
    let t := (s-(M+1))/2
    have split : b₁=2*t+b₀ := by
      have eq : s₀ = M+1+(s-(M+1))%2 := by simp [s₀,compactSlack,small]
      dsimp [t]
      omega
    refine ⟨?_, size, by omega⟩
    have v := grundy_pad_unit_pairs r₀ t (List.replicate b₀ 1 ++ core) (by
      rw [hardMass_unit_prefix, positiveCount_unit_prefix, coreCount]
      change r₀+M+1≤c+b₀
      omega)
    rw [←List.append_assoc, ←List.replicate_add, ←split] at v
    exact v

/-- This evaluator takes the unit count as a number. It constructs only
the short representative, even when that number is large. -/
def boundedGrundy (r b : Nat) (core : List Nat) : Nat :=
  let c := hardCount core
  let r₀ := min r c
  let b₀ := r₀ + compactSlack (hardMass core) (c+b-r) - c
  grundy r₀ (List.replicate b₀ 1 ++ core)

theorem boundedGrundy_correct {r b : Nat} {core : List Nat}
    (coreCount : positiveCount core = hardCount core)
    (valid : r ≤ positiveCount core+b) :
    boundedGrundy r b core = grundy r (List.replicate b 1 ++ core) :=
  (grundy_compressed r b core coreCount valid).1.symm

private theorem sum_unit_prefix (t : Nat) (xs : List Nat) :
    (List.replicate t 1 ++ xs).sum = xs.sum + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [List.replicate_succ, List.cons_append, List.sum_cons, ih]
    omega

theorem compressed_stone_budget {r b : Nat} {core : List Nat}
    (coreCount : positiveCount core = hardCount core) (mass : core.sum = hardMass core)
    (valid : r ≤ positiveCount core+b) :
    let c := hardCount core
    let b₀ := min r c + compactSlack (hardMass core) (c+b-r) - c
    (List.replicate b₀ 1 ++ core).sum ≤ 2*hardMass core+2 := by
  dsimp only
  rw [sum_unit_prefix, mass]
  have bound := (grundy_compressed r b core coreCount valid).2.1
  omega

#print axioms grundy_compressed
#print axioms boundedGrundy_correct
#print axioms compressed_stone_budget

end GalesNim.Threshold
