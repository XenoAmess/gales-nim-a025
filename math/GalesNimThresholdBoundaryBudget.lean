module
public import GalesNimThresholdBoundaryNear
public import GalesNimThresholdBoundaryRepeat
public import GalesNimThresholdPrefixMotion

@[expose] public section
namespace GalesNim.Threshold.Boundary
open Finset

/-- A diagonal preserves slack. The rank charges a move in the fixed
tail two columns, a deletion of a prefixed two three columns, and only
one column for the remaining unsaturated case. -/
def diagonalBudget (r : Nat) (xs : List Nat) : Nat :=
  2*(xs.sum-(r+1)) + (positiveCount xs-(r+1)) + (hardCount xs-(r+1))

theorem diagonalBudget_eq {r : Nat} {xs : List Nat} (live : r < positiveCount xs) :
    diagonalBudget r xs = 2*(xs.sum-positiveCount xs) + 3*(positiveCount xs-(r+1)) +
      (hardCount xs-(r+1)) := by
  have := halfWeight_excess xs
  unfold diagonalBudget
  omega

theorem repeat_self_near (c r : Nat) (xs : List Nat) (k : Nat) (cap : hardCount xs ≤ r+1) :
    repeatTwo c (r+1) (1::xs) k = repeatTwo c r xs k := by
  have bound : hardCount (List.replicate k 2 ++ xs) ≤ r+k+1 := by
    induction k with
    | zero => simpa using cap
    | succ k ih => simp [List.replicate_succ,hardCount];omega
  unfold repeatTwo
  rw [g_perm c _ _ _ List.perm_middle, show r+1+k = r+k+1 by omega]
  exact g_pad_unit_near c (r+k) _ bound

private theorem count_twos (k : Nat) (xs : List Nat) :
    positiveCount (List.replicate k 2 ++ xs) = k + positiveCount xs := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ,positiveCount,ih];omega

theorem repeat_last (c r : Nat) (xs : List Nat) (k : Nat)
    (last : positiveCount xs = r+1) : repeatTwo c r xs k = repeatTwo c r xs (k+2) := by
  unfold repeatTwo
  rw [g_slack_one c (by rw [count_twos]; omega),g_slack_one c (by rw [count_twos];omega)]
  have pair : residual (List.replicate (k+2) 2 ++ xs) =
      residual (List.replicate k 2 ++ xs) := by
    rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append]
    change (1 ^^^ (1 ^^^ residual _)) = _
    rw [←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  rw [pair]

private theorem periodic_mex (A : Nat → Finset Nat) (F : Nat → Nat)
    (step : ∀ k, F (k+1) = mexWith (A k) (F k))
    (i : Nat) (per : ∀ t ≥ i, A t = A (t+2)) : F (i+3) = F (i+5) := by
  have a := per i le_rfl
  have b := per (i+1) (by omega)
  have d := per (i+2) (by omega)
  rw [step (i+4),step (i+3),step (i+2),step (i+1),step i,←d,←a,←b]
  exact mex_alternation_stable _ _ _

private theorem other_period (c r : Nat) (xs : List Nat) (k : Nat)
    (prev : repeatTwo c (r+1) xs k = repeatTwo c (r+1) xs (k+2))
    (rest : ∀ ys ∈ reductions xs, repeatTwo c r ys (k+1) = repeatTwo c r ys (k+1+2)) :
    otherTwo c r xs k = otherTwo c r xs (k+2) := by
  unfold otherTwo
  rw [prev]
  congr 2
  exact List.map_congr_left rest

/-- Adding two two-stone heaps and raising the threshold by two preserves
the full value once the diagonal budget is reached, for every constant
terminal nimber and every fixed remaining board. -/
theorem repeat_period (c r : Nat) (xs : List Nat) (k : Nat)
    (late : diagonalBudget r xs ≤ k) :
    repeatTwo c r xs k = repeatTwo c r xs (k+2) := by
  generalize he : diagonalBudget r xs = n at late
  induction n using Nat.strong_induction_on generalizing r xs k with
  | ind n ih =>
    by_cases stop : positiveCount xs ≤ r
    · rw [repeat_stop c r xs k stop,repeat_stop c r xs (k+2) stop]
    by_cases last : positiveCount xs = r+1
    · exact repeat_last c r xs k last
    have live : r < positiveCount xs := by omega
    have count := halfWeight_excess xs
    have clear : diagonalBudget (r+1) xs + 3 ≤ n := by
      unfold diagonalBudget at *
      omega
    have other (i : Nat) (hi : n ≤ i+3) :
        otherTwo c r xs i = otherTwo c r xs (i+2) := by
      refine other_period c r xs i
        (ih _ (by omega : diagonalBudget (r+1) xs < n) (r+1) xs i rfl (by omega)) ?_
      intro ys step
      have shr := reductions_sum_lt step
      have hc := reductions_hardCount_le step
      have pc := reductions_positive_count_le step
      have small : diagonalBudget r ys + 2 ≤ n := by
        unfold diagonalBudget at *
        omega
      exact ih _ (by omega : diagonalBudget r ys < n) r ys (i+1) rfl (by omega)
    by_cases cap : hardCount xs ≤ r+1
    · have law (i : Nat) :
          repeatTwo c r xs (i+1) = mexWith (otherTwo c r xs i) (repeatTwo c r xs i) := by
        rw [repeat_step c r xs i live,repeat_self_near c r xs i cap]
        rfl
      have h := periodic_mex _ _ law (k-3) (fun i hi => other i (by omega))
      rwa [show k-3+3=k by omega,show k-3+5=k+2 by omega] at h
    · have small : diagonalBudget (r+1) (1::xs) + 1 ≤ n := by
        simp only [diagonalBudget,List.sum_cons,positiveCount,hardCount] at he ⊢
        simp
        omega
      have h := ih _ (by omega : diagonalBudget (r+1) (1::xs) < n)
        (r+1) (1::xs) (k-1) rfl (by omega)
      have shift : k-1+1=k := by omega
      have res := repeat_step c r xs (k-1) live
      rw [shift,h,other (k-1) (by omega)] at res
      rw [res,repeat_step c r xs (k+1) live,show k-1+2=k+1 by omega]

#print axioms diagonalBudget_eq
#print axioms repeat_self_near
#print axioms repeat_last
#print axioms repeat_period
end GalesNim.Threshold.Boundary
