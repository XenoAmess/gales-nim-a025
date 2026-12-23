module
public import GalesNimThresholdBoundaryOne
public import GalesNimThresholdSeedCores
import all GalesNimThresholdPadding
import all GalesNimThresholdSeedCores

@[expose] public section
namespace GalesNim.Threshold.Boundary

/-- Raising the stopping threshold together with one unit heap preserves
    a constant boundary value whenever the hard heaps already fit. -/
theorem g_pad_unit (c r : Nat) (xs : List Nat) (cap : hardCount xs ≤ r) :
    g c (r+1) (1 :: xs) = g c r xs := by
  have count : positiveCount (1 :: xs) = positiveCount xs+1 := by simp [positiveCount]
  by_cases stop : positiveCount xs ≤ r
  · rw [g_at_terminal c stop, g_at_terminal c (by omega : positiveCount (1 :: xs) ≤ r+1)]
  rw [g_at_live c (by omega : r+1 < positiveCount (1 :: xs)),
    g_at_live c (by omega : r < positiveCount xs)]
  congr 1
  ext v
  simp only [mem_gOptions]
  have transport (ys : List Nat) (step : ys ∈ reductions xs) :
      g c (r+1) (1 :: ys) = g c r ys := by
    have smaller := reductions_sum_lt step
    exact g_pad_unit c r ys ((reductions_hardCount_le step).trans cap)
  constructor
  · rintro ⟨ys, step, rfl⟩
    simp only [reductions, List.range_one, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.mem_map] at step
    rcases step with rfl | ⟨ys, step, rfl⟩
    · obtain ⟨ws, perm⟩ := unit_heap_exists (by omega : hardCount xs < positiveCount xs)
      have cut : 0 :: ws ∈ reductions (1 :: ws) := by simp [reductions]
      obtain ⟨zs, step, q⟩ := reductions_perm perm.symm _ cut
      refine ⟨zs, step, ?_⟩
      rw [← transport zs step, g_perm c _ _ _ (List.Perm.cons 1 q.symm),
        g_perm c _ _ _ (List.Perm.swap 0 1 ws),
        g_perm c _ _ _ (List.Perm.cons 0 perm.symm)]
    · exact ⟨ys, step, (transport ys step).symm⟩
  · rintro ⟨ys, step, rfl⟩
    exact ⟨1 :: ys, by simp [reductions, step], transport ys step⟩
termination_by xs.sum
decreasing_by assumption

theorem g_pad_units (c r t : Nat) (xs : List Nat) (cap : hardCount xs ≤ r) :
    g c (r+t) (List.replicate t 1 ++ xs) = g c r xs := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have bound := hardCount_unit_prefix t xs
    rw [List.replicate_succ, List.cons_append, Nat.add_succ,
      g_pad_unit c (r+t) _ (by omega), ih]

theorem g_zeros (c r n : Nat) (xs : List Nat) :
    g c r (List.replicate n 0 ++ xs) = g c r xs := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, g_zero_cons, ih]

/-- The canonical seed coordinates are independent of the constant boundary. -/
theorem g_seed_normalize (c r : Nat) (xs : List Nat) (live : r ≤ positiveCount xs) :
    ∃ (ys : List Nat) (u t : Nat), SeedCore ys ∧ t ≤ ys.length ∧
      g c r xs = g c t (List.replicate u 1 ++ ys) ∧
      heapXor xs/2 = heapXor ys/2 ∧
      xs.sum-positiveCount xs = ys.sum-ys.length ∧
      positiveCount xs-r = u+ys.length-t ∧ t ≤ u+ys.length ∧
      ys.length = hardCount xs ∧ t = min r ys.length ∧ seedKey ys = seedKey xs := by
  obtain ⟨z, n, hard, values, partition⟩ := seed_partition xs
  let ys := hard.mergeSort (fun a b => decide (a ≤ b))
  have sorted : ys.Perm hard := List.mergeSort_perm _ _
  have core : SeedCore ys := by
    refine ⟨?_, fun h mem => values h (sorted.mem_iff.mp mem)⟩
    simpa only [ys, decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
        (fun a b c ab bc => by simp at ab bc ⊢; omega)
        (fun a b => by simp; omega) hard)
  have perm := partition.trans ((sorted.symm.append_left (List.replicate n 1)).append_left
    (List.replicate z 0))
  have count : positiveCount xs = n+ys.length := by
    rw [positiveCount_perm perm, seed_prefix_count, seed_prefix_count, seed_hard_count core.2]
    simp [Nat.add_comm]
  have value : g c r xs = g c r (List.replicate n 1 ++ ys) :=
    (g_perm c r _ _ perm).trans (g_zeros c r z _)
  have band : heapXor xs/2 = heapXor ys/2 := by
    have xor := grundy_perm 0 _ _ perm
    rw [grundy_ordinary_xor, grundy_ordinary_xor] at xor
    rw [xor, seed_high_prefix z 0 _ (by decide), seed_high_prefix n 1 _ (by decide)]
  have excess : xs.sum-positiveCount xs = ys.sum-ys.length := by
    rw [perm.sum_nat, count]
    simp only [List.sum_append, List.sum_replicate_nat, Nat.mul_zero, Nat.mul_one, zero_add]
    omega
  have countHard : ys.length = hardCount xs := by
    rw [hardCount_perm perm, seed_hard_prefix z 0 _ (by decide),
      seed_hard_prefix n 1 _ (by decide), seed_hard_length core.2]
  have key : seedKey ys = seedKey xs := by
    rw [seedKey_perm perm, seed_key_prefix z 0 _ (by decide), seed_key_prefix n 1 _ (by decide)]
  by_cases low : r ≤ ys.length
  · exact ⟨ys,n,r,core,low,value,band,excess,by omega,by omega,countHard,
      (min_eq_left low).symm,key⟩
  let d := r-ys.length
  let u := n-d
  have split : n = d+u := by dsimp [d,u]; omega
  have threshold : r = ys.length+d := by dsimp [d]; omega
  have padded : g c r (List.replicate n 1 ++ ys) =
      g c ys.length (List.replicate u 1 ++ ys) := by
    conv_lhs => rw [threshold,split,List.replicate_add,List.append_assoc]
    exact g_pad_units c ys.length d _ (by rw [hardCount_unit_prefix, seed_hard_length core.2])
  exact ⟨ys,u,ys.length,core,le_rfl,value.trans padded,band,excess,
    by dsimp [u,d]; omega,by omega,countHard,(min_eq_right (by omega)).symm,key⟩

#print axioms g_pad_unit
#print axioms g_pad_units
#print axioms g_zeros
#print axioms g_seed_normalize

end GalesNim.Threshold.Boundary
