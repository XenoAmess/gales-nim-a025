module
public import GalesNimThresholdBoundarySlack
public import GalesNimThresholdNearPadding
import all GalesNimThresholdPadding

@[expose] public section
namespace GalesNim.Threshold.Boundary

/-- A unit heap may be paired with a larger threshold even if the hard
    heaps exceed the old threshold by one. -/
theorem g_pad_unit_near (c r : Nat) (xs : List Nat) (cap : hardCount xs ≤ r+1) :
    g c (r+1) (1 :: xs) = g c r xs := by
  have count : positiveCount (1 :: xs) = positiveCount xs+1 := by simp [positiveCount]
  by_cases stop : positiveCount xs ≤ r
  · rw [g_at_terminal c stop, g_at_terminal c (by omega : positiveCount (1 :: xs) ≤ r+1)]
  by_cases edge : positiveCount xs = r+1
  · have residualUnit : residual (1 :: xs) = residual xs := by simp [residual, shiftHeaps, heapXor]
    rw [g_slack_one c (by omega : positiveCount (1 :: xs) = (r+1)+1),
      g_slack_one c edge, residualUnit]
  rw [g_at_live c (by omega : r+1 < positiveCount (1 :: xs)),
    g_at_live c (by omega : r < positiveCount xs)]
  congr 1
  ext v
  simp only [mem_gOptions]
  have transport (ys : List Nat) (step : ys ∈ reductions xs) :
      g c (r+1) (1 :: ys) = g c r ys := by
    have smaller := reductions_sum_lt step
    exact g_pad_unit_near c r ys ((reductions_hardCount_le step).trans cap)
  constructor
  · rintro ⟨ys, step, rfl⟩
    simp only [reductions, List.range_one, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.mem_map] at step
    rcases step with rfl | ⟨ys, step, rfl⟩
    · obtain ⟨ws, p⟩ := unit_heap_exists (by omega : hardCount xs < positiveCount xs)
      have cut : 0 :: ws ∈ reductions (1 :: ws) := by simp [reductions]
      obtain ⟨zs, step, q⟩ := reductions_perm p.symm _ cut
      refine ⟨zs, step, ?_⟩
      rw [← transport zs step, g_perm c _ _ _ (List.Perm.cons 1 q.symm),
        g_perm c _ _ _ (List.Perm.swap 0 1 ws),
        g_perm c _ _ _ (List.Perm.cons 0 p.symm)]
    · exact ⟨ys, step, (transport ys step).symm⟩
  · rintro ⟨ys, step, rfl⟩
    exact ⟨1 :: ys, by simp [reductions, step], transport ys step⟩
termination_by xs.sum
decreasing_by assumption

theorem g_pad_units_near (c r t : Nat) (xs : List Nat) (cap : hardCount xs ≤ r+1) :
    g c (r+t) (List.replicate t 1 ++ xs) = g c r xs := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ, List.cons_append, Nat.add_succ,
      g_pad_unit_near c (r+t) _ (by rw [hardCount_unit_prefix]; omega), ih]

theorem g_pad_failure_zero :
    hardCount [2,2,2] = 1+2 ∧ g 0 1 [2,2,2] = 2 ∧ g 0 2 [1,2,2,2] = 3 := by
  exact ⟨rfl, by simpa only [g_zero] using two_excess_hard_heaps_padding_failure⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32768 in
theorem g_pad_failure_one :
    hardCount [2,2] = 0+2 ∧ g 1 0 [2,2] = 0 ∧ g 1 1 [1,2,2] = 1 := by
  decide +kernel

#print axioms g_pad_unit_near
#print axioms g_pad_units_near
#print axioms g_pad_failure_zero
#print axioms g_pad_failure_one

end GalesNim.Threshold.Boundary
