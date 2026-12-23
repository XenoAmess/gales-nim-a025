module
public import GalesNimThresholdBoundaryHigh

@[expose] public section
namespace GalesNim.Threshold.Boundary

/-- Zero padding propagates from the boundary to every live board. -/
theorem value_zero_pad {B : List Nat → Option Nat} (zeros : ∀ xs, B (0::xs) = B xs)
    (r : Nat) (xs : List Nat) : value r B (0::xs) = value r B xs := by
  have count : positiveCount (0::xs) = positiveCount xs := by simp [positiveCount]
  by_cases stop : positiveCount xs ≤ r
  · rw [value_stop B (count.symm ▸ stop), value_stop B stop, zeros]
  rw [value_live B (by omega : r < positiveCount (0::xs)), value_live B (by omega)]
  apply congrArg some
  apply congrArg mex
  ext v
  simp only [mem_values, reductions, List.range_zero, List.map_nil, List.nil_append, List.mem_map]
  constructor
  · rintro ⟨_,⟨ys,move,rfl⟩,h⟩
    exact ⟨ys,move,(value_zero_pad zeros r ys).symm.trans h⟩
  · rintro ⟨ys,move,h⟩
    exact ⟨0::ys,⟨ys,move,rfl⟩,(value_zero_pad zeros r ys).trans h⟩
termination_by xs.sum
decreasing_by all_goals exact reductions_sum_lt ‹_›

/-- Both elements of the ordinary xor pair occur in adjacent rows. -/
theorem value_pair {r : Nat} {B : List Nat → Option Nat}
    (symm : ∀ {xs ys : List Nat}, xs.Perm ys → B xs = B ys)
    (zeros : ∀ xs, B (0::xs) = B xs) {xs : List Nat}
    (ready : r + halfWeight xs < positiveCount xs) :
    ∃ u v : Nat, value r B xs = some u ∧ value r B (1::xs) = some v ∧
      u/2 = heapXor xs/2 ∧ v/2 = heapXor xs/2 ∧ u ≠ v := by
  have next : r + halfWeight (1::xs) < positiveCount (1::xs) := by
    simp [positiveCount,halfWeight,halfCost]
    omega
  obtain ⟨u,vu,hu⟩ := boundary_high symm ready
  obtain ⟨v,vv,hv⟩ := boundary_high symm next
  rw [heapXor,unit_xor_pair] at hv
  refine ⟨u,v,vu,vv,hu,hv,?_⟩
  have live : r < positiveCount (1::xs) := by omega
  rw [value_live B live] at vv
  have child : u ∈ values r B (1::xs) :=
    mem_values.mpr ⟨0::xs,by simp [reductions],(value_zero_pad zeros r xs).trans vu⟩
  intro eq
  exact mex_not_mem _ ((eq.trans (Option.some.inj vv).symm) ▸ child)

theorem value_pair_const (c : Option Nat) {r : Nat} {xs : List Nat}
    (ready : r + halfWeight xs < positiveCount xs) :
    ∃ u v : Nat, value r (fun _ => c) xs = some u ∧ value r (fun _ => c) (1::xs) = some v ∧
      u/2 = heapXor xs/2 ∧ v/2 = heapXor xs/2 ∧ u ≠ v :=
  value_pair (B := fun _ => c) (fun _ => rfl) (fun _ => rfl) ready

theorem value_two_general {r : Nat} {B : List Nat → Option Nat}
    (symm : ∀ {xs ys : List Nat}, xs.Perm ys → B xs = B ys)
    (zeros : ∀ xs, B (0::xs) = B xs) {xs : List Nat}
    (ready : r + halfWeight xs < positiveCount xs) :
    value r B (1::1::xs) = value r B xs := by
  obtain ⟨u,v,vu,vv,hu,hv,ne⟩ := value_pair symm zeros ready
  have next : r + halfWeight (1::xs) < positiveCount (1::xs) := by
    simp [positiveCount,halfWeight,halfCost]
    omega
  obtain ⟨v',w,vv',vw,_,hw,ne'⟩ := value_pair symm zeros next
  have same := Option.some.inj (vv.symm.trans vv')
  rw [heapXor,unit_xor_pair] at hw
  rw [vw,vu,show w=u by omega]

theorem value_two (c : Option Nat) {r : Nat} {xs : List Nat}
    (ready : r + halfWeight xs < positiveCount xs) :
    value r (fun _ => c) (1::1::xs) = value r (fun _ => c) xs :=
  value_two_general (B := fun _ => c) (fun _ => rfl) (fun _ => rfl) ready

theorem value_hit_general {r : Nat} {B : List Nat → Option Nat}
    (symm : ∀ {xs ys : List Nat}, xs.Perm ys → B xs = B ys)
    (zeros : ∀ xs, B (0::xs) = B xs) {xs : List Nat}
    (ready : r + halfWeight xs < positiveCount xs) :
    value r B xs = some (heapXor xs) ∨ value r B (1::xs) = some (heapXor xs) := by
  obtain ⟨u,v,vu,vv,hu,hv,ne⟩ := value_pair symm zeros ready
  rcases pair_exhaustion hu hv ne with left | right
  · exact Or.inl (vu.trans (congrArg some left.symm))
  · exact Or.inr (vv.trans (congrArg some right.symm))

theorem value_hit (c : Option Nat) {r : Nat} {xs : List Nat}
    (ready : r + halfWeight xs < positiveCount xs) :
    value r (fun _ => c) xs = some (heapXor xs) ∨
      value r (fun _ => c) (1::xs) = some (heapXor xs) :=
  value_hit_general (B := fun _ => c) (fun _ => rfl) (fun _ => rfl) ready

#print axioms value_zero_pad
#print axioms value_pair
#print axioms value_pair_const
#print axioms value_two_general
#print axioms value_two
#print axioms value_hit_general
#print axioms value_hit
end GalesNim.Threshold.Boundary
