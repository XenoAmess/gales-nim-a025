module

public import GalesNimThresholdPairRegion
public import GalesNimThresholdOddSquare

@[expose] public section
namespace GalesNim.Threshold

variable {r : Nat} {xs ys zs : List Nat}

private theorem light_clear (all : halfWeight ys=0) (move : zs∈reductions ys) :
    positiveCount zs<positiveCount ys := by
  induction ys generalizing zs with
  | nil => simp [reductions] at move
  | cons x ys ih =>
    simp only [halfWeight,halfCost] at all
    simp only [reductions, List.mem_append, List.mem_map, List.mem_range] at move
    rcases move with ⟨v,lt,rfl⟩|⟨ws,next,rfl⟩
    · have : x=1 := by split at all <;> omega
      simp [positiveCount,this,show v=0 by omega]
    · have sub := ih (by omega) next
      simp only [positiveCount]
      omega

private theorem link_live (live : r<positiveCount xs)
    (ready : r+halfWeight ys≤positiveCount ys)
    (step : zs∈reductions xs) (link : zs∈reductions ys) : r<positiveCount ys := by
  by_contra! stop
  have := light_clear (by omega) link
  have := reductions_positive_count_ge step
  omega

/-- A local certificate for the ordinary xor pair. Terminal states are
included only when the remaining heaps have zero weight. -/
def thresholdPairs (r : Nat) : PairRegion (List Nat) where
  edge xs ys := r<positiveCount xs ∧ ys∈reductions xs
  rank xs := xs.sum
  value := grundy r
  menu xs := if r<positiveCount xs then optionValues r xs else ∅
  label xs := heapXor xs/2
  good xs := r+halfWeight xs≤positiveCount xs
  down h := reductions_sum_lt h.2
  rule xs := by
    split
    · exact grundy_at_live (by assumption)
    · rw [grundy_at_terminal (by omega : positiveCount xs≤r)]
      exact (mex_eq_zero_iff _ |>.mpr (by simp)).symm
  options xs v := by
    by_cases h : r<positiveCount xs <;> simp [h,mem_optionValues]
  retain ready h ne := by
    have := halfWeight_move h.2 ne
    omega
  cover := by
    intro xs ready k hk
    have live : r<positiveCount xs := by
      by_contra! stop
      have := terminal_high (xs:=xs) (by omega)
      omega
    obtain ⟨ys,move,val⟩ := reductions_xor_covers (v:=2*k) (xs:=xs) (by omega)
    have diff : heapXor ys/2≠heapXor xs/2 := by omega
    obtain ⟨zs,other,mate,link⟩ := mate_move move diff
    have eq : heapXor zs/2=k := by unfold flipParity at mate; split at mate <;> omega
    refine ⟨ys,zs,⟨live,move⟩,⟨live,other⟩,by omega,eq,?_⟩
    rcases link with sub|sub
    · have := halfWeight_move move diff
      exact .inl ⟨link_live live (by omega) other sub,sub⟩
    · have := halfWeight_move other (by omega)
      exact .inr ⟨link_live live (by omega) move sub,sub⟩
  meet := by
    intro xs ys zs ready l h ly lz
    have left := same_band_move l.2 ly
    have right := same_band_move h.2 lz
    rcases odd_square left right with p|⟨ws,f,g,le,big⟩
    · exact .inl (grundy_perm _ _ _ p)
    have y := reductions_positive_count_ge l.2
    have z := reductions_positive_count_ge h.2
    exact .inr ⟨ws,⟨by omega,f.move⟩,⟨by omega,g.move⟩,by omega,f.band.trans ly⟩

/-- From the weighted cutoff on, only bit zero can differ from ordinary Nim. -/
theorem grundy_high_xor (r : Nat) (xs : List Nat)
    (ready : r+halfWeight xs≤positiveCount xs) :
    grundy r xs / 2 = heapXor xs / 2 :=
  (thresholdPairs r).high xs ready

theorem grundy_half_flip (r : Nat) (xs : List Nat)
    (ready : r+halfWeight xs≤positiveCount xs) :
    grundy r (1::xs) = flipParity (grundy r xs) := by
  have a := grundy_high_xor r xs ready
  have b := grundy_high_xor r (1::xs) (by simp [positiveCount,halfWeight,halfCost]; omega)
  rw [heapXor,unit_xor_pair] at b
  have ne : grundy r (1::xs) ≠ grundy r xs := by
    rw [←grundy_zero_cons r xs]
    exact distinct_live_child (by simp [positiveCount]; omega) (by simp [reductions])
  unfold flipParity
  split <;> omega

theorem grundy_half_two (r : Nat) (xs : List Nat)
    (ready : r+halfWeight xs≤positiveCount xs) :
    grundy r (1::1::xs)=grundy r xs := by
  rw [grundy_half_flip r (1::xs) (by simp [positiveCount,halfWeight,halfCost]; omega),
    grundy_half_flip r xs ready,flipParity_twice]

/-- Uniform threshold at most D, also when D=0. -/
theorem grundy_excess_two (r : Nat) (xs : List Nat)
    (ready : r+(xs.sum-positiveCount xs)≤positiveCount xs) :
    grundy r (1::1::xs)=grundy r xs :=
  grundy_half_two r xs (by have := halfWeight_excess xs; omega)

#print axioms grundy_high_xor
#print axioms grundy_half_flip
#print axioms grundy_half_two
#print axioms grundy_excess_two

end GalesNim.Threshold
