module

public import GalesNimThresholdSectionBoundary
public import GalesNimThresholdOneNonunitRow

@[expose] public section
namespace GalesNim.Threshold

/-- Decrease one odd heap by one, leaving the other heaps in place. -/
inductive OddDrop : List Nat → List Nat → Prop
  | head (n : Nat) (xs : List Nat) : OddDrop ((2*n+1)::xs) ((2*n)::xs)
  | tail (x : Nat) {xs ys : List Nat} (h : OddDrop xs ys) : OddDrop (x::xs) (x::ys)

private theorem heapXor_half_cons (x : Nat) (xs : List Nat) :
    heapXor (x::xs)/2=x/2 ^^^ heapXor xs/2 :=
  Nat.xor_div_two

theorem OddDrop.band {xs ys : List Nat} (h : OddDrop xs ys) :
    heapXor ys/2=heapXor xs/2 := by
  induction h with
  | head n xs =>
    rw [heapXor_half_cons,heapXor_half_cons,
      show 2*n/2=n by omega,show (2*n+1)/2=n by omega]
  | tail x _ ih => simp only [heapXor_half_cons,ih]

theorem OddDrop.move {xs ys : List Nat} (h : OddDrop xs ys) :
    ys∈reductions xs := by
  induction h with
  | head n xs => simp [reductions,show 2*n<2*n+1 by omega]
  | tail x _ ih => simp [reductions,ih]

/-- A reduction preserving the higher xor bits drops an odd heap by one. -/
theorem same_band_move {xs ys : List Nat} (h : ys∈reductions xs)
    (eq : heapXor ys/2=heapXor xs/2) : OddDrop xs ys := by
  induction xs generalizing ys with
  | nil => simp [reductions] at h
  | cons x xs ih =>
    simp only [reductions,List.mem_append,List.mem_map,List.mem_range] at h
    rcases h with ⟨y,small,rfl⟩ | ⟨zs,move,rfl⟩
    · simp only [heapXor_half_cons] at eq
      have half : y/2=x/2 := xor_fixed_right_injective (heapXor xs/2) eq
      let n := x/2
      have odd : x=2*n+1 := by dsimp [n]; omega
      have even : y=2*n := by dsimp [n]; omega
      rw [odd,even]
      exact OddDrop.head n xs
    · simp only [heapXor_half_cons] at eq
      rw [Nat.xor_comm (x/2) (heapXor zs/2),Nat.xor_comm (x/2) (heapXor xs/2)] at eq
      exact OddDrop.tail x (ih move (xor_fixed_right_injective (x/2) eq))

private theorem flip_heap_xor_left (a b : Nat) :
    flipParity a ^^^ b=flipParity (a ^^^ b) := by
  simp only [flipParity_eq_xor_one,Nat.xor_assoc]
  rw [Nat.xor_comm 1 b]

private theorem flip_heap_xor_right (a b : Nat) :
    a ^^^ flipParity b=flipParity (a ^^^ b) := by
  simp only [flipParity_eq_xor_one,Nat.xor_assoc]

/-- A move changing the higher xor bits has a legal parity partner.
Their positions differ by one stone in the same heap. -/
theorem mate_move {xs ys : List Nat} (h : ys∈reductions xs)
    (diff : heapXor ys/2≠heapXor xs/2) :
    ∃ zs∈reductions xs, heapXor zs=flipParity (heapXor ys) ∧
      (zs∈reductions ys ∨ ys∈reductions zs) := by
  induction xs generalizing ys with
  | nil => simp [reductions] at h
  | cons x xs ih =>
    simp only [reductions,List.mem_append,List.mem_map,List.mem_range] at h
    rcases h with ⟨y,small,rfl⟩ | ⟨zs,move,rfl⟩
    · have half : y/2≠x/2 := by
        intro same
        exact diff (by simp only [heapXor_half_cons,same])
      have partner : flipParity y<x :=
        (below_even_flip (k:=x/2) (by omega : y<2*(x/2))).trans_le (by omega)
      refine ⟨flipParity y::xs,by simp [reductions,partner],flip_heap_xor_left _ _,?_⟩
      by_cases even : y%2=0
      · exact Or.inr (by simp [reductions,flipParity,even])
      · have lower : y-1<y := by omega
        exact Or.inl (by simp [reductions,flipParity,even,lower])
    · have sub : heapXor zs/2≠heapXor xs/2 := by
        intro same
        exact diff (by simp only [heapXor_half_cons,same])
      obtain ⟨ws,step,value,compare⟩ := ih move sub
      refine ⟨x::ws,by simp [reductions,step],?_ ,?_⟩
      · simp only [heapXor,value,flip_heap_xor_right]
      · rcases compare with lower | higher
        · exact Or.inl (by simp [reductions,lower])
        · exact Or.inr (by simp [reductions,higher])

#print axioms OddDrop.band
#print axioms OddDrop.move
#print axioms same_band_move
#print axioms mate_move

end GalesNim.Threshold
