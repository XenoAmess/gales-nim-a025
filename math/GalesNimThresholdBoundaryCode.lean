module
public import GalesNimThresholdBoundaryBox

@[expose] public section
namespace GalesNim.Threshold.Boundary
open Finset

/-- An order-independent address for a positive slot vector. The checker
does not assume injectivity, even on the finite box it inspects. -/
def slotCode : List Nat → Nat
  | [] => 0
  | x :: xs => 8^x + slotCode xs

theorem slotCode_perm {xs ys : List Nat} (p : xs.Perm ys) : slotCode xs = slotCode ys := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [slotCode,ih]
  | swap x y t => simp only [slotCode]; omega
  | trans _ _ h k => exact h.trans k

def slotGuess (buckets width stride offsets data k u : Nat) (xs : List Nat) : Nat :=
  let key := slotCode xs
  let delta := (offsets >>> (16*(key%buckets))) % 65536
  let addr := (key+delta)%width
  (data >>> (stride*addr + 4*k + 2*u))%4

theorem slotGuess_perm (buckets width stride offsets data k u : Nat)
    (xs ys : List Nat) (p : xs.Perm ys) :
    slotGuess buckets width stride offsets data k u xs =
      slotGuess buckets width stride offsets data k u ys := by
  unfold slotGuess
  rw [slotCode_perm p]

#print axioms slotCode_perm
#print axioms slotGuess_perm
end GalesNim.Threshold.Boundary
