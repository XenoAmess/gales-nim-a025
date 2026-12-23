module
public import GalesNimThresholdBoundaryPad
import all GalesNimThresholdTwosMenu

@[expose] public section
namespace GalesNim.Threshold.Boundary
open Finset

/-- Each extra two-heap raises the stopping threshold by one. -/
def repeatTwo (c r : Nat) (xs : List Nat) (k : Nat) : Nat :=
  g c (r+k) (List.replicate k 2 ++ xs)

/-- All option values except the move that lowers a repeated two to one. -/
def otherTwo (c r : Nat) (xs : List Nat) (k : Nat) : Finset Nat :=
  insert (repeatTwo c (r+1) xs k)
    (((reductions xs).map (fun ys => repeatTwo c r ys (k+1))).toFinset)

theorem repeat_stop (c r : Nat) (xs : List Nat) (k : Nat) (stop : positiveCount xs ≤ r) :
    repeatTwo c r xs k = c := by
  unfold repeatTwo
  apply g_at_terminal
  rw [positiveCount_repeat _ _ (by decide)]
  omega

theorem repeat_step (c r : Nat) (xs : List Nat) (k : Nat) (live : r < positiveCount xs) :
    repeatTwo c r xs (k+1) =
      mex (insert (repeatTwo c (r+1) (1::xs) k) (otherTwo c r xs k)) := by
  have count := positiveCount_repeat (k+1) 2 (by decide) xs
  have clear : g c (r+(k+1)) (0 :: (List.replicate k 2 ++ xs)) = repeatTwo c (r+1) xs k := by
    rw [g_zero_cons, repeatTwo, show r+(k+1) = r+1+k by omega]
  have lower : g c (r+(k+1)) (1 :: (List.replicate k 2 ++ xs)) =
      repeatTwo c (r+1) (1::xs) k := by
    rw [repeatTwo, show r+(k+1) = r+1+k by omega]
    exact g_perm _ _ _ _ List.perm_middle.symm
  rw [repeatTwo, g_at_live c (by omega)]
  apply congrArg mex
  ext v
  simp only [mem_gOptions, otherTwo, mem_insert, List.mem_toFinset, List.mem_map]
  rw [reductions_replicate_iff (fun _ _ p => by rw [g_perm c _ _ _ p])]
  simp only [Nat.add_sub_cancel]
  constructor
  · rintro (⟨_, t, small, eq⟩ | ⟨ys, move, eq⟩)
    · rcases (show t=0 ∨ t=1 by omega) with rfl | rfl
      · exact .inr (.inl (eq.symm.trans clear))
      · exact .inl (eq.symm.trans lower)
    · exact .inr (.inr ⟨ys, move, eq⟩)
  · rintro (rfl | rfl | ⟨ys, move, eq⟩)
    · exact .inl ⟨by omega, 1, by decide, lower⟩
    · exact .inl ⟨by omega, 0, by decide, clear⟩
    · exact .inr ⟨ys, move, eq⟩

theorem repeat_self (c r : Nat) (xs : List Nat) (k : Nat) (cap : hardCount xs ≤ r) :
    repeatTwo c (r+1) (1::xs) k = repeatTwo c r xs k := by
  have bound : hardCount (List.replicate k 2 ++ xs) ≤ r+k := by
    induction k with
    | zero => simpa using cap
    | succ k ih => simp [List.replicate_succ, hardCount]; omega
  unfold repeatTwo
  rw [g_perm c _ _ _ List.perm_middle, show r+1+k = r+k+1 by omega]
  exact g_pad_unit c (r+k) _ bound

#print axioms repeat_stop
#print axioms repeat_step
#print axioms repeat_self

end GalesNim.Threshold.Boundary
