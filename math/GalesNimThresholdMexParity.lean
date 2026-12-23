module

public import GalesNimThresholdMex

@[expose] public section
namespace GalesNim.Threshold

open Finset

/-- Exchange the two members of each adjacent pair (2k, 2k+1). -/
def flipParity (n : Nat) : Nat := if n % 2 = 0 then n + 1 else n - 1

theorem flipParity_twice (n : Nat) : flipParity (flipParity n) = n := by
  unfold flipParity
  split <;> split <;> omega

theorem below_even_flip {x k : Nat} (h : x < 2*k) : flipParity x < 2*k := by
  unfold flipParity
  split <;> omega

theorem mem_image_flipParity {A : Finset Nat} {x : Nat} :
    x ∈ A.image flipParity ↔ flipParity x ∈ A := by
  constructor
  · rintro h
    obtain ⟨z, hz, rfl⟩ := mem_image.mp h
    simpa only [flipParity_twice] using hz
  · intro h
    exact mem_image.mpr ⟨flipParity x, h, flipParity_twice x⟩

theorem image_flipParity_twice (A : Finset Nat) :
    (A.image flipParity).image flipParity = A := by
  ext x
  simp only [mem_image_flipParity, flipParity_twice]

/-- The mex update with one distinguished extra option. -/
def mexWith (A : Finset Nat) (v : Nat) : Nat := mex (insert v A)

theorem mexWith_not_mem (A : Finset Nat) (v : Nat) : mexWith A v ∉ A :=
  fun mem => mex_not_mem (insert v A) (mem_insert_of_mem mem)

private theorem mexWith_of_ne {A : Finset Nat} {v : Nat} (ne : v ≠ mex A) :
    mexWith A v = mex A := by
  exact mex_eq_iff.mpr ⟨by simpa [ne.symm] using mex_not_mem A,
    fun z hz => mem_insert_of_mem (mem_of_lt_mex hz)⟩

private theorem image_mex_of_single_missing {A : Finset Nat}
    (hit : flipParity (mex A) ∈ A) : mex (A.image flipParity) = flipParity (mex A) := by
  let a := mex A
  refine mex_eq_iff.mpr ⟨by simpa only [mem_image_flipParity, flipParity_twice] using mex_not_mem A, ?_⟩
  intro z below
  rw [mem_image_flipParity]
  change z < flipParity a at below
  by_cases small : z < 2*(a/2)
  · exact mem_of_lt_mex ((below_even_flip small).trans_le (by omega : 2*(a/2) ≤ a))
  · have eq : z = a := by unfold flipParity at below; split at below <;> omega
    simpa only [eq, a] using hit

private theorem mexWith_of_empty_pair (A : Finset Nat) (a v : Nat)
    (miss : a ∉ A) (partner : a+1 ∉ A)
    (before : ∀ z<a, z ∈ A) :
    mexWith A v = if v = a then a+1 else a := by
  by_cases same : v = a
  · subst v
    rw [ite_eq_left rfl]
    refine mex_eq_iff.mpr ⟨by simpa using partner, fun z hz => ?_⟩
    by_cases eq : z = a
    · simp [eq]
    · exact mem_insert_of_mem (before z (by omega))
  · rw [ite_eq_right same]
    refine mex_eq_iff.mpr ⟨by simpa [Ne.symm same] using miss, ?_⟩
    exact fun z hz => mem_insert_of_mem (before z hz)

/-- Three updates under alternating option sets related by the adjacent-pair
flip force the last two outputs to be partners. The first input is arbitrary. -/
theorem mex_parity_after_three (A : Finset Nat) (v : Nat) :
    mexWith A (mexWith (A.image flipParity) (mexWith A v)) =
      flipParity (mexWith (A.image flipParity) (mexWith A v)) := by
  let a := mex A
  by_cases hit : flipParity a ∈ A
  · have first : mexWith A v ≠ flipParity a := fun eq =>
      mexWith_not_mem A v (eq.symm ▸ hit)
    rw [mexWith_of_ne (v := mexWith A v) (by rwa [image_mex_of_single_missing hit])]
    rw [image_mex_of_single_missing hit, flipParity_twice, mexWith_of_ne]
    unfold flipParity
    split <;> omega
  · have ea : a % 2 = 0 := by
      by_contra h
      exact hit (mem_of_lt_mex (by change flipParity a < a; unfold flipParity; rw [ite_eq_right h]; omega))
    have swap : flipParity a = a+1 := by simp [flipParity, ea]
    have swap' : flipParity (a+1) = a := by rw [←swap, flipParity_twice]
    have lo (z : Nat) (hz : z < a) : z ∈ A := mem_of_lt_mex hz
    have loi (z : Nat) (h : z < a) : z ∈ A.image flipParity := by
      rw [mem_image_flipParity]
      have hh : a = 2*(a/2) := by omega
      exact lo _ (by rw [hh] at h ⊢; exact below_even_flip h)
    have miss : a ∉ A := mex_not_mem A
    have no : a+1 ∉ A := by rwa [swap] at hit
    have missi : a ∉ A.image flipParity := by rwa [mem_image_flipParity, swap]
    have noi : a+1 ∉ A.image flipParity := by rwa [mem_image_flipParity, swap']
    have ma (w : Nat) := mexWith_of_empty_pair A a w miss no lo
    have mb (w : Nat) := mexWith_of_empty_pair (A.image flipParity) a w missi noi loi
    rw [ma (mexWith (A.image flipParity) (mexWith A v)), mb (mexWith A v), ma v]
    split <;> simp [swap, swap']

#print axioms mex_parity_after_three
end GalesNim.Threshold
