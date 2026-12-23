module

public import GalesNimThresholdTwosData
public import GalesNimThresholdTwosMenu

@[expose] public section
namespace GalesNim.Threshold

/-- The sole moving entry in a 6-by-9 rectangle. -/
def twosFront (k u : Nat) : Nat :=
  if u=0 then 0 else if u=1 then (if k%2=0 then 4 else 3)
  else if k%2=0 then
    if u%2=0 then 13 else if u≤k+1 then 14 else 12
  else if u%2=1 then 15 else if u≤k+1 then 12 else 14

def twosCandidate (k u a b : Nat) : Nat :=
  if a=5 ∧ b=8 then twosFront k u
  else
    let i := 5*(k%2)+(if u<3 then u else if u%2=1 then 3 else 4)
    (twosCode i >>> (5*(9*a+b)))%32

private def options (k u a b : Nat) :=
  ((List.range a).map fun i=>twosCandidate k u i b) ++
  ((List.range b).map fun j=>twosCandidate k u a j) ++
  (twosCandidate k (u-1) a b ::
   (if 0<k then [twosCandidate (k-1) u a b,twosCandidate (k-1) (u-1) a b] else []))

private def checkValue (k u a b : Nat) : Bool :=
  let x := twosCandidate k u a b
  if twosLive u a b then
    let values := options k u a b
    (!values.contains x) && (List.range x).all values.contains
  else x==0

private def checkRow (k u : Nat) : Bool :=
  (List.range 6).all fun a=>(List.range 9).all fun b=>checkValue k u a b

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem pilot :
    (List.range 7).all (fun k=>(List.range 7).all (checkRow k))=true := by
  decide +kernel

private theorem options_iff {k u a b z : Nat} :
    z∈options k u a b ↔ z∈twosMenu twosCandidate k u a b := by
  by_cases h : 0<k <;> simp [options,twosMenu,h,or_comm,or_assoc,or_left_comm]

theorem pilot_rule {k u a b : Nat} (hk : k<7) (hu : u<7) (ha : a≤5) (hb : b≤8) :
    twosCandidate k u a b =
      if twosLive u a b then mex (twosMenu twosCandidate k u a b) else 0 := by
  have test := pilot
  simp only [checkRow,List.all_eq_true,List.mem_range] at test
  have hit := test k hk u hu a (by omega) b (by omega)
  split
  next live =>
    symm
    rw [mex_eq_iff]
    simpa [checkValue,live,List.all_eq_true,options_iff] using hit
  next stop =>
    simpa [checkValue,stop] using hit

#print axioms pilot_rule
end GalesNim.Threshold
