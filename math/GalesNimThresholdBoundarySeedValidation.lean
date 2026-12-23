module

public import GalesNimThresholdSeedCores
public import GalesNimThresholdBoundarySeedData

@[expose] public section
namespace GalesNim.Threshold.Boundary

def seedGuess (r : Nat) (xs : List Nat) : Nat :=
  let s := positiveCount xs-r
  let c := hardCount xs
  seedRead (seedKey xs) s (s+min r c-c)

def seedLocal (r : Nat) (xs : List Nat) : Bool :=
  let x := seedGuess r xs
  if positiveCount xs ≤ r then x==1
  else
    let values := (reductions xs).map (seedGuess r)
    (!values.contains x) && (List.range x).all values.contains

def seedRow (ys : List Nat) (s u : Nat) : Bool :=
  let c := ys.length
  if s ≤ u+c then
    let r := u+c-s
    let xs := List.replicate u 1 ++ ys
    seedLocal r xs && (decide (3*s ≤ ys.sum-c) || seedGuess r xs / 2 == heapXor ys / 2)
  else true

def seedGrid (ys : List Nat) : Bool :=
  (List.range 6).all fun s=>(List.range (s+1)).all (seedRow ys s)

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem check0 : ((seedCores 14).take 32).all seedGrid=true := by
  decide +kernel

private theorem check32 : (((seedCores 14).drop 32).take 32).all seedGrid=true := by
  decide +kernel

private theorem check64 : (((seedCores 14).drop 64).take 32).all seedGrid=true := by
  decide +kernel

private theorem check96 : (((seedCores 14).drop 96).take 32).all seedGrid=true := by
  decide +kernel

private theorem check128 : (((seedCores 14).drop 128).take 32).all seedGrid=true := by
  decide +kernel

private theorem check160 : (((seedCores 14).drop 160).take 32).all seedGrid=true := by
  decide +kernel

private theorem check192 : (((seedCores 14).drop 192).take 32).all seedGrid=true := by
  decide +kernel

private theorem check224 : (((seedCores 14).drop 224).take 32).all seedGrid=true := by
  decide +kernel

private theorem check256 : (((seedCores 14).drop 256).take 32).all seedGrid=true := by
  decide +kernel

private theorem check288 : (((seedCores 14).drop 288).take 32).all seedGrid=true := by
  decide +kernel

private theorem check320 : (((seedCores 14).drop 320).take 32).all seedGrid=true := by
  decide +kernel

private theorem check352 : (((seedCores 14).drop 352).take 32).all seedGrid=true := by
  decide +kernel

private theorem check384 : (((seedCores 14).drop 384).take 32).all seedGrid=true := by
  decide +kernel

private theorem check416 : (((seedCores 14).drop 416).take 32).all seedGrid=true := by
  decide +kernel

private theorem check448 : (((seedCores 14).drop 448).take 32).all seedGrid=true := by
  decide +kernel

private theorem check480 : ((seedCores 14).drop 480).all seedGrid=true := by
  decide +kernel

private theorem split_at {xs : List (List Nat)} {n : Nat}
    (l : (xs.take n).all seedGrid=true) (r : (xs.drop n).all seedGrid=true) :
    xs.all seedGrid=true := by
  rw [←List.take_append_drop n xs,List.all_append,l,r]
  rfl

theorem seedGrid_valid : (seedCores 14).all seedGrid=true := by
  apply split_at (n:=32) check0
  apply split_at (n:=32) check32
  rw [List.drop_drop,show 32+32=64 by rfl]
  apply split_at (n:=32) check64
  rw [List.drop_drop,show 64+32=96 by rfl]
  apply split_at (n:=32) check96
  rw [List.drop_drop,show 96+32=128 by rfl]
  apply split_at (n:=32) check128
  rw [List.drop_drop,show 128+32=160 by rfl]
  apply split_at (n:=32) check160
  rw [List.drop_drop,show 160+32=192 by rfl]
  apply split_at (n:=32) check192
  rw [List.drop_drop,show 192+32=224 by rfl]
  apply split_at (n:=32) check224
  rw [List.drop_drop,show 224+32=256 by rfl]
  apply split_at (n:=32) check256
  rw [List.drop_drop,show 256+32=288 by rfl]
  apply split_at (n:=32) check288
  rw [List.drop_drop,show 288+32=320 by rfl]
  apply split_at (n:=32) check320
  rw [List.drop_drop,show 320+32=352 by rfl]
  apply split_at (n:=32) check352
  rw [List.drop_drop,show 352+32=384 by rfl]
  apply split_at (n:=32) check384
  rw [List.drop_drop,show 384+32=416 by rfl]
  apply split_at (n:=32) check416
  rw [List.drop_drop,show 416+32=448 by rfl]
  apply split_at (n:=32) check448
  rw [List.drop_drop,show 448+32=480 by rfl]
  exact check480

#print axioms seedGrid_valid
end GalesNim.Threshold.Boundary
