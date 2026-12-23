module

public import GalesNimThresholdSeedValidation
public import GalesNimThresholdCompression

@[expose] public section
namespace GalesNim.Threshold

private theorem seed_rule {r : Nat} {xs : List Nat} (test : seedLocal r xs=true)
    (known : ∀ ys∈reductions xs, r<positiveCount xs → grundy r ys = seedGuess r ys) :
    grundy r xs = seedGuess r xs := by
  by_cases stop : positiveCount xs ≤ r
  · rw [grundy_at_terminal stop]
    symm
    simpa [seedLocal,stop] using test
  have live : r<positiveCount xs := by omega
  have mem (n : Nat) :
      n∈optionValues r xs ↔ n∈(reductions xs).map (seedGuess r) := by
    rw [mem_optionValues,List.mem_map]
    exact exists_congr fun y=>and_congr_right fun h=>by rw [known y h live]
  rw [grundy_at_live live,mex_eq_iff]
  simp only [mem]
  simpa [seedLocal,stop,List.all_eq_true] using test

private theorem seed_properties {ys : List Nat} (core : SeedCore ys) (u : Nat) :
    positiveCount (List.replicate u 1 ++ ys)=u+ys.length ∧
    hardCount (List.replicate u 1 ++ ys)=ys.length ∧
    seedKey (List.replicate u 1 ++ ys)=seedKey ys ∧
    (List.replicate u 1 ++ ys).sum=u+ys.sum := by
  have h : positiveCount ys=ys.length ∧ hardCount ys=ys.length := by
    induction ys with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs ih =>
      have large := core.2 x (by simp)
      have t := ih ⟨(List.pairwise_cons.mp core.1).2,fun z hz=>core.2 z (by simp [hz])⟩
      simp [positiveCount,hardCount,t.1,t.2,show x≠0 by omega,show 1<x by omega]
  induction u with
  | zero => simp [h.1,h.2]
  | succ u ih =>
    simp only [List.replicate_succ,List.cons_append,positiveCount,hardCount,seedKey,
      List.sum_cons,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2]
    simp
    omega

private theorem seed_point {ys : List Nat} (core : SeedCore ys)
    (small : ys.sum-ys.length≤14) (u t : Nat) (cap : t≤ys.length)
    (legal : t≤u+ys.length) (short : u+ys.length-t≤5) :
    seedLocal t (List.replicate u 1 ++ ys) = true ∧
      (ys.sum-ys.length < 3*(u+ys.length-t) →
        seedGuess t (List.replicate u 1 ++ ys)/2 = heapXor ys/2) := by
  have grid := seedGrid_valid
  simp only [List.all_eq_true,seedGrid,List.mem_range] at grid
  have row := grid ys (mem_seedCores.mpr ⟨core,small⟩) (u+ys.length-t)
    (by omega) u (by omega)
  simp only [seedRow,ite_eq_left (show u+ys.length-t≤u+ys.length by omega),
    show u+ys.length-(u+ys.length-t)=t by omega,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,beq_iff_eq] at row
  exact ⟨row.1, fun lo=>row.2.resolve_left (by omega)⟩

/-- The packed lookup may be arbitrary. Its checked local equations
on complete canonical representatives determine every value in the band. -/
theorem seed_verified (r : Nat) (xs : List Nat) (legal : r≤positiveCount xs)
    (short : positiveCount xs-r≤5) (small : xs.sum-positiveCount xs≤14) :
    grundy r xs = seedGuess r xs ∧
      (xs.sum-positiveCount xs < 3*(positiveCount xs-r) →
        grundy r xs/2=heapXor xs/2) := by
  obtain ⟨ys,u,t,core,cap,val,band,excess,slack,live,hc,ct,key⟩ :=
    seed_normalize r xs legal
  have facts := seed_properties core u
  have fit := seed_point core (by omega) u t cap live (by omega)
  have eq : seedGuess r xs=seedGuess t (List.replicate u 1 ++ ys) := by
    unfold seedGuess
    simp only [facts.1,facts.2.1,facts.2.2.1,←key,←hc,slack,←ct,min_eq_left cap]
  have wt := halfWeight_excess xs
  have bound : (List.replicate u 1 ++ ys).sum ≤ xs.sum := by omega
  have answer := seed_rule fit.1 (by
    intro zs step alive
    have a := reductions_positive_count_ge step
    have b := reductions_positive_count_le step
    have c := reductions_sum_lt step
    exact (seed_verified t zs (by omega) (by omega) (by omega)).1)
  rw [val,answer,eq,band]
  exact ⟨rfl, fun lo=>fit.2 (by omega)⟩
termination_by xs.sum
decreasing_by omega

#print axioms seed_verified
end GalesNim.Threshold
