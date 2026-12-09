import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeAutomaticDecayPrecision
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeVisitCharges
open Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

/-! Automatic rational planning is compared to a reference radius whose
exact tail spends delta/6. Only visits and actual routing CXs are compared;
local provider lengths may depend on the requested accuracy. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (latticeDist)
open scoped Classical BigOperators

def latticeExactFormulaNumerator (d L R a b k : ℕ) (c t : ℚ) : ℝ :=
  let p := 2*(k+1)
  let S := latticeRetainedProfile d R (fun m => rationalDecay (m+1) a b)
  2^p*(p.factorial : ℝ)*(7/3 : ℝ)^(k*(p+1))*(L^d : ℕ)*(c : ℝ)*(1+S/2)*
    ((c : ℝ)*(1+S))^p*|(t : ℝ)|^(p+1)

private theorem profile_mono (d Q R : ℕ) (weight : ℕ → ℝ)
    (hw : ∀ m, 0 ≤ weight m) (hQR : Q ≤ R) :
    latticeRetainedProfile d Q weight ≤ latticeRetainedProfile d R weight := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro m hm
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1,(Finset.mem_Icc.mp hm).2.trans hQR⟩
  · intro m _ _
    exact mul_nonneg (Nat.cast_nonneg _) (hw m)

private theorem profile_factor_le (S U : ℝ) (hS : 0 ≤ S) (hU : 0 ≤ U)
    (hUS : U ≤ S+1) (p : ℕ) (hp : 0 < p) :
    (1+U/2)*(1+U)^p ≤ (3 : ℝ)^p*((1+S/2)*(1+S)^p) := by
  have hmass : 1+U/2 ≤ (3/2 : ℝ)*(1+S/2) := by linarith
  have hinc : 1+U ≤ 2*(1+S) := by linarith
  have hpower : (1+U)^p ≤ (2*(1+S))^p := by gcongr
  have hcoef : (3/2 : ℝ)*(2 : ℝ)^p ≤ (3 : ℝ)^p := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    have hn : (2 : ℝ)^n ≤ (3 : ℝ)^n := by gcongr; norm_num
    rw [pow_succ,pow_succ]
    linarith
  calc
    _ ≤ ((3/2 : ℝ)*(1+S/2))*(2*(1+S))^p :=
      mul_le_mul hmass hpower (by positivity) (by positivity)
    _ = ((3/2 : ℝ)*(2 : ℝ)^p)*((1+S/2)*(1+S)^p) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by positivity)

private theorem automatic_numerator_le (d L Q R a b k : ℕ) (c t delta : ℚ)
    (hb : 0 < b) (hc : 0 ≤ c) (hR : R ≤ L-1) (hQR : Q ≤ R) :
    (latticeFormulaNumeratorRat d L Q a b (automaticDecayBits d L c t delta) k c t : ℝ) ≤
      (3 : ℝ)^(2*(k+1))*latticeExactFormulaNumerator d L R a b k c t := by
  let p := 2*(k+1)
  let S := latticeRetainedProfile d R (fun m => rationalDecay (m+1) a b)
  let U := latticeRetainedProfile d Q
    (fun m => (certifiedDecayUpper (m+1) a b (automaticDecayBits d L c t delta) : ℝ))
  have hS : 0 ≤ S := Finset.sum_nonneg (fun m _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by positivity) _))
  have hweight (m : ℕ) : 0 ≤
      (certifiedDecayUpper (m+1) a b (automaticDecayBits d L c t delta) : ℝ) := by
    exact_mod_cast certifiedDecayUpper_nonneg (m+1) a b (automaticDecayBits d L c t delta)
  have hU : 0 ≤ U := Finset.sum_nonneg (fun m _ => mul_nonneg (Nat.cast_nonneg _) (hweight m))
  have hUS : U ≤ S+1 := by
    have h := (automaticDecayRetained_bounds d L R a b c t delta hb hR).2
    rw [latticeRetainedProfileRat_cast] at h
    exact (profile_mono d Q R _ hweight hQR).trans h
  have hp : 0 < p := by dsimp only [p]; omega
  have hfactor := profile_factor_le S U hS hU hUS p hp
  let K : ℝ := 2^p*(p.factorial : ℝ)*(7/3 : ℝ)^(k*(p+1))*(L^d : ℕ)*
    (c : ℝ)*(c : ℝ)^p*|(t : ℝ)|^(p+1)
  have hcR : 0 ≤ (c : ℝ) := by exact_mod_cast hc
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  calc
    _ = K*((1+U/2)*(1+U)^p) := by
      rw [latticeFormulaNumeratorRat_cast]
      dsimp only [K,U,p]
      rw [mul_pow]
      ring
    _ ≤ K*((3 : ℝ)^p*((1+S/2)*(1+S)^p)) := mul_le_mul_of_nonneg_left hfactor hK
    _ = _ := by
      dsimp only [K,S,p,latticeExactFormulaNumerator]
      rw [mul_pow]
      ring

/-- Exact-profile comparison uses a stricter delta/6 reference tail, while
both plans allocate delta/3 to the product-formula approximation. -/
theorem automaticResource_radius_segments (d L R a b k r0 : ℕ) (c t delta : ℚ)
    (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 < delta) (hR : R ≤ L-1) (hr0 : 0 < r0)
    (htail : |(t : ℝ)| *((L^d : ℕ)*(c : ℝ)*
      latticeTailProfile d L R (fun m => rationalDecay (m+1) a b)/2) ≤ (delta : ℝ)/6)
    (hformula : latticeExactFormulaNumerator d L R a b k c t/(r0 : ℝ)^(2*(k+1)) ≤
      (delta : ℝ)/3) :
    let W := automaticDecayBits d L c t delta
    let Ra := selectedLatticeCutoff d L a b W c t delta
    let ra := selectedLatticeSegments d L Ra a b W k c t delta
    Ra ≤ R ∧ ra ≤ 3*r0 := by
  let W := automaticDecayBits d L c t delta
  let Ra := selectedLatticeCutoff d L a b W c t delta
  let p := 2*(k+1)
  have hRa : Ra ≤ R := automaticDecayCutoff_le d L R a b c t delta hb hc hd hR htail
  refine ⟨hRa,?_⟩
  apply leastPositivePowerThreshold_minimal _ p (3*r0) (by dsimp only [p]; omega) (by omega)
  have hnum := automatic_numerator_le d L Ra R a b k c t delta hb hc hR hRa
  have hrR : 0 < (r0 : ℝ)^p := by exact pow_pos (by exact_mod_cast hr0) _
  have hbase : latticeExactFormulaNumerator d L R a b k c t ≤
      ((delta : ℝ)/3)*(r0 : ℝ)^p := (div_le_iff₀ hrR).mp hformula
  have hbound := hnum.trans (mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ (3 : ℝ)^p))
  have hdelta : 0 < (delta : ℝ) := by exact_mod_cast hd
  have hs : 3*(latticeFormulaNumeratorRat d L Ra a b W k c t : ℝ)/(delta : ℝ) ≤
      ((3*r0 : ℕ) : ℝ)^p := by
    apply (div_le_iff₀ hdelta).mpr
    push_cast
    rw [mul_pow]
    nlinarith only [hbound]
  exact_mod_cast hs

private theorem pair_length_mono (d L Q R : ℕ) (hQR : Q ≤ R) :
    (pairSeq d L Q).length ≤ (pairSeq d L R).length := by
  rw [(pairSeq_cutoff_perm R Q hQR).length_eq]
  exact List.length_filter_le _ _

private theorem pair_routing_mono (d L Q R : ℕ) (hQR : Q ≤ R) :
    pairRoutingSum d L Q ≤ pairRoutingSum d L R := by
  rw [pairRoutingSum,pairRoutingSum,
    ((pairSeq_cutoff_perm R Q hQR).map (fun e => latticeManhattan e.1 e.2-1)).sum_eq]
  have hs : ((pairSeq d L R).filter (fun e => decide (latticeDist e.1 e.2 ≤ Q))).Sublist
      (pairSeq d L R) := List.filter_sublist
  exact (hs.map (fun e => latticeManhattan e.1 e.2-1)).sum_le_sum (fun n _ => Nat.zero_le n)

/-- Counts concern the actual retained-position visits and their implemented
CX routing, without equating source-word orders at different radii. -/
theorem automaticResource_counts (d L R a b k r0 : ℕ) (c t delta : ℚ)
    (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 < delta) (hR : R ≤ L-1) (hr0 : 0 < r0)
    (htail : |(t : ℝ)| *((L^d : ℕ)*(c : ℝ)*
      latticeTailProfile d L R (fun m => rationalDecay (m+1) a b)/2) ≤ (delta : ℝ)/6)
    (hformula : latticeExactFormulaNumerator d L R a b k c t/(r0 : ℝ)^(2*(k+1)) ≤
      (delta : ℝ)/3) :
    let W := automaticDecayBits d L c t delta
    let Ra := selectedLatticeCutoff d L a b W c t delta
    let ra := selectedLatticeSegments d L Ra a b W k c t delta
    (originalVisits (latticeSourceSeq d L Ra).length k ra).length ≤
      3*(originalVisits (latticeSourceSeq d L R).length k r0).length ∧
    latticeCXVisitCharge d L Ra k ra ≤ 3*latticeCXVisitCharge d L R k r0 := by
  let W := automaticDecayBits d L c t delta
  let Ra := selectedLatticeCutoff d L a b W c t delta
  let ra := selectedLatticeSegments d L Ra a b W k c t delta
  have h := automaticResource_radius_segments d L R a b k r0 c t delta
    hb hc hd hR hr0 htail hformula
  change Ra ≤ R ∧ ra ≤ 3*r0 at h
  have hlen : (latticeSourceSeq d L Ra).length ≤ (latticeSourceSeq d L R).length := by
    simp only [latticeSourceSeq_length]
    exact Nat.add_le_add_left (pair_length_mono d L Ra R h.1) _
  have hrouting := pair_routing_mono d L Ra R h.1
  have hra : ra ≤ 3*r0 := h.2
  dsimp only
  constructor
  · rw [originalVisits_length,originalVisits_length]
    calc
      _ ≤ (3*r0)*(2*(latticeSourceSeq d L R).length*5^k) := by gcongr
      _ = _ := by ring
  · rw [latticeCXVisitCharge_eq,latticeCXVisitCharge_eq]
    calc
      _ ≤ 12*pairRoutingSum d L R*5^k*(3*r0) := by gcongr
      _ = _ := by ring

#print axioms latticeExactFormulaNumerator
#print axioms automaticResource_radius_segments
#print axioms automaticResource_counts
end TrotterLongRangeResearch
