import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeEnvelopeSelection
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeAutomaticResourceComparison
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeLogExpDecay
open Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

/-! Resource comparison for the actual envelope selector. Accuracy of its
pointwise envelope is consumed at the fixed automatic mesh; no particular
decay implementation or comparison of noncommutative source orders is used. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (latticeDist)
open Qatlib.Foundations.IntervalArith.IntervalOps
open scoped Classical BigOperators

private theorem capacity_sum (d D : ℕ) :
    (∑ m ∈ Finset.Icc 1 D, latticeShellCapacity d m) = (2*D+1)^d-1 := by
  induction D with
  | zero => simp [latticeShellCapacity]
  | succ D ih =>
    rw [Finset.sum_Icc_succ_top (by omega),ih]
    have hp : 1 ≤ (2*D+1)^d := Nat.one_le_pow _ _ (by omega)
    have hq : (2*D+1)^d ≤ (2*(D+1)+1)^d := by gcongr; omega
    have he : 2*(D+1)-1=2*D+1 := by omega
    simp only [latticeShellCapacity,he]
    omega

private theorem window_excess (d D lo hi a b W : ℕ) (upper : ℕ → ℚ)
    (hexcess : ∀ base, 0 < base → (upper base : ℝ)-rationalDecay base a b ≤ (unit W : ℝ))
    (hlo : 1 ≤ lo) (hhi : hi ≤ D) :
    (∑ m ∈ Finset.Icc lo hi, (latticeShellCapacity d m : ℝ)*
      ((upper (m+1) : ℝ)-rationalDecay (m+1) a b)) ≤
      (((2*D+1)^d-1 : ℕ) : ℝ)/(2 : ℝ)^W := by
  have hs : Finset.Icc lo hi ⊆ Finset.Icc 1 D := by
    intro m hm
    exact Finset.mem_Icc.mpr ⟨hlo.trans (Finset.mem_Icc.mp hm).1,
      (Finset.mem_Icc.mp hm).2.trans hhi⟩
  have hcap : (∑ m ∈ Finset.Icc lo hi, (latticeShellCapacity d m : ℝ)) ≤
      (((2*D+1)^d-1 : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ m ∈ Finset.Icc 1 D, (latticeShellCapacity d m : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _)
      _ = _ := by exact_mod_cast capacity_sum d D
  calc
    _ ≤ ∑ m ∈ Finset.Icc lo hi, (latticeShellCapacity d m : ℝ)*(1/(2 : ℝ)^W) := by
      apply Finset.sum_le_sum
      intro m _
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simpa only [unit,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using
        hexcess (m+1) (Nat.succ_pos m)
    _ = (∑ m ∈ Finset.Icc lo hi, (latticeShellCapacity d m : ℝ))*(1/(2 : ℝ)^W) := by
      rw [Finset.sum_mul]
    _ ≤ (((2*D+1)^d-1 : ℕ) : ℝ)*(1/(2 : ℝ)^W) :=
      mul_le_mul_of_nonneg_right hcap (by positivity)
    _ = _ := by ring

private theorem mass_mesh (d L : ℕ) (c t delta : ℚ) :
    ((((2*(L-1)+1)^d-1 : ℕ) : ℝ)/(2 : ℝ)^automaticDecayBits d L c t delta) ≤ 1 := by
  let C := (2*(L-1)+1)^d-1
  have hm := ceilLog2AtLeastOne_sound ((C+1 : ℕ) : ℚ)
  have hw : ceilLog2AtLeastOne ((C+1 : ℕ) : ℚ) ≤ automaticDecayBits d L c t delta :=
    le_max_left _ _
  have hp : (2 : ℚ)^ceilLog2AtLeastOne ((C+1 : ℕ) : ℚ) ≤
      (2 : ℚ)^automaticDecayBits d L c t delta := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) hw
  have hC : (C : ℚ) ≤ (2 : ℚ)^automaticDecayBits d L c t delta :=
    (show (C : ℚ) ≤ ((C+1 : ℕ) : ℚ) by exact_mod_cast Nat.le_succ C).trans (hm.trans hp)
  apply (div_le_iff₀ (by positivity)).mpr
  simpa only [one_mul] using
    (show (C : ℝ) ≤ (2 : ℝ)^automaticDecayBits d L c t delta from by exact_mod_cast hC)

private theorem tail_mesh (d L : ℕ) (c t delta : ℚ) (hd : 0 < delta) :
    |t| *(L^d : ℕ)*c*(((2*(L-1)+1)^d-1 : ℕ) : ℚ)/
      (2 : ℚ)^automaticDecayBits d L c t delta ≤ delta/3 := by
  let C := (2*(L-1)+1)^d-1
  let x := 3*|t| *(L^d : ℕ)*c*(C : ℚ)/delta
  have ht := (le_max_right (1 : ℚ) x).trans (ceilLog2AtLeastOne_sound (max 1 x))
  have hw : ceilLog2AtLeastOne (max 1 x) ≤ automaticDecayBits d L c t delta := le_max_right _ _
  have hp : (2 : ℚ)^ceilLog2AtLeastOne (max 1 x) ≤
      (2 : ℚ)^automaticDecayBits d L c t delta := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) hw
  have h := (div_le_iff₀ hd).mp (ht.trans hp)
  apply (div_le_iff₀ (by positivity)).mpr
  dsimp only [x,C] at h
  nlinarith

theorem envelopeResource_retained_le (d L R a b : ℕ) (upper : ℕ → ℚ) (c t delta : ℚ)
    (hexcess : ∀ base, 0 < base → (upper base : ℝ)-rationalDecay base a b ≤
      (unit (automaticDecayBits d L c t delta) : ℝ)) (hR : R ≤ L-1) :
    (envelopeRetainedProfileRat d R upper : ℝ) ≤
      latticeRetainedProfile d R (fun m => rationalDecay (m+1) a b)+1 := by
  have h := (window_excess d (L-1) 1 R a b (automaticDecayBits d L c t delta) upper
    hexcess (le_refl _) hR).trans (mass_mesh d L c t delta)
  rw [envelopeRetainedProfileRat_cast]
  dsimp only [latticeRetainedProfile]
  simp only [mul_sub,Finset.sum_sub_distrib] at h
  linarith

theorem envelopeResource_tail_le (d L R a b : ℕ) (upper : ℕ → ℚ) (c t delta : ℚ)
    (hexcess : ∀ base, 0 < base → (upper base : ℝ)-rationalDecay base a b ≤
      (unit (automaticDecayBits d L c t delta) : ℝ))
    (hc : 0 ≤ c) (hd : 0 < delta) (_hR : R ≤ L-1) :
    |(t : ℝ)| *((L^d : ℕ)*(c : ℝ)*(envelopeTailProfileRat d L R upper : ℝ)/2) ≤
      |(t : ℝ)| *((L^d : ℕ)*(c : ℝ)*
        latticeTailProfile d L R (fun m => rationalDecay (m+1) a b)/2)+(delta : ℝ)/6 := by
  have h := window_excess d (L-1) (R+1) (L-1) a b (automaticDecayBits d L c t delta)
    upper hexcess (by omega) (le_refl _)
  rw [envelopeTailProfileRat_cast]
  dsimp only [latticeTailProfile]
  simp only [mul_sub,Finset.sum_sub_distrib] at h
  have hcR : 0 ≤ (c : ℝ) := by exact_mod_cast hc
  have hscale := mul_le_mul_of_nonneg_left h
    (show 0 ≤ |(t : ℝ)| *(L^d : ℕ)*(c : ℝ)/2 by positivity)
  have hmesh : |(t : ℝ)| *(L^d : ℕ)*(c : ℝ)*
      (((2*(L-1)+1)^d-1 : ℕ) : ℝ)/(2 : ℝ)^automaticDecayBits d L c t delta ≤
        (delta : ℝ)/3 := by exact_mod_cast tail_mesh d L c t delta hd
  have hhalf : (|(t : ℝ)| *(L^d : ℕ)*(c : ℝ)/2)*
      ((((2*(L-1)+1)^d-1 : ℕ) : ℝ)/(2 : ℝ)^automaticDecayBits d L c t delta) ≤
        (delta : ℝ)/6 := by
    calc
      _ = (|(t : ℝ)| *(L^d : ℕ)*(c : ℝ)*
          (((2*(L-1)+1)^d-1 : ℕ) : ℝ)/(2 : ℝ)^automaticDecayBits d L c t delta)/2 := by ring
      _ ≤ ((delta : ℝ)/3)/2 := div_le_div_of_nonneg_right hmesh (by norm_num)
      _ = _ := by ring
  have hdiff := hscale.trans hhalf
  rw [mul_sub] at hdiff
  convert sub_le_iff_le_add.mp hdiff using 1 <;> ring

private theorem profile_mono (d Q R : ℕ) (upper : ℕ → ℚ)
    (hnonneg : ∀ base, 0 < base → 0 ≤ upper base) (hQR : Q ≤ R) :
    (envelopeRetainedProfileRat d Q upper : ℝ) ≤ (envelopeRetainedProfileRat d R upper : ℝ) := by
  rw [envelopeRetainedProfileRat_cast,envelopeRetainedProfileRat_cast]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro m hm
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1,(Finset.mem_Icc.mp hm).2.trans hQR⟩
  · intro m _ _
    apply mul_nonneg (Nat.cast_nonneg _)
    change 0 ≤ (upper (m+1) : ℝ)
    exact_mod_cast hnonneg (m+1) (Nat.succ_pos m)

private theorem profile_factor (S U : ℝ) (hS : 0 ≤ S) (hU : 0 ≤ U)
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

private theorem numerator_le (d L Q R a b k : ℕ) (upper : ℕ → ℚ) (c t delta : ℚ)
    (hnonneg : ∀ base, 0 < base → 0 ≤ upper base)
    (hexcess : ∀ base, 0 < base → (upper base : ℝ)-rationalDecay base a b ≤
      (unit (automaticDecayBits d L c t delta) : ℝ))
    (hc : 0 ≤ c) (hR : R ≤ L-1) (hQR : Q ≤ R) :
    (envelopeFormulaNumeratorRat d L Q k upper c t : ℝ) ≤
      (3 : ℝ)^(2*(k+1))*latticeExactFormulaNumerator d L R a b k c t := by
  let p := 2*(k+1)
  let S := latticeRetainedProfile d R (fun m => rationalDecay (m+1) a b)
  let U := (envelopeRetainedProfileRat d Q upper : ℝ)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun m _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by positivity) _))
  have hU : 0 ≤ U := by
    rw [show U=(envelopeRetainedProfileRat d Q upper : ℝ) from rfl,envelopeRetainedProfileRat_cast]
    exact Finset.sum_nonneg (fun m _ => mul_nonneg (Nat.cast_nonneg _)
      (by change 0 ≤ (upper (m+1) : ℝ); exact_mod_cast hnonneg (m+1) (Nat.succ_pos m)))
  have hUS : U ≤ S+1 := (profile_mono d Q R upper hnonneg hQR).trans
    (envelopeResource_retained_le d L R a b upper c t delta hexcess hR)
  have hfactor := profile_factor S U hS hU hUS p (by dsimp only [p]; omega)
  let K : ℝ := 2^p*(p.factorial : ℝ)*(7/3 : ℝ)^(k*(p+1))*(L^d : ℕ)*
    (c : ℝ)*(c : ℝ)^p*|(t : ℝ)|^(p+1)
  have hcR : 0 ≤ (c : ℝ) := by exact_mod_cast hc
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  calc
    _ = K*((1+U/2)*(1+U)^p) := by
      rw [envelopeFormulaNumeratorRat_cast]
      dsimp only [K,U,p]
      rw [envelopeRetainedProfileRat_cast,mul_pow]
      ring
    _ ≤ K*((3 : ℝ)^p*((1+S/2)*(1+S)^p)) := mul_le_mul_of_nonneg_left hfactor hK
    _ = _ := by
      dsimp only [K,S,p,latticeExactFormulaNumerator]
      rw [mul_pow]
      ring

theorem envelopeResource_radius_segments (d L R a b k r0 : ℕ) (upper : ℕ → ℚ) (c t delta : ℚ)
    (hnonneg : ∀ base, 0 < base → 0 ≤ upper base)
    (hexcess : ∀ base, 0 < base → (upper base : ℝ)-rationalDecay base a b ≤
      (unit (automaticDecayBits d L c t delta) : ℝ))
    (hc : 0 ≤ c) (hd : 0 < delta) (hR : R ≤ L-1) (hr0 : 0 < r0)
    (htail : |(t : ℝ)| *((L^d : ℕ)*(c : ℝ)*
      latticeTailProfile d L R (fun m => rationalDecay (m+1) a b)/2) ≤ (delta : ℝ)/6)
    (hformula : latticeExactFormulaNumerator d L R a b k c t/(r0 : ℝ)^(2*(k+1)) ≤ (delta : ℝ)/3) :
    let Ra := envelopeLatticeCutoff d L upper c t delta
    let ra := envelopeLatticeSegments d L Ra k upper c t delta
    Ra ≤ R ∧ ra ≤ 3*r0 := by
  let Ra := envelopeLatticeCutoff d L upper c t delta
  let p := 2*(k+1)
  have hRa : Ra ≤ R := by
    apply envelopeLatticeCutoff_minimal d L R upper c t delta hR
    have ht := envelopeResource_tail_le d L R a b upper c t delta hexcess hc hd hR
    have hs : |(t : ℝ)| *((L^d : ℕ)*(c : ℝ)*(envelopeTailProfileRat d L R upper : ℝ)/2) ≤
        (delta : ℝ)/3 := by linarith
    exact_mod_cast hs
  refine ⟨hRa,?_⟩
  apply leastPositivePowerThreshold_minimal _ p (3*r0) (by dsimp only [p]; omega) (by omega)
  have hn := numerator_le d L Ra R a b k upper c t delta hnonneg hexcess hc hR hRa
  have hrR : 0 < (r0 : ℝ)^p := pow_pos (by exact_mod_cast hr0) _
  have hbase : latticeExactFormulaNumerator d L R a b k c t ≤
      ((delta : ℝ)/3)*(r0 : ℝ)^p := (div_le_iff₀ hrR).mp hformula
  have hbound := hn.trans (mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ (3 : ℝ)^p))
  have hdelta : 0 < (delta : ℝ) := by exact_mod_cast hd
  have hs : 3*(envelopeFormulaNumeratorRat d L Ra k upper c t : ℝ)/(delta : ℝ) ≤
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

theorem envelopeResource_counts (d L R a b k r0 : ℕ) (upper : ℕ → ℚ) (c t delta : ℚ)
    (hnonneg : ∀ base, 0 < base → 0 ≤ upper base)
    (hexcess : ∀ base, 0 < base → (upper base : ℝ)-rationalDecay base a b ≤
      (unit (automaticDecayBits d L c t delta) : ℝ))
    (hc : 0 ≤ c) (hd : 0 < delta) (hR : R ≤ L-1) (hr0 : 0 < r0)
    (htail : |(t : ℝ)| *((L^d : ℕ)*(c : ℝ)*
      latticeTailProfile d L R (fun m => rationalDecay (m+1) a b)/2) ≤ (delta : ℝ)/6)
    (hformula : latticeExactFormulaNumerator d L R a b k c t/(r0 : ℝ)^(2*(k+1)) ≤ (delta : ℝ)/3) :
    let Ra := envelopeLatticeCutoff d L upper c t delta
    let ra := envelopeLatticeSegments d L Ra k upper c t delta
    (originalVisits (latticeSourceSeq d L Ra).length k ra).length ≤
      3*(originalVisits (latticeSourceSeq d L R).length k r0).length ∧
    latticeCXVisitCharge d L Ra k ra ≤ 3*latticeCXVisitCharge d L R k r0 := by
  let Ra := envelopeLatticeCutoff d L upper c t delta
  let ra := envelopeLatticeSegments d L Ra k upper c t delta
  have h := envelopeResource_radius_segments d L R a b k r0 upper c t delta
    hnonneg hexcess hc hd hR hr0 htail hformula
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

/-- The actual finite log/exp generator closes the envelope premises. -/
theorem logexpResource_radius_segments (d L R a b k r0 : ℕ) (c t delta : ℚ)
    (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 < delta) (hR : R ≤ L-1) (hr0 : 0 < r0)
    (htail : |(t : ℝ)| *((L^d : ℕ)*(c : ℝ)*
      latticeTailProfile d L R (fun m => rationalDecay (m+1) a b)/2) ≤ (delta : ℝ)/6)
    (hformula : latticeExactFormulaNumerator d L R a b k c t/(r0 : ℝ)^(2*(k+1)) ≤ (delta : ℝ)/3) :
    let W := automaticDecayBits d L c t delta
    let upper := fun base => logExpDecayUpper base a b W
    let Ra := envelopeLatticeCutoff d L upper c t delta
    let ra := envelopeLatticeSegments d L Ra k upper c t delta
    Ra ≤ R ∧ ra ≤ 3*r0 := by
  exact envelopeResource_radius_segments d L R a b k r0
    (fun base => logExpDecayUpper base a b (automaticDecayBits d L c t delta)) c t delta
    (fun base hbase => logExpDecayUpper_nonneg base a b _ hbase hb)
    (fun base hbase => logExpDecayUpper_excess base a b _ hbase hb) hc hd hR hr0 htail hformula

/-- These counts use the very same log/exp-selected radii and segments. -/
theorem logexpResource_counts (d L R a b k r0 : ℕ) (c t delta : ℚ)
    (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 < delta) (hR : R ≤ L-1) (hr0 : 0 < r0)
    (htail : |(t : ℝ)| *((L^d : ℕ)*(c : ℝ)*
      latticeTailProfile d L R (fun m => rationalDecay (m+1) a b)/2) ≤ (delta : ℝ)/6)
    (hformula : latticeExactFormulaNumerator d L R a b k c t/(r0 : ℝ)^(2*(k+1)) ≤ (delta : ℝ)/3) :
    let W := automaticDecayBits d L c t delta
    let upper := fun base => logExpDecayUpper base a b W
    let Ra := envelopeLatticeCutoff d L upper c t delta
    let ra := envelopeLatticeSegments d L Ra k upper c t delta
    (originalVisits (latticeSourceSeq d L Ra).length k ra).length ≤
      3*(originalVisits (latticeSourceSeq d L R).length k r0).length ∧
    latticeCXVisitCharge d L Ra k ra ≤ 3*latticeCXVisitCharge d L R k r0 := by
  exact envelopeResource_counts d L R a b k r0
    (fun base => logExpDecayUpper base a b (automaticDecayBits d L c t delta)) c t delta
    (fun base hbase => logExpDecayUpper_nonneg base a b _ hbase hb)
    (fun base hbase => logExpDecayUpper_excess base a b _ hbase hb) hc hd hR hr0 htail hformula

#print axioms envelopeResource_retained_le
#print axioms envelopeResource_tail_le
#print axioms envelopeResource_radius_segments
#print axioms envelopeResource_counts
#print axioms logexpResource_radius_segments
#print axioms logexpResource_counts
end TrotterLongRangeResearch
