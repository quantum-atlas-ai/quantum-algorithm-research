import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeSelectedLatticeSimulation

/-! Finite rational selection from a pointwise decay envelope. The execution
uses the original retained physical sources; only additive target sums use
the existing cutoff permutation. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeDist)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open scoped Classical BigOperators Matrix.Norms.L2Operator

def envelopeRetainedProfileRat (d R : ℕ) (upper : ℕ → ℚ) : ℚ :=
  ∑ m ∈ Finset.Icc 1 R, (latticeShellCapacity d m : ℚ)*upper (m+1)

def envelopeTailProfileRat (d L R : ℕ) (upper : ℕ → ℚ) : ℚ :=
  ∑ m ∈ Finset.Icc (R+1) (L-1), (latticeShellCapacity d m : ℚ)*upper (m+1)

def envelopeLatticeCutoff (d L : ℕ) (upper : ℕ → ℚ) (c t delta : ℚ) : ℕ :=
  firstSafeUpTo (fun R => decide
    (|t| *((L^d : ℕ)*c*envelopeTailProfileRat d L R upper/2) ≤ delta/3)) (L-1)

def envelopeFormulaNumeratorRat (d L R k : ℕ) (upper : ℕ → ℚ) (c t : ℚ) : ℚ :=
  let p := 2*(k+1)
  let S := envelopeRetainedProfileRat d R upper
  2^p*(p.factorial : ℚ)*(7/3 : ℚ)^(k*(p+1))*(L^d : ℕ)*c*(1+S/2)*
    (c*(1+S))^p*|t|^(p+1)

def envelopeLatticeSegments (d L R k : ℕ) (upper : ℕ → ℚ) (c t delta : ℚ) : ℕ :=
  leastPositivePowerThreshold (3*envelopeFormulaNumeratorRat d L R k upper c t/delta) (2*(k+1))

theorem envelopeRetainedProfileRat_cast (d R : ℕ) (upper : ℕ → ℚ) :
    (envelopeRetainedProfileRat d R upper : ℝ) =
      latticeRetainedProfile d R (fun m => (upper (m+1) : ℝ)) := by
  simp only [envelopeRetainedProfileRat,latticeRetainedProfile,Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast]

theorem envelopeTailProfileRat_cast (d L R : ℕ) (upper : ℕ → ℚ) :
    (envelopeTailProfileRat d L R upper : ℝ) =
      latticeTailProfile d L R (fun m => (upper (m+1) : ℝ)) := by
  simp only [envelopeTailProfileRat,latticeTailProfile,Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast]

theorem envelopeFormulaNumeratorRat_cast (d L R k : ℕ) (upper : ℕ → ℚ) (c t : ℚ) :
    (envelopeFormulaNumeratorRat d L R k upper c t : ℝ) =
      let p := 2*(k+1)
      let S := latticeRetainedProfile d R (fun m => (upper (m+1) : ℝ))
      2^p*(p.factorial : ℝ)*(7/3 : ℝ)^(k*(p+1))*(L^d : ℕ)*(c : ℝ)*(1+S/2)*
        ((c : ℝ)*(1+S))^p*|(t : ℝ)|^(p+1) := by
  dsimp only [envelopeFormulaNumeratorRat]
  push_cast
  rw [envelopeRetainedProfileRat_cast]

theorem envelopeLatticeCutoff_bound (d L : ℕ) (upper : ℕ → ℚ) (c t delta : ℚ) :
    envelopeLatticeCutoff d L upper c t delta ≤ L-1 := (firstSafeUpTo_spec _ _).1

theorem envelopeLatticeCutoff_safe (d L : ℕ) (upper : ℕ → ℚ) (c t delta : ℚ)
    (hd : 0 < delta) :
    |t| *((L^d : ℕ)*c*envelopeTailProfileRat d L
      (envelopeLatticeCutoff d L upper c t delta) upper/2) ≤ delta/3 := by
  have hlast : envelopeTailProfileRat d L (L-1) upper = 0 := by
    simp only [envelopeTailProfileRat,Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self (L-1)),Finset.sum_empty]
  have hs : (fun R => decide
      (|t| *((L^d : ℕ)*c*envelopeTailProfileRat d L R upper/2) ≤ delta/3)) (L-1) = true := by
    simp only [hlast,mul_zero,zero_div]
    exact decide_eq_true (by positivity)
  have h := (firstSafeUpTo_spec (fun R => decide
    (|t| *((L^d : ℕ)*c*envelopeTailProfileRat d L R upper/2) ≤ delta/3)) (L-1)).2.1
      ⟨L-1,le_refl _,hs⟩
  exact of_decide_eq_true h

theorem envelopeLatticeCutoff_minimal (d L R : ℕ) (upper : ℕ → ℚ) (c t delta : ℚ)
    (hR : R ≤ L-1)
    (hsafe : |t| *((L^d : ℕ)*c*envelopeTailProfileRat d L R upper/2) ≤ delta/3) :
    envelopeLatticeCutoff d L upper c t delta ≤ R :=
  (firstSafeUpTo_spec _ (L-1)).2.2 R hR (decide_eq_true hsafe)

/-- Pointwise local decay data suffice for the internally selected original
word. No caller tail, formula or full-target error bound is assumed. -/
theorem envelope_lattice_simulation
    (d L a b k : ℕ) (upper : ℕ → ℚ)
    (hnonneg : ∀ base, 0 < base → 0 ≤ upper base)
    (hsound : ∀ base, 0 < base → rationalDecay base a b ≤ (upper base : ℝ))
    (c t delta : ℚ) (hc : 0 ≤ c) (hd : 0 < delta)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : (LatticeSite d L × LatticeSite d L) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : ∀ v, (A v).IsHermitian)
    (hB : ∀ e ∈ pairSeq d L (L-1), (B e).IsHermitian)
    (hAnorm : ∀ v, ‖A v‖ ≤ (c : ℝ))
    (hBnorm : ∀ e ∈ pairSeq d L (L-1),
      ‖B e‖ ≤ (c : ℝ)*rationalDecay (latticeDist e.1 e.2+1) a b) :
    let R := envelopeLatticeCutoff d L upper c t delta
    let r := envelopeLatticeSegments d L R k upper c t delta
    let word := recursiveSuzukiWord ((actualLatticeSources d L R A B).map Prod.snd) k (t : ℝ) r
    R ≤ L-1 ∧ 0 < r ∧ word.prod ∈ Matrix.unitaryGroup (LatticeSite d L → Fin 2) ℂ ∧
      word.length = r*((L^d+(L*(2*R+1)-R*(R+1))^d)*5^k) ∧
      ‖word.prod-NormedSpace.exp ((t : ℝ) •
        ((actualLatticeSources d L (L-1) A B).map Prod.snd).sum)‖ ≤ 2*(delta : ℝ)/3 := by
  let R := envelopeLatticeCutoff d L upper c t delta
  let r := envelopeLatticeSegments d L R k upper c t delta
  let p := 2*(k+1)
  have hR : R ≤ L-1 := envelopeLatticeCutoff_bound d L upper c t delta
  have hr : 0 < r := leastPositivePowerThreshold_pos _ _
  have hcR : 0 ≤ (c : ℝ) := by exact_mod_cast hc
  have hw (m : ℕ) : 0 ≤ (upper (m+1) : ℝ) := by exact_mod_cast hnonneg (m+1) (by omega)
  have hsub (e) (he : e ∈ pairSeq d L R) : e ∈ pairSeq d L (L-1) := by
    have h := (mem_pairSeq R e.1 e.2).mp he
    exact (mem_pairSeq (L-1) e.1 e.2).mpr ⟨h.1,h.2.trans hR⟩
  have hf := lattice_physical_suzuki_execution (cubeSeq d L) (pairSeqLedger d L R) A B
    R a b (c : ℝ) (fun m => (upper (m+1) : ℝ)) (cubeSeq_nodup d L) hcR hw
    (fun m _ => hsound (m+1) (Nat.succ_pos m)) hA (fun e he => hB e (hsub e he))
    (fun v _ => hAnorm v) (fun e he => hBnorm e (hsub e he))
    (fun e he => ((mem_pairSeq R e.1 e.2).mp he).2) k r (t : ℝ) hr
  have hq := selected_formula_budget (envelopeFormulaNumeratorRat d L R k upper c t) delta hd p
    (by dsimp only [p]; omega)
  have hformula : (envelopeFormulaNumeratorRat d L R k upper c t : ℝ)/(r : ℝ)^p ≤
      (delta : ℝ)/3 := by exact_mod_cast hq
  rw [envelopeFormulaNumeratorRat_cast] at hformula
  have hferror : ‖(recursiveSuzukiWord ((actualLatticeSources d L R A B).map Prod.snd) k (t : ℝ) r).prod-
      NormedSpace.exp ((t : ℝ) • ((actualLatticeSources d L R A B).map Prod.snd).sum)‖ ≤
        (delta : ℝ)/3 := hf.2.2.trans hformula
  have ht := lattice_truncation_exp_bound (cubeSeq d L) (pairSeqLedger d L (L-1)) A B
    R a b (c : ℝ) (fun m => (upper (m+1) : ℝ)) hcR hw
    (fun m _ => hsound (m+1) (Nat.succ_pos m)) hA hB hBnorm (t : ℝ)
  rw [← actualLatticeSources_cutoff_sum d L R hR A B,norm_sub_rev] at ht
  have hsafe := envelopeLatticeCutoff_safe d L upper c t delta hd
  have htail : |(t : ℝ)| *((L^d : ℕ)*(c : ℝ)*
      latticeTailProfile d L R (fun m => (upper (m+1) : ℝ))/2) ≤ (delta : ℝ)/3 := by
    rw [← envelopeTailProfileRat_cast]
    exact_mod_cast hsafe
  have hcut : ‖NormedSpace.exp ((t : ℝ) • ((actualLatticeSources d L R A B).map Prod.snd).sum)-
      NormedSpace.exp ((t : ℝ) • ((actualLatticeSources d L (L-1) A B).map Prod.snd).sum)‖ ≤
        (delta : ℝ)/3 := ht.trans htail
  dsimp only
  refine ⟨hR,hr,hf.1,actual_lattice_word_length_closed d L R hR A B k r (t : ℝ),?_⟩
  have htriangle := norm_sub_le_norm_sub_add_norm_sub
    (recursiveSuzukiWord ((actualLatticeSources d L R A B).map Prod.snd) k (t : ℝ) r).prod
    (NormedSpace.exp ((t : ℝ) • ((actualLatticeSources d L R A B).map Prod.snd).sum))
    (NormedSpace.exp ((t : ℝ) • ((actualLatticeSources d L (L-1) A B).map Prod.snd).sum))
  linarith only [htriangle,hferror,hcut]

#print axioms envelopeRetainedProfileRat
#print axioms envelopeTailProfileRat
#print axioms envelopeLatticeCutoff
#print axioms envelopeFormulaNumeratorRat
#print axioms envelopeLatticeSegments
#print axioms envelopeRetainedProfileRat_cast
#print axioms envelopeTailProfileRat_cast
#print axioms envelopeFormulaNumeratorRat_cast
#print axioms envelopeLatticeCutoff_bound
#print axioms envelopeLatticeCutoff_safe
#print axioms envelopeLatticeCutoff_minimal
#print axioms envelope_lattice_simulation
end TrotterLongRangeResearch
