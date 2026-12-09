import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangePositiveNativeSimulation
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeFamilyResources

/-! One consumer ties the same selected actual program to legality, unitarity,
original full-H accuracy and the complete routed instruction length. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeDist latticeL1Distance)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open MatchingAugmentedSDP TriangleSpectralBound UPMMacroPreparation LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem positiveNative_envelope_original_certificate
    (d L a b k : ℕ) (hdim : 0 < d) (upper : ℕ → ℚ)
    (hnonneg : ∀ base, 0 < base → 0 ≤ upper base)
    (hsound : ∀ base, 0 < base → rationalDecay base a b ≤ (upper base : ℝ))
    (c t delta : ℚ) (hc : 0 ≤ c) (hd : 0 < delta)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : ∀ x, (A x).IsHermitian)
    (hB : ∀ e ∈ pairSeq d L (L-1), (B e).IsHermitian)
    (hAnorm : ∀ x, ‖A x‖ ≤ (c : ℝ))
    (hBnorm : ∀ e ∈ pairSeq d L (L-1),
      ‖B e‖ ≤ (c : ℝ)*rationalDecay (latticeDist e.1 e.2+1) a b)
    (positiveOne : LatticeSite d L → ℚ → ℚ → List (SelectedNativeInstruction (Fin 2)))
    (positivePair : LatticeSite d L × LatticeSite d L → ℚ → ℚ →
      List (SelectedNativeInstruction (Fin 3))) :
    let R := envelopeLatticeCutoff d L upper c t delta
    let r := envelopeLatticeSegments d L R k upper c t delta
    let N := r*(2*(latticeSourceSeq d L R).length*5^k)
    let eta := delta/(3*(N : ℚ))
    let one := canonicalNativeOneFamily positiveOne (eta/2)
    let pair := canonicalNativePairFamily positivePair (eta/2)
    let program := positiveNativeEnvelopeProgram d L k hdim upper c t delta A B positiveOne positivePair
    (∀ lab ∈ latticeSourceSeq d L R,
      PositiveNativeSourceContract A B positiveOne positivePair lab (eta/2)) →
    R ≤ L-1 ∧ 0 < r ∧
      physicalFin2BoolRelabel (selectedNativeWordMatrix program) ∈
        Matrix.unitaryGroup (LatticeSite d (2*L) → Bool) ℂ ∧
      (∀ g ∈ program, selectedNativeNearest (fun x y => latticeL1Distance x y=1) g) ∧
      ‖physicalFin2BoolRelabel (selectedNativeWordMatrix program)*originalCleanInput d L-
        originalCleanInput d L*NormedSpace.exp ((t : ℝ) •
          ((actualLatticeSources d L (L-1) A B).map Prod.snd).sum)‖ ≤ 15*(delta : ℝ)/16 ∧
      program.length=2*(nativePlacementWord d L).length+
        nativeFiniteLocalLengthSum d L R A B one pair k r c t eta+
          (24*pairRoutingSum d L R+12*(pairSeq d L R).length)*5^k*r := by
  intro R r N eta one pair program hp
  have he := positiveNative_envelope_original_simulation d L a b k hdim upper hnonneg hsound
    c t delta hc hd A B hA hB hAnorm hBnorm positiveOne positivePair hp
  have heta : 0 ≤ eta := div_nonneg hd.le (by positivity)
  have heps : 0 ≤ ((eta/2 : ℚ) : ℝ) := by exact_mod_cast (div_nonneg heta (by norm_num : (0 : ℚ) ≤ 2))
  have hHerm (lab : PhysicalLabel (LatticeSite d L)) (hlab : lab ∈ latticeSourceSeq d L R) :
      NativeSourceHermitian A B lab := by
    cases lab with
    | inl x => exact hA x
    | inr e =>
      have hh := (latticeSourceSeq_pair R e.1 e.2).mp hlab
      exact hB e ((mem_pairSeq (L-1) e.1 e.2).mpr ⟨hh.1,hh.2.trans he.1⟩)
  have hlocal (v : SuzukiVisit ((actualLatticeSources d L R A B).map Prod.snd).length)
      (_hv : v ∈ chronologicalVisits ((actualLatticeSources d L R A B).map Prod.snd).length k r) :
      NativeLocalSourceCertificate A B one pair (nativeVisitSourceLabel d L R A B v)
        (finiteProviderTime k r c t eta v) ((eta : ℝ)/2) := by
    have hm := nativeVisitSourceLabel_mem d L R A B v
    have hh := canonicalNativeSourceCertificate A B positiveOne positivePair
      (nativeVisitSourceLabel d L R A B v) (hHerm _ hm) (eta/2) heps (hp _ hm)
      (finiteProviderTime k r c t eta v)
    simpa only [Rat.cast_div,Rat.cast_ofNat] using hh
  exact ⟨he.1,he.2.1,
    nativeOriginalInputProgram_unitary d L R hdim A B one pair k r c t eta ((eta : ℝ)/2) hlocal,
    nativeOriginalInputProgram_nearest d L R hdim A B one pair k r c t eta ((eta : ℝ)/2) hlocal,
    he.2.2,nativeOriginalInputProgram_length_closed d L R hdim A B one pair k r c t eta⟩

#print axioms positiveNative_envelope_original_certificate
end TrotterLongRangeResearch
