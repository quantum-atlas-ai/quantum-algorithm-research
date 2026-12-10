import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeFamilySimulation
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangePositiveNativeSource

/-! One selected positive-time local native compiler family supplies the same
finite requests, canonical signs, actual routed words and original full-H target.
The zero-visit case is treated before using positive request tolerances. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeDist)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open MatchingAugmentedSDP TriangleSpectralBound UPMMacroPreparation LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

def positiveNativeEnvelopeProgram (d L k : ℕ) (hdim : 0 < d) (upper : ℕ → ℚ)
    (c t delta : ℚ)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (positiveOne : LatticeSite d L → ℚ → ℚ → List (SelectedNativeInstruction (Fin 2)))
    (positivePair : LatticeSite d L × LatticeSite d L → ℚ → ℚ →
      List (SelectedNativeInstruction (Fin 3))) : List (SelectedNativeInstruction (LatticeSite d (2*L))) :=
  let R := envelopeLatticeCutoff d L upper c t delta
  let r := envelopeLatticeSegments d L R k upper c t delta
  let N := r*(2*(latticeSourceSeq d L R).length*5^k)
  let eta := delta/(3*(N : ℚ))
  nativeOriginalInputProgram d L R hdim A B (canonicalNativeOneFamily positiveOne (eta/2))
    (canonicalNativePairFamily positivePair (eta/2)) k r c t eta

set_option maxHeartbeats 200000 in
/-- The only implementation contract is LOCAL positive-time nearest/full-lift
accuracy. The same selected actual program approximates the original full
Hamiltonian from the original input positions, with automatic finite budgets. -/
theorem positiveNative_envelope_original_simulation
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
    (∀ lab ∈ latticeSourceSeq d L R,
      PositiveNativeSourceContract A B positiveOne positivePair lab (eta/2)) →
    R ≤ L-1 ∧ 0 < r ∧
      ‖physicalFin2BoolRelabel (selectedNativeWordMatrix
          (positiveNativeEnvelopeProgram d L k hdim upper c t delta A B positiveOne positivePair))*
          originalCleanInput d L-
        originalCleanInput d L*NormedSpace.exp ((t : ℝ) •
          ((actualLatticeSources d L (L-1) A B).map Prod.snd).sum)‖ ≤ 15*(delta : ℝ)/16 := by
  intro R r N eta hp
  let one := canonicalNativeOneFamily positiveOne (eta/2)
  let pair := canonicalNativePairFamily positivePair (eta/2)
  let hs := (actualLatticeSources d L R A B).map Prod.snd
  let visits := chronologicalVisits hs.length k r
  let W := nativeFiniteVisitProgram d L R hdim A B one pair k r c t eta
  let C := fun v => physicalFin2BoolRelabel (selectedNativeWordMatrix (W v))
  have hR : R ≤ L-1 := envelopeLatticeCutoff_bound d L upper c t delta
  have hdR : 0 < (delta : ℝ) := by exact_mod_cast hd
  change R ≤ L-1 ∧ 0 < r ∧
    ‖physicalFin2BoolRelabel (selectedNativeWordMatrix
        (nativeOriginalInputProgram d L R hdim A B one pair k r c t eta))*originalCleanInput d L-
      originalCleanInput d L*NormedSpace.exp ((t : ℝ) •
        ((actualLatticeSources d L (L-1) A B).map Prod.snd).sum)‖ ≤ _
  by_cases hN : N=0
  · have hnil : visits=[] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [visits,chronologicalVisits,List.length_reverse,originalVisits_length,
        hs,actualSources_length_labels]
      exact hN
    have hu (v : SuzukiVisit hs.length) (hv : v ∈ visits) :
        C v ∈ Matrix.unitaryGroup (LatticeSite d (2*L) → Bool) ℂ := by
      rw [hnil] at hv
      cases hv
    have he (v : SuzukiVisit hs.length) (hv : v ∈ visits) :
        ‖C v*doubledCleanInput d L-doubledCleanInput d L*doubledVisitOperation hs (t : ℝ) r v‖ ≤
          (0 : ℝ) := by
      rw [hnil] at hv
      cases hv
    have ht := placement_envelope_original_simulation d L a b k upper hnonneg hsound c t delta
      hc hd A B hA hB hAnorm hBnorm C (fun _ => 0) hu he
    refine ⟨ht.1,ht.2.1,?_⟩
    rw [nativeOriginalInputProgram_matrix]
    have herr : ‖(placementCXMatrix d L)ᴴ*globalChronologicalMatrix visits C*
        placementCXMatrix d L*originalCleanInput d L-
        originalCleanInput d L*NormedSpace.exp ((t : ℝ) •
          ((actualLatticeSources d L (L-1) A B).map Prod.snd).sum)‖ ≤
        2*(delta : ℝ)/3+(visits.map (fun _ => (0 : ℝ))).sum := ht.2.2
    have hsum : (visits.map (fun _ => (0 : ℝ))).sum=0 := by
      rw [hnil,List.map_nil,List.sum_nil]
    rw [hsum,add_zero] at herr
    have hsmall : 2*(delta : ℝ)/3 ≤ 15*(delta : ℝ)/16 := by linarith
    exact herr.trans hsmall
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    have heta : 0 < eta := div_pos hd (by positivity)
    have heps : 0 ≤ ((eta/2 : ℚ) : ℝ) := by exact_mod_cast (le_of_lt (div_pos heta (by norm_num)))
    have hHerm (lab : PhysicalLabel (LatticeSite d L)) (hlab : lab ∈ latticeSourceSeq d L R) :
        NativeSourceHermitian A B lab := by
      cases lab with
      | inl x => exact hA x
      | inr e =>
        have hh := (latticeSourceSeq_pair R e.1 e.2).mp hlab
        exact hB e ((mem_pairSeq (L-1) e.1 e.2).mpr ⟨hh.1,hh.2.trans hR⟩)
    have hcert (lab : PhysicalLabel (LatticeSite d L)) (hlab : lab ∈ latticeSourceSeq d L R)
        (q : ℚ) : NativeLocalSourceCertificate A B one pair lab q ((eta : ℝ)/2) := by
      have hh := canonicalNativeSourceCertificate A B positiveOne positivePair lab (hHerm lab hlab)
        (eta/2) heps (hp lab hlab) q
      simpa only [Rat.cast_div,Rat.cast_ofNat] using hh
    have ht := nativeFamily_envelope_original_simulation d L a b k hdim upper hnonneg hsound
      c t delta eta hc hd heta A B hA hB hAnorm hBnorm one pair hcert
    refine ⟨ht.1,ht.2.1,ht.2.2.trans_eq ?_⟩
    have hbudget : (N : ℝ)*(13*(eta : ℝ)/16)=13*(delta : ℝ)/48 := by
      dsimp only [eta]
      push_cast
      field_simp
      ring
    change 2*(delta : ℝ)/3+(N : ℝ)*(13*(eta : ℝ)/16)=_
    rw [hbudget]
    ring

#print axioms positiveNativeEnvelopeProgram
#print axioms positiveNative_envelope_original_simulation
end TrotterLongRangeResearch
