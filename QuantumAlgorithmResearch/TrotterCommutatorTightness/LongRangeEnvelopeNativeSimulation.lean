import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeEnvelopeSelection
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeFiniteProviderWord
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeLatticeProviderInputs
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeVisitWord

/-! A rational scalar envelope selects the actual retained lattice circuit.
The final implementation bound consumes only local paid provider contracts;
it does not assume an ideal or implemented whole-word error from the caller. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeDist)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

def envelopeFinitePhysicalWord (d L k : ℕ) (upper : ℕ → ℚ) (c t delta : ℚ)
    (one : LatticeSite d L → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite d L × LatticeSite d L → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) :=
  let R := envelopeLatticeCutoff d L upper c t delta
  let r := envelopeLatticeSegments d L R k upper c t delta
  let labels := latticeSourceSeq d L R
  let eta := delta/(3*(r*(2*labels.length*5^k) : ℕ))
  finitePhysicalWord labels k r c t eta one pair

def envelopeNativeWord (d L k : ℕ) (upper : ℕ → ℚ) (c t delta : ℚ)
    (one : LatticeSite d L → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite d L × LatticeSite d L → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) :=
  let R := envelopeLatticeCutoff d L upper c t delta
  let r := envelopeLatticeSegments d L R k upper c t delta
  let labels := latticeSourceSeq d L R
  let eta := delta/(3*(r*(2*labels.length*5^k) : ℕ))
  nativeProvidedVisitWord labels k r (finiteProviderTime k r c t eta) one pair

theorem envelope_finite_physical_simulation
    (d L a b k : ℕ) (upper : ℕ → ℚ)
    (hnonneg : ∀ m, 0 < m → 0 ≤ upper m)
    (hsound : ∀ m, 0 < m → rationalDecay m a b ≤ (upper m : ℝ))
    (c t delta : ℚ) (hc : 0 ≤ c) (hd : 0 < delta)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : ∀ v, (A v).IsHermitian)
    (hB : ∀ e ∈ pairSeq d L (L-1), (B e).IsHermitian)
    (hAnorm : ∀ v, ‖A v‖ ≤ (c : ℝ))
    (hBnorm : ∀ e ∈ pairSeq d L (L-1),
      ‖B e‖ ≤ (c : ℝ)*rationalDecay (latticeDist e.1 e.2+1) a b)
    (one : LatticeSite d L → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite d L × LatticeSite d L → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) :
    let R := envelopeLatticeCutoff d L upper c t delta
    let r := envelopeLatticeSegments d L R k upper c t delta
    let labels := latticeSourceSeq d L R
    let eta := delta/(3*(r*(2*labels.length*5^k) : ℕ))
    (∀ lab ∈ labels, PhysicalProviderContract A B one pair lab ((eta : ℝ)/2)) →
      (envelopeFinitePhysicalWord d L k upper c t delta one pair).prod ∈
        Matrix.unitaryGroup (LatticeSite d L → Fin 2) ℂ ∧
      ‖(envelopeFinitePhysicalWord d L k upper c t delta one pair).prod-
        NormedSpace.exp ((t : ℝ) •
          ((actualLatticeSources d L (L-1) A B).map Prod.snd).sum)‖ ≤ 15*(delta : ℝ)/16 := by
  let R := envelopeLatticeCutoff d L upper c t delta
  let r := envelopeLatticeSegments d L R k upper c t delta
  let labels := latticeSourceSeq d L R
  let N := r*(2*labels.length*5^k)
  let eta := delta/(3*(N : ℚ))
  change (∀ lab ∈ labels, PhysicalProviderContract A B one pair lab ((eta : ℝ)/2)) → _
  intro hp
  have hi := envelope_lattice_simulation d L a b k upper hnonneg hsound c t delta hc hd
    A B hA hB hAnorm hBnorm
  change R ≤ L-1 ∧ 0 < r ∧ _ at hi
  have hmap := physicalLabelGenerator_latticeSourceSeq d L R A B
  change labels.map (physicalLabelGenerator A B)=_ at hmap
  let ideal := recursiveSuzukiWord (labels.map (physicalLabelGenerator A B)) k (t : ℝ) r
  have herrIdeal : ‖ideal.prod-NormedSpace.exp ((t : ℝ) •
      ((actualLatticeSources d L (L-1) A B).map Prod.snd).sum)‖ ≤ 2*(delta : ℝ)/3 := by
    simpa only [ideal,hmap] using hi.2.2.2.2
  change (finitePhysicalWord labels k r c t eta one pair).prod ∈ _ ∧
    ‖(finitePhysicalWord labels k r c t eta one pair).prod-
      NormedSpace.exp ((t : ℝ) • ((actualLatticeSources d L (L-1) A B).map Prod.snd).sum)‖ ≤
        15*(delta : ℝ)/16
  have hdelta : 0 < (delta : ℝ) := by exact_mod_cast hd
  by_cases hN : N=0
  · have hnil : originalVisits labels.length k r=[] := by
      apply List.eq_nil_of_length_eq_zero
      rw [originalVisits_length]
      exact hN
    have hpNil : finitePhysicalWord labels k r c t eta one pair=[] := by
      simp only [finitePhysicalWord,providedVisitWord,hnil,List.flatMap_nil]
    have hiNil : ideal=[] := by
      dsimp only [ideal]
      rw [← originalVisits_mapped_word]
      simp only [hnil,List.map_nil]
    have heq : (finitePhysicalWord labels k r c t eta one pair).prod=ideal.prod := by
      rw [hpNil,hiNil]
    refine ⟨by rw [hpNil,List.prod_nil]; exact (Matrix.unitaryGroup _ ℂ).one_mem,?_⟩
    rw [heq]
    linarith
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    have heta : 0 < eta := div_pos hd (by positivity)
    have hs := finitePhysicalWord_spec labels k r c t eta hc heta A B one pair hp
      (fun lab hlab => physicalLabelGenerator_lattice_norm d L R a b hi.1 (c : ℝ)
        (by exact_mod_cast hc) A B hA hB hAnorm hBnorm lab hlab)
    have hbudget : (N : ℝ)*(13*(eta : ℝ)/16)=13*(delta : ℝ)/48 := by
      dsimp only [eta]
      push_cast
      field_simp
      ring
    have hsError : ‖(finitePhysicalWord labels k r c t eta one pair).prod-ideal.prod‖ ≤
        13*(delta : ℝ)/48 := hs.2.trans_eq hbudget
    refine ⟨hs.1,?_⟩
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (finitePhysicalWord labels k r c t eta one pair).prod ideal.prod
      (NormedSpace.exp ((t : ℝ) • ((actualLatticeSources d L (L-1) A B).map Prod.snd).sum))
    linarith

theorem envelope_native_simulation
    (d L a b k : ℕ) (upper : ℕ → ℚ)
    (hnonneg : ∀ m, 0 < m → 0 ≤ upper m)
    (hsound : ∀ m, 0 < m → rationalDecay m a b ≤ (upper m : ℝ))
    (c t delta : ℚ) (hc : 0 ≤ c) (hd : 0 < delta)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : ∀ v, (A v).IsHermitian)
    (hB : ∀ e ∈ pairSeq d L (L-1), (B e).IsHermitian)
    (hAnorm : ∀ v, ‖A v‖ ≤ (c : ℝ))
    (hBnorm : ∀ e ∈ pairSeq d L (L-1),
      ‖B e‖ ≤ (c : ℝ)*rationalDecay (latticeDist e.1 e.2+1) a b)
    (one : LatticeSite d L → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite d L × LatticeSite d L → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) :
    let R := envelopeLatticeCutoff d L upper c t delta
    let r := envelopeLatticeSegments d L R k upper c t delta
    let labels := latticeSourceSeq d L R
    let eta := delta/(3*(r*(2*labels.length*5^k) : ℕ))
    (∀ lab ∈ labels, PhysicalProviderContract A B one pair lab ((eta : ℝ)/2)) →
      let circuit := envelopeNativeWord d L k upper c t delta one pair
      operation nativeMatrix circuit ∈ Matrix.unitaryGroup (LatticeSite d L → Fin 2) ℂ ∧
      (∀ g ∈ circuit, nativeMatrix g ∈ Matrix.unitaryGroup (LatticeSite d L → Fin 2) ℂ ∧
        nativeAdjacent g) ∧
      ‖operation nativeMatrix circuit-NormedSpace.exp ((t : ℝ) •
        ((actualLatticeSources d L (L-1) A B).map Prod.snd).sum)‖ ≤ 15*(delta : ℝ)/16 ∧
      circuit.length=(envelopeFinitePhysicalWord d L k upper c t delta one pair).length+
        12*pairRoutingSum d L R*5^k*r := by
  let R := envelopeLatticeCutoff d L upper c t delta
  let r := envelopeLatticeSegments d L R k upper c t delta
  let labels := latticeSourceSeq d L R
  let eta := delta/(3*(r*(2*labels.length*5^k) : ℕ))
  change (∀ lab ∈ labels, PhysicalProviderContract A B one pair lab ((eta : ℝ)/2)) → _
  intro hp
  have hs := envelope_finite_physical_simulation d L a b k upper hnonneg hsound
    c t delta hc hd A B hA hB hAnorm hBnorm one pair hp
  have hop := nativeProvidedVisitWord_operation labels k r (finiteProviderTime k r c t eta)
    A B one pair ((eta : ℝ)/2) hp
  change operation nativeMatrix (nativeProvidedVisitWord labels k r
    (finiteProviderTime k r c t eta) one pair) ∈ _ ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · rw [hop]
    exact hs.1
  · intro g hg
    exact ⟨nativeProvidedVisitWord_factors_unitary labels k r (finiteProviderTime k r c t eta)
      A B one pair ((eta : ℝ)/2) hp g hg,
      nativeProvidedVisitWord_adjacent labels k r (finiteProviderTime k r c t eta)
        A B one pair ((eta : ℝ)/2) hp g hg⟩
  · change ‖operation nativeMatrix (nativeProvidedVisitWord labels k r
      (finiteProviderTime k r c t eta) one pair)-_‖ ≤ _
    rw [hop]
    exact hs.2
  · exact nativeProvidedVisitWord_lattice_length d L R k r
      (finiteProviderTime k r c t eta) one pair

#print axioms envelopeFinitePhysicalWord
#print axioms envelopeNativeWord
#print axioms envelope_finite_physical_simulation
#print axioms envelope_native_simulation
end TrotterLongRangeResearch
