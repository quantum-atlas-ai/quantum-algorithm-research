import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeFiniteProviderWord
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeLatticeProviderInputs
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeSelectedLatticeSimulation

/-! Automatic finite lattice selection and finite rational local requests
are composed against the original full Hamiltonian, retaining its phase. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeDist)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open scoped Classical BigOperators Matrix.Norms.L2Operator

def selectedFinitePhysicalWord (d L a b w k : ℕ) (c t delta : ℚ)
    (one : LatticeSite d L → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite d L × LatticeSite d L → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) :=
  let R := selectedLatticeCutoff d L a b w c t delta
  let r := selectedLatticeSegments d L R a b w k c t delta
  let labels := latticeSourceSeq d L R
  let eta := delta/(3*(r*(2*labels.length*5^k) : ℕ))
  finitePhysicalWord labels k r c t eta one pair

/-- The only implementation obligation is local positive-rational-time
unitarity and accuracy, paid separately for each finite local word. -/
theorem selected_finite_physical_simulation
    (d L a b w k : ℕ) (hb : 0 < b) (c t delta : ℚ) (hc : 0 ≤ c) (hd : 0 < delta)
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
    let R := selectedLatticeCutoff d L a b w c t delta
    let r := selectedLatticeSegments d L R a b w k c t delta
    let labels := latticeSourceSeq d L R
    let eta := delta/(3*(r*(2*labels.length*5^k) : ℕ))
    (∀ lab ∈ labels, PhysicalProviderContract A B one pair lab ((eta : ℝ)/2)) →
      (selectedFinitePhysicalWord d L a b w k c t delta one pair).prod ∈
        Matrix.unitaryGroup (LatticeSite d L → Fin 2) ℂ ∧
      ‖(selectedFinitePhysicalWord d L a b w k c t delta one pair).prod-
        NormedSpace.exp ((t : ℝ) •
          ((actualLatticeSources d L (L-1) A B).map Prod.snd).sum)‖ ≤ 15*(delta : ℝ)/16 := by
  let R := selectedLatticeCutoff d L a b w c t delta
  let r := selectedLatticeSegments d L R a b w k c t delta
  let labels := latticeSourceSeq d L R
  let N := r*(2*labels.length*5^k)
  let eta := delta/(3*(N : ℚ))
  change (∀ lab ∈ labels, PhysicalProviderContract A B one pair lab ((eta : ℝ)/2)) → _
  intro hp
  have hi := selected_lattice_simulation d L a b w k hb c t delta hc hd A B hA hB hAnorm hBnorm
  change 0 < r ∧ R ≤ L-1 ∧ _ at hi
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
      (fun lab hlab => physicalLabelGenerator_lattice_norm d L R a b hi.2.1 (c : ℝ)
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

#print axioms selectedFinitePhysicalWord
#print axioms selected_finite_physical_simulation
end TrotterLongRangeResearch
