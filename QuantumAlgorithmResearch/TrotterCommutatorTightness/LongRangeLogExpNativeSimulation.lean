import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeLogExpDecay
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeEnvelopeNativeSimulation
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeAutomaticDecayPrecision

/-! Original rational inputs generate the logarithmic decay envelope and
the actual selected nearest-neighbor circuit. The old integer-root variant
keeps its own definition and evidence; no cross-variant trace is asserted. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeDist)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

def logExpNativeWord (d L a b k : ℕ) (c t delta : ℚ)
    (one : LatticeSite d L → ℚ → List (Matrix (Fin 2) (Fin 2) ℂ))
    (pair : LatticeSite d L × LatticeSite d L → ℚ →
      List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) :=
  envelopeNativeWord d L k
    (fun m => logExpDecayUpper m a b (automaticDecayBits d L c t delta)) c t delta one pair

theorem logexp_selected_native_simulation
    (d L a b k : ℕ) (hb : 0 < b) (c t delta : ℚ) (hc : 0 ≤ c) (hd : 0 < delta)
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
    let w := automaticDecayBits d L c t delta
    let upper := fun m => logExpDecayUpper m a b w
    let R := envelopeLatticeCutoff d L upper c t delta
    let r := envelopeLatticeSegments d L R k upper c t delta
    let labels := latticeSourceSeq d L R
    let eta := delta/(3*(r*(2*labels.length*5^k) : ℕ))
    (∀ lab ∈ labels, PhysicalProviderContract A B one pair lab ((eta : ℝ)/2)) →
      let circuit := logExpNativeWord d L a b k c t delta one pair
      operation nativeMatrix circuit ∈ Matrix.unitaryGroup (LatticeSite d L → Fin 2) ℂ ∧
      (∀ g ∈ circuit, nativeMatrix g ∈ Matrix.unitaryGroup (LatticeSite d L → Fin 2) ℂ ∧
        nativeAdjacent g) ∧
      ‖operation nativeMatrix circuit-NormedSpace.exp ((t : ℝ) •
        ((actualLatticeSources d L (L-1) A B).map Prod.snd).sum)‖ ≤ 15*(delta : ℝ)/16 ∧
      circuit.length=(envelopeFinitePhysicalWord d L k upper c t delta one pair).length+
        12*pairRoutingSum d L R*5^k*r :=
  envelope_native_simulation d L a b k
    (fun m => logExpDecayUpper m a b (automaticDecayBits d L c t delta))
    (fun m hm => logExpDecayUpper_nonneg m a b _ hm hb)
    (fun m hm => logExpDecayUpper_sound m a b _ hm hb)
    c t delta hc hd A B hA hB hAnorm hBnorm one pair

#print axioms logExpNativeWord
#print axioms logexp_selected_native_simulation
end TrotterLongRangeResearch
