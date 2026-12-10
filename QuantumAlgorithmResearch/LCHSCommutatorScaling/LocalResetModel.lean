import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalMeasurementModel
import QuantumAlgorithmResearch.DenseHistory.WireReset
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Reuse the verified wire measurement/feedback program, followed by the
existing paid known-source flips. Relabeling changes coordinates only.
The reset channel is the forgotten map of the actual observed program. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix
open QuantumAlgorithmResearch.DenseHistory

def localPhysicalZeroReset (n : ℕ)
    (ρ : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ) :=
  let m := (2 + n) + ((2 + n) - 1)
  relabelGate (bitVecEquiv m).symm (wireResetMap m (relabelGate (bitVecEquiv m) ρ))

def localPhysicalInitializationFlips (n : ℕ) (i₀ : Reg n) :=
  localSourceFlips (2 + n) (localDataJoin n (explicitThreeLabelCode none, i₀))

def localPhysicalInitialization (n : ℕ) (i₀ : Reg n)
    (ρ : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ) :=
  let U := reflectionProgramMatrix (localPhysicalInitializationFlips n i₀)
  U * localPhysicalZeroReset n ρ * Uᴴ

end QuantumAlgorithmResearch.LCHSCommutatorScaling
