import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-! A known source basis string is implemented by paid wire flips surrounding
the existing clean zero reflection. Every gate is drawn from a fixed finite
one- or two-wire family; no arbitrary source matrix is used as an instruction. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix

noncomputable def localSourceFlips (n : ℕ) (x : Reg n) :
    List (ReflectionGate (n + (n - 1))) :=
  (List.ofFn (fun i : Fin n => i)).flatMap (fun i =>
    if x i then [.inl (reflectionDataWire n i, PauliX)] else [])

noncomputable def localSourceSteps (n : ℕ) (x : Reg n) :
    List (ReflectionGate (n + (n - 1))) :=
  localSourceFlips n x ++ localZeroReflectionSteps n ++ localSourceFlips n x

/-- Closed fixed one-wire alphabet used by this constructed source reflection. -/
def sourceOneWireAlphabet (U : Matrix Bool Bool ℂ) : Prop :=
  U = Hadamard ∨ U = PauliX ∨ U = tGate ∨ U = tGateAdj ∨ U = Rz Real.pi

end QuantumAlgorithmResearch.LCHSCommutatorScaling
