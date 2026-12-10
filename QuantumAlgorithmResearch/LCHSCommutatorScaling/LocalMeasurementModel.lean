import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalWordModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.LabelOutput
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-! Physical coordinates for the encoded system and its clean workspace.
The actual success projector tests only the two label bits; it neither measures
data nor adds a clean-workspace postselection condition. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

def localPhysicalCode (n : ℕ) : Option (Fin 2) × Reg n → LocalPhysicalRegister n :=
  fun x => (reflectionSplit (2 + n)).symm
    (localDataJoin n (explicitThreeLabelCode x.1, x.2), fun _ => false)

noncomputable def localPhysicalSuccessSet (n : ℕ) : Finset (LocalPhysicalRegister n) :=
  Finset.univ.filter (fun z =>
    ((localDataJoin n).symm ((reflectionSplit (2 + n) z).1)).1 = explicitThreeLabelCode none)

/-- Coordinate reading of the coherent successful data subspace. -/
def localPhysicalReadData (n : ℕ) (Φ : Qatlib.Foundations.PureStateMath.QState (LocalPhysicalRegister n)) : Qatlib.Foundations.PureStateMath.QState (Reg n) :=
  fun x => Φ (localPhysicalCode n (none, x))

end QuantumAlgorithmResearch.LCHSCommutatorScaling
