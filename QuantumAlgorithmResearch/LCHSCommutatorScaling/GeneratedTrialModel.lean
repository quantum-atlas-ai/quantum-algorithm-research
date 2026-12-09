import QuantumAlgorithmResearch.LCHSCommutatorScaling.ParameterModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RationalWordModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.TrialModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RetryModel
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.LCU
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoefficientLCU
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! The original generated circuit induces a fresh bit/Born trial. The
receipt uses the actual expanded word's three counters, including failures. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix

def rationalGeneratedWord (I : Type) [Fintype I] [DecidableEq I]
    (a ω t ε : ℚ) (i₀ : I) (r : ℕ) :=
  let c := rationalGeneratedCoefficients a ω t ε
  rationalRescaledAAWord I c.1 c.2.1 c.2.2 (rationalGeneratedPrepareBits a ω ε) i₀ r

def rationalGeneratedRun {I : Type} [Fintype I] [DecidableEq I]
    (P Q B : Matrix I I ℂ) (a ω t ε : ℚ) (i₀ : I) (r : ℕ) :
    Qatlib.Foundations.PureStateMath.QState (Option (Fin 2) × I) :=
  let c := rationalGeneratedCoefficients a ω t ε
  let O := select (phaseAbsorbed (rationalRescaledCoefficients c.1 c.2.1 c.2.2)
    (rationalRescaledUnitaries P Q))
  let T := TensorGate (1 : Matrix (Option (Fin 2)) (Option (Fin 2)) ℂ) B
  ApplyGate (evaluatePrepared O T (rationalGeneratedWord I a ω t ε i₀ r))
    (Qatlib.Foundations.PureStateMath.Ket (none, i₀))

def rationalGeneratedTrial {I : Type} [Fintype I] [DecidableEq I]
    (P Q B : Matrix I I ℂ) (a ω t ε : ℚ) (i₀ : I) (s : ℕ)
    (hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized (rationalGeneratedRun P Q B a ω t ε i₀ r)) :
    PMF (Option (Qatlib.Foundations.PureStateMath.QState I) × RationalResourceLedger) :=
  let y := rationalGeneratedRun P Q B a ω t ε i₀
  let S := Finset.univ.filter (fun x : Option (Fin 2) × I => x.1 = none)
  (rationalBornTrialLaw s y hy S).map (fun z =>
    let r := (rationalWindowRound s z.1.1).val
    let word := rationalGeneratedWord I a ω t ε i₀ r
    (if z.1.2 then ConditionalState (fun i => y r (none, i)) else none,
      ![z.2, preparedDataQueries word, preparedInputQueries word, preparedFixedGates word]))

end QuantumAlgorithmResearch.LCHSCommutatorScaling
