import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalMeasurementModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.GeneratedTrialModel
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum

/-! A genuine finite local word, its physical Born trial and its actual receipt.
Ledger coordinates retain their meaning: bits, SELECT oracle calls (now zero),
input calls and fixed gates (now the expanded local gate list). -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix

def rationalLocalGeneratedWord (n : ℕ) (p q : Fin n → Fin 4)
    (a ω t ε : ℚ) (i₀ : Reg n) (r : ℕ) :=
  let c := rationalGeneratedCoefficients a ω t ε
  localPhysicalAAWord n p q c.1 c.2.1 c.2.2 (rationalGeneratedPrepareBits a ω ε) i₀ r

def rationalLocalGeneratedRun (n : ℕ) (p q : Fin n → Fin 4)
    (B : Matrix (Reg n) (Reg n) ℂ) (a ω t ε : ℚ) (i₀ : Reg n) (r : ℕ) :
    Qatlib.Foundations.PureStateMath.QState (LocalPhysicalRegister n) :=
  evaluate (localPhysicalInput n B) (rationalLocalGeneratedWord n p q a ω t ε i₀ r) *ᵥ
    Qatlib.Foundations.PureStateMath.Ket (localPhysicalCode n (none, i₀))

def rationalLocalGeneratedTrial (n : ℕ) (p q : Fin n → Fin 4)
    (B : Matrix (Reg n) (Reg n) ℂ) (a ω t ε : ℚ) (i₀ : Reg n) (s : ℕ)
    (hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized (rationalLocalGeneratedRun n p q B a ω t ε i₀ r)) :
    PMF (Option (Qatlib.Foundations.PureStateMath.QState (Reg n)) × RationalResourceLedger) :=
  let y := rationalLocalGeneratedRun n p q B a ω t ε i₀
  (rationalBornTrialLaw s y hy (localPhysicalSuccessSet n)).map (fun z =>
    let r := (rationalWindowRound s z.1.1).val
    let word := rationalLocalGeneratedWord n p q a ω t ε i₀ r
    (if z.1.2 then ConditionalState (localPhysicalReadData n (y r)) else none,
      ![z.2, 0, adjointQueryCount word, adjointGateCount word]))

end QuantumAlgorithmResearch.LCHSCommutatorScaling
