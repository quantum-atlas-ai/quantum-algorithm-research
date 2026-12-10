import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitWindowModel
import Qatlib.Concepts.HhlAlgorithms.UniformHHL.OffGridHHLConsumers
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.HhlAlgorithms.UniformHHL
open Qatlib.Concepts.LinearLearning.ConcisePipeline

/-! A fresh fair-bit program followed by the actual two-outcome projective
measurement. The reused flag-law interface is generic in the state and projector;
it does not impose an HHL model or measure the data register. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

def rationalBornTrialLaw {H : Type} [Fintype H] [DecidableEq H]
    (s : ℕ) (y : ℕ → Qatlib.Foundations.PureStateMath.QState H) (hy : ∀ r, Qatlib.Foundations.PureStateMath.Normalized (y r)) (S : Finset H) :
    CostedLaw (Reg (s + 1) × Bool) :=
  PMF.bind (fairBitsCosted (s + 1)) fun z =>
    (uniformHHLFlagTrialLaw (y (rationalWindowRound s z.1).val)
      (hy (rationalWindowRound s z.1).val) S).map (fun o => ((z.1, o), z.2))

end QuantumAlgorithmResearch.LCHSCommutatorScaling
