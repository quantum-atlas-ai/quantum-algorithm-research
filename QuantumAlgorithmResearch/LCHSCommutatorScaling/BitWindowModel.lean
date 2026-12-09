import Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
import Qatlib.Concepts.LchsSimulation.StaticLchs.StaticLCHSConsumers
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LinearLearning.ConcisePipeline

/-! A bounded window sampled by a fixed number of actual fair bits.
One bit chooses zero versus a uniformly decoded binary window. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

def rationalWindowRound (s : ℕ) (bits : Reg (s + 1)) : Fin (2 ^ s) :=
  if (regSuccEquiv s bits).2 then
    bitVecEquiv s (regSuccEquiv s bits).1
  else
    ⟨0, Nat.pow_pos (by decide : 0 < (2 : ℕ))⟩

noncomputable def rationalWindowLaw (s : ℕ) : CostedLaw (Fin (2 ^ s)) :=
  (fairBitsCosted (s + 1)).map (fun z => (rationalWindowRound s z.1, z.2))

end QuantumAlgorithmResearch.LCHSCommutatorScaling
