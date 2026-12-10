import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedBasisPreparation
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath

set_option autoImplicit false
open scoped BigOperators ComplexOrder
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open FixedGateExecution ActualBasisPreparation FiniteSamplingEnergy FixedBasisPreparation
open FiniteAlgorithmContract ActualAllCoinHybridEnergy ActualSingletonHybridEnergy

-- These tests execute the computable list generator and canonical encoder.
-- False bits emit no gate, and wire order is the public ascending order.
example : basisWord ![false, true, false] = [.inl (.x, (1 : Fin 3))] := by decide +kernel
example : basisWord ![true, false, true] = [.inl (.x, (0 : Fin 3)), .inl (.x, 2)] := by decide +kernel
example : basisWord (fun i : Fin 0 => Fin.elim0 i) = [] := by decide +kernel
example : basisOutput ![false] = [false] := by decide +kernel
example : (basisOutput ![true, false, true]).length = 27 := by decide +kernel
example : FiniteAlgorithmContract.decodeWord 3 (basisOutput ![true, false, true]) =
    some [.inl (.x, (0 : Fin 3)), .inl (.x, 2)] := by decide +kernel
example : FiniteAlgorithmContract.decodeWord 1 (basisOutput ![false] ++ [false]) = none := by
  decide +kernel

-- Exactly the original all-zero execution realizes the actual basis tape.
-- No target-state, matrix or fidelity certificate is supplied to the word.
example {n : ℕ} (bits : Reg n) : executeDensity (basisWord bits) = basisPath bits :=
  executeDensity_basisWord bits
example {n : ℕ} (bits : Reg n) :
    QueryCount (fixedCircuit (basisWord bits)) = 0 ∧ GateCount (fixedCircuit (basisWord bits)) ≤ n :=
  basisWord_counts bits
example (n : ℕ) : fairBitAverageDensity n (fun bits => executeDensity (basisWord bits)) =
    (MatchingAugmentedSDP.maximallyMixedProductState : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :=
  average_executeDensity_basisWord n

-- The real canonical tape and paid unary width have polynomial size. These
-- bounds deliberately make no statement about TM0 runtime or space.
example {n : ℕ} (word : List (LocalGate n)) :
    (FiniteAlgorithmContract.wordBits word).length ≤ (4 * n + 19) * word.length + 1 :=
  wordBits_length_le word
example {n : ℕ} (bits : Reg n) :
    (decoderInput n (basisOutput bits)).length ≤ (4 * n + 20) * n + 2 :=
  decoderInput_basisOutput_length_le bits

-- The exact fallback of the complete four-block source is now an executed
-- canonical fixed word, not a separately supplied maximally mixed density.
example {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (jSolver : Reg (3 * n * b) → GeneralGraphStateRounding.GraphMatchingIndex src dst) (a d : ℕ)
    (bits : Reg (3 * n * b + a + n * d + n))
    (hf : ActualGaussianProjection.fallbackNeeded T N K hN b Bhat
      ((tripleEquiv (3 * n * b) a (n * d)) ((pairEquiv (3 * n * b + a + n * d) n bits).1)).1 rho = true) :
    let basis := (pairEquiv (3 * n * b + a + n * d) n bits).2
    executeDensity (decodedWord n (basisOutput basis)) =
      allCoinFlatTarget src dst T rho xi omega N K hN b s Bhat jSolver a d bits ∧
      QueryCount (fixedCircuit (basisWord basis)) = 0 ∧
      GateCount (fixedCircuit (basisWord basis)) ≤ n ∧
      (basisOutput basis).length ≤ (4 * n + 19) * n + 1 :=
  actual_fallback_gate_output src dst T rho xi omega N K hN b s Bhat jSolver a d bits hf
