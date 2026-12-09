import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalGeneratedModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalWord
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.PauliClifford.ExactRank.MatrixTensor
import Qatlib.Concepts.PauliClifford.ExactRank.MeasuredPauliShadows
open Qatlib.Concepts.PauliClifford.ExactRank
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open Qatlib.Concepts.RandCompile.ReferenceModel
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-! Actual generated local runs, starting from their physical basis ket.
Pauli validity follows from the finite I/X/Y/Z factors. The exact word bridge
and its input/local-gate counters require no parameter or success promise. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix
open scoped Classical

private theorem local_pauli_factor_square (a : Fin 4) :
    localPauliMatrix a * localPauliMatrix a = 1 := by
  fin_cases a
  · simp [localPauliMatrix]
  · exact pauliMatrix_mul_self 0
  · exact pauliMatrix_mul_self 1
  · exact pauliMatrix_mul_self 2

/-- Every finite Pauli label string is an involution, including the empty string. -/
theorem regPauliString_square (n : ℕ) (p : Fin n → Fin 4) :
    regPauliString n p * regPauliString n p = 1 := by
  simp only [regPauliString, pauliProductDensity_mul, local_pauli_factor_square,
    pauliProductDensity_one]

private theorem physical_source_ket (n : ℕ) (i₀ : Reg n) :
    localPhysicalEmbed n (Qatlib.Foundations.PureStateMath.Ket ((none : Option (Fin 2)), i₀)) =
      Qatlib.Foundations.PureStateMath.Ket (localPhysicalCode n (none, i₀)) := by
  change reflectionEmbed (2 + n)
    (localLabelJoin n (Qatlib.Foundations.PureStateMath.Ket ((none : Option (Fin 2)), i₀))) = _
  rw [localLabelJoin_ket, reflectionEmbed_ket]
  rfl

/-- G43: original rational parameters generate the actual normalized physical
word, with its own realized input calls and local fixed-gate bound. -/
theorem rational_local_generated_runs :
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (B : Matrix (Reg n) (Reg n) ℂ)
      (a ω t ε : ℚ) (i₀ : Reg n),
      B ∈ Matrix.unitaryGroup (Reg n) ℂ →
      let P := regPauliString n p
      let Q := regPauliString n q
      P ∈ Matrix.unitaryGroup (Reg n) ℂ ∧ Q ∈ Matrix.unitaryGroup (Reg n) ℂ ∧
      P * P = 1 ∧ Q * Q = 1 ∧
      (∀ r : ℕ,
        let word := rationalLocalGeneratedWord n p q a ω t ε i₀ r
        let Y := rationalLocalGeneratedRun n p q B a ω t ε i₀ r
        Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit word ∧
        Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount word = 2 * r + 1 ∧
        Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount word ≤ r * (38 * n + 83) + 2 * n + 5 ∧
        Y = localPhysicalEmbed n (rationalGeneratedRun P Q B a ω t ε i₀ r) ∧
        Qatlib.Foundations.PureStateMath.Normalized Y) := by
  intro n p q B a ω t ε i₀ hB
  dsimp only
  refine ⟨regPauliString_unitary n p, regPauliString_unitary n q,
    regPauliString_square n p, regPauliString_square n q, ?_⟩
  intro r
  let c := rationalGeneratedCoefficients a ω t ε
  let b := rationalGeneratedPrepareBits a ω ε
  have hword := local_physical_word_actual n p q B c.1 c.2.1 c.2.2 b i₀ r hB
  refine ⟨hword.1, hword.2.1, hword.2.2.2.1, ?_, ?_⟩
  · have he := hword.2.2.2.2 (Qatlib.Foundations.PureStateMath.Ket ((none : Option (Fin 2)), i₀))
    rw [physical_source_ket] at he
    simpa only [rationalLocalGeneratedRun, rationalLocalGeneratedWord,
      rationalGeneratedRun, rationalGeneratedWord, ApplyGate, c, b] using he
  · exact normalized_applyGate
      (hword.1.evaluate_unitary (localPhysicalInput_unitary n B hB))
      (normalized_ket (localPhysicalCode n (none, i₀)))

end QuantumAlgorithmResearch.LCHSCommutatorScaling
