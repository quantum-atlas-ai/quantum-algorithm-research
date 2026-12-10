module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialUpperBounds
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialUpperSemantics
public import Qatlib.Concepts.BlockEncoding.Basic

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding

/-! # The complete source budget and the original quantum-query consumer

This finishes source-tariff aggregation, not a concrete-machine simulation or a
bound on peak live memory. The uniform constant is not optimized or data-dependent.
-/
namespace QuantumAlgorithmResearch.MultivarNorm.BinomialStructural
open Matrix

/-- A single input-independent budget accompanies the same actual output record. -/
theorem target_resources : ∃ C : ℕ, ∀ (d z : ℚ × ℚ) (τ η : ℚ),
    0 < τ → 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z → 0 < η →
    ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ),
    U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ →
    (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
      Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A →
    let r := target d z τ η
    let p := r.value
    let L := binomialTargetInputBits d z τ η
    let cs := binomialPacketWord (S := S) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex d) (rationalBinomialComplex z)
    let Q := (p.beta : ℂ)⁻¹ • reenteredQuadraticTarget (rationalBinomialComplex d) (rationalBinomialComplex z) A
    r.cells ≤ r.work ∧ r.work ≤ C*(L+1)^4 ∧ p.bits ≤ 20000+7200*L ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+(τ : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding Q (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*(η : ℝ)) := by
  obtain ⟨C,hC⟩ := target_input_budget
  refine ⟨C,?_⟩
  intro d z τ η hτ hc hη S _ _ A U hU hs
  refine ⟨(hC d z τ η).1,(hC d z τ η).2,?_⟩
  rw [target_value]
  exact binomial_erased_target_resources d z τ η hτ hc hη S A U hU hs

end QuantumAlgorithmResearch.MultivarNorm.BinomialStructural
