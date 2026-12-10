import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialUpperResources
import QuantumAlgorithmResearch.MultivarNorm.QuadraticNormAttainer
import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data
import Qatlib.Concepts.BlockEncoding.Basic
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding

set_option autoImplicit false
set_option warningAsError true
namespace Tests.MultivarNormUpper
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator

example : (BinomialStructural.emit (0 : ℕ)).work = 1 := rfl
example : (BinomialStructural.inspect (fun q : ℚ => |q|) (-3/2)).cells = 0 := rfl
example (r : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run ℕ) (f : ℕ → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run ℤ) :
    (BinomialStructural.chain r f).work = r.work+(f r.value).work+1 := rfl

-- Zero grids and invalid accuracy inputs retain exact old execution, not an accuracy guarantee.
example (c : ℚ × ℚ) : (BinomialStructural.upper c 0).value = BinomialErased.upper c 0 :=
  BinomialStructural.upper_value c 0
example (η : ℚ) : (BinomialStructural.target (0,0) (0,0) (-1) η).value =
    BinomialErased.target (0,0) (0,0) (-1) η := BinomialStructural.target_value _ _ _ _
example (τ η : ℚ) : (BinomialStructural.target (1/(2^256),0) (0,-1/(2^256)) τ η).value =
    BinomialErased.target (1/(2^256),0) (0,-1/(2^256)) τ η := BinomialStructural.target_value _ _ _ _

-- A single C precedes all inputs, including zero and negative precisions.
example : ∃ C : ℕ, ∀ (d z : ℚ × ℚ) (τ η : ℚ),
    (BinomialStructural.target d z τ η).cells ≤ (BinomialStructural.target d z τ η).work ∧
    (BinomialStructural.target d z τ η).work ≤ C*(binomialTargetInputBits d z τ η+1)^4 :=
  BinomialStructural.target_input_budget

-- The realizable noncommuting oracle consumes this same interpreted target and source bill.
example : ∃ C : ℕ, ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    let r := BinomialStructural.target (1,1) (1,-1) (1/10) (1/1000)
    let p := r.value
    let L := binomialTargetInputBits (1,1) (1,-1) (1/10) (1/1000)
    let cs := binomialPacketWord (S := Fin 2) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex (1,1)) (rationalBinomialComplex (1,-1))
    r.cells ≤ r.work ∧ r.work ≤ C*(L+1)^4 ∧ p.bits ≤ 20000+7200*L ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+((1/10 : ℚ) : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding ((p.beta : ℂ)⁻¹ • reenteredQuadraticTarget (rationalBinomialComplex (1,1))
      (rationalBinomialComplex (1,-1)) quadraticSharpTuple)
      (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*((1/1000 : ℚ) : ℝ)) := by
  obtain ⟨C,hC⟩ := BinomialStructural.target_resources
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction quadraticSharpTuple quadratic_sharp_block_contraction
  exact ⟨C,U,hU,hC (1,1) (1,-1) (1/10) (1/1000)
    (by norm_num) (by norm_num [rationalBinomialComplexSize]) (by norm_num)
    (Fin 2) quadraticSharpTuple U hU hs⟩

#eval let r := BinomialStructural.target (1,1) (1,-1) (1/10) (1/1000)
      (r.value == BinomialErased.target (1,1) (1,-1) (1/10) (1/1000),r.value.bits,r.work,r.cells)
#eval let r := BinomialStructural.target (0,0) (2,0) 1 0
      (r.value == BinomialErased.target (0,0) (2,0) 1 0,r.value.bits,r.work,r.cells)
#eval let r := BinomialStructural.precision (1/1000)
      (r.value,r.work,r.cells)

end Tests.MultivarNormUpper
