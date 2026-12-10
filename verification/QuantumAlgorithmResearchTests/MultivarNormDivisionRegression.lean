import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialDivisionProgram
import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialDivisionBudget
import QuantumAlgorithmResearch.MultivarNorm.QuadraticNormAttainer
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Arithmetic
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Division
import Qatlib.Concepts.BlockEncoding.Basic
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding

set_option autoImplicit false
set_option warningAsError true
namespace Tests.MultivarNormDivision
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator

example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitSubtract 3 (7 : ℕ).bits (5 : ℕ).bits true =
    (([false,true,false],true),18) := by decide
-- Underflow has carry false; the public nonnegative-difference theorem excludes this branch.
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitSubtract 3 (3 : ℕ).bits (5 : ℕ).bits true =
    (([false,true,true],false),18) := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitSubtract 3 (5 : ℕ).bits (5 : ℕ).bits true =
    (([false,false,false],true),18) := by decide

example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitDivmod (5 : ℕ).bits (17 : ℕ).bits =
    ⟨[true,true,false,false,false],[false,true,false,false,false],144,5⟩ := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitDivmod [true,false,false] [] = ⟨[],[],0,0⟩ := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitDivmod [true,false,false] [true,false,false]).quotient = 1 := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitDivmod [true,true] [false,true]).remainder = 2 := by decide

example : binomialRatFloorDivided (17/5) = (3,144) := by
  norm_num [binomialRatFloorDivided]
  decide
example : binomialRatFloorDivided (-17/5) = (0,0) := by norm_num [binomialRatFloorDivided]
example : (binomialRatFloorDivided (1/5)).1 = 0 := by
  rw [(binomial_rat_floor_divided _).1]
  norm_num

-- A large dividend exercises the all-input theorem without evaluating a giant proof term.
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitDivmod (2 : ℕ).bits (2^256 : ℕ).bits).columns = 257 := by
  have h := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_divmod (2 : ℕ).bits (2^256 : ℕ).bits
    (by rw [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_value_bits]; decide)
  simpa only [Nat.size_eq_bits_len,Nat.size_pow] using h.2.2.2.2.1

example : (binomialSqrtDownDivided (5/2) 2).2 = (74,1026) := by
  norm_num [binomialSqrtDownDivided,binomialRatFloorDivided]
  decide
example (q : ℚ) : (binomialSqrtDownDivided q 0).1.1 = 0 := by
  rw [binomial_sqrt_down_divided_value]
  simp [rationalBinomialSqrtDown]
example : (binomialSqrtDownDivided (-1) 8).2 = (0,0) := by
  norm_num [binomialSqrtDownDivided,binomialRatFloorDivided,binomialRegisterRoot,
    binomialRegisterSqrt,binomialRegisterRun]

example (d z : ℚ × ℚ) (τ η : ℚ) :
    (binomialTargetPacketDivided d z τ η).1.1 = binomialTargetPacket d z τ η := by
  rw [(binomial_target_divided _ _ _ _).1,(binomial_target_registers _ _ _ _).1,
    (binomial_target_packet_traced _ _ _ _).1]

example (η : ℚ) : (binomialTargetPacketDivided (0,0) (0,0) (-1) η).1 =
    (binomialTargetPacketRegisters (0,0) (0,0) (-1) η).1 :=
  (binomial_target_divided _ _ _ _).1

-- Only the root component uses the inherited bound; the division bill is not silently discarded.
example : ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    let r := binomialTargetPacketDivided (1,1) (1,-1) (1/10) (1/1000)
    let L := binomialTargetInputBits (1,1) (1,-1) (1/10) (1/1000)
    let W := 126+36*L
    let p := r.1.1
    let cs := binomialPacketWord (S := Fin 2) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex (1,1)) (rationalBinomialComplex (1,-1))
    r.2.2 ≤ W*(11*(2*W+1)^2+20*(2*W+1)) ∧
    p.bits ≤ 20000+7200*L ∧ r.1.2.length = 6 ∧ binomialTraceSteps r.1.2 ≤ W ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+((1/10 : ℚ) : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding ((p.beta : ℂ)⁻¹ • reenteredQuadraticTarget (rationalBinomialComplex (1,1))
      (rationalBinomialComplex (1,-1)) quadraticSharpTuple)
      (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*((1/1000 : ℚ) : ℝ)) := by
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction quadraticSharpTuple quadratic_sharp_block_contraction
  exact ⟨U,hU,binomial_divided_target_resources (1,1) (1,-1) (1/10) (1/1000)
    (by norm_num) (by norm_num [rationalBinomialComplexSize]) (by norm_num)
    (Fin 2) quadraticSharpTuple U hU hs⟩

#eval let r := binomialTargetPacketDivided (1,1) (1,-1) (1/10) (1/1000)
      (r.1.2.map List.length,r.2.1,r.2.2,r.2.1+r.2.2,r.1.1.bits)
#eval let r := binomialTargetPacketDivided (0,0) (2,0) 1 0
      (r.1.2.map List.length,r.2.1,r.2.2,r.1.1.bits)

end Tests.MultivarNormDivision

namespace Tests.MultivarNormDivision
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator

-- The floor ledger/height bound includes zero targets and the totalized tau=-1 branch.
example (η : ℚ) : (binomialTargetPacketDivided (0,0) (0,0) (-1) η).2.1 ≤
    132*(2141+800*binomialTargetInputBits (0,0) (0,0) (-1) η)^2 :=
  binomial_target_division_input_bound _ _ _ _

-- Both canonical integer operands, not merely the resulting quotient, have bounded width.
example (d z : ℚ × ℚ) (τ η p : ℚ) (hp : p ∈ binomialTargetFloorInputs d z τ η) :
    p.num.natAbs.size+p.den.size ≤ 2*(2141+800*binomialTargetInputBits d z τ η) := by
  have h := (binomial_target_floor_input_bits d z τ η).2 p hp
  have ha := Nat.size_le_size (le_max_left p.num.natAbs p.den)
  have hb := Nat.size_le_size (le_max_right p.num.natAbs p.den)
  dsimp [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight] at h
  omega

-- Tiny nonzero coefficients need no lower magnitude cutoff or positive defect gap.
example (v τ η : ℚ) (hv : 0 < v) (hτ : 0 < τ) :
    let L := binomialTargetInputBits (v,0) (0,-v) τ η
    let W := 126+36*L
    let r := binomialTargetPacketDivided (v,0) (0,-v) τ η
    r.2.1+r.2.2 ≤ 132*(2141+800*L)^2+W*(11*(2*W+1)^2+20*(2*W+1)) := by
  apply binomial_target_divided_input_work _ _ _ _ hτ
  simp only [rationalBinomialComplexSize,abs_zero,abs_neg,abs_of_pos hv]
  linarith

-- The combined bill and the unchanged oracle semantics belong to this single computed target.
example : ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    let r := binomialTargetPacketDivided (1,1) (1,-1) (1/10) (1/1000)
    let L := binomialTargetInputBits (1,1) (1,-1) (1/10) (1/1000)
    let W := 126+36*L
    let K := 2141+800*L
    let p := r.1.1
    let cs := binomialPacketWord (S := Fin 2) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex (1,1)) (rationalBinomialComplex (1,-1))
    r.2.1+r.2.2 ≤ 132*K^2+W*(11*(2*W+1)^2+20*(2*W+1)) ∧
    r.2.1 ≤ 132*K^2 ∧ r.2.2 ≤ W*(11*(2*W+1)^2+20*(2*W+1)) ∧
    p.bits ≤ 20000+7200*L ∧ r.1.2.length = 6 ∧ binomialTraceSteps r.1.2 ≤ W ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+((1/10 : ℚ) : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding ((p.beta : ℂ)⁻¹ • reenteredQuadraticTarget (rationalBinomialComplex (1,1))
      (rationalBinomialComplex (1,-1)) quadraticSharpTuple)
      (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*((1/1000 : ℚ) : ℝ)) := by
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction quadraticSharpTuple quadratic_sharp_block_contraction
  exact ⟨U,hU,binomial_divided_input_target_resources (1,1) (1,-1) (1/10) (1/1000)
    (by norm_num) (by norm_num [rationalBinomialComplexSize]) (by norm_num)
    (Fin 2) quadraticSharpTuple U hU hs⟩

-- Zero precision is still an execution-budget input, not an accuracy guarantee.
example : let r := binomialTargetPacketDivided (0,0) (2,0) 1 0
    let L := binomialTargetInputBits (0,0) (2,0) 1 0
    let W := 126+36*L
    r.2.1+r.2.2 ≤ 132*(2141+800*L)^2+W*(11*(2*W+1)^2+20*(2*W+1)) :=
  binomial_target_divided_input_work _ _ _ _ (by norm_num) (by norm_num [rationalBinomialComplexSize])

#eval let ps := binomialTargetFloorInputs (1,1) (1,-1) (1/10) (1/1000)
      ps.map (fun p => (p.num.natAbs.size,p.den.size,(binomialRatFloorDivided p).2))
#eval let r := binomialTargetPacketDivided (1,1) (1,-1) (1/10) (1/1000)
      let fees := (binomialTargetFloorInputs (1,1) (1,-1) (1/10) (1/1000)).map
        (fun p => (binomialRatFloorDivided p).2)
      (fees.sum,r.2.1,r.2.2,r.2.1+r.2.2,r.1.1.bits)

end Tests.MultivarNormDivision
