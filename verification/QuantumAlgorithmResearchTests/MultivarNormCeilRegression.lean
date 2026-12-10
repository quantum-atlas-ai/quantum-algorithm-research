import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialGridProgram
import QuantumAlgorithmResearch.MultivarNorm.QuadraticNormAttainer
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
import Qatlib.Concepts.BlockEncoding.Basic
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding

set_option autoImplicit false
set_option warningAsError true
namespace Tests.MultivarNormCeil
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator

example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAny [false,false,false] = (false,3) := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAny [false,true,false] = (true,3) := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAny [] = (false,0) := by decide

-- A nonzero remainder rounds once; the grid increment is a separate full-adder call.
example : binomialRatGridCeil (17/5) = (5,204) := by
  norm_num [binomialRatGridCeil,binomialRatCeilBits]
  decide
example : binomialRatGridCeil (1/2) = (2,26) := by
  norm_num [binomialRatGridCeil,binomialRatCeilBits]
  decide

-- Exact integers do not acquire a spurious rounding increment.
example : binomialRatGridCeil 3 = (4,60) := by decide
example : binomialRatGridCeil 0 = (1,5) := by decide
example : binomialRatGridCeil (-17/5) = (1,5) := by
  norm_num [binomialRatGridCeil,binomialRatCeilBits,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAdd,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialFullAdder,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue]

-- For arbitrarily tiny positive inputs the generated grid is still two, not one.
example (q : ℚ) (hq : 0 < q) (h1 : q ≤ 1) : (binomialRatGridCeil q).1 = 2 := by
  rw [(binomial_rat_grid_ceil q).1]
  have he : ⌈q⌉₊ = 1 := (Nat.ceil_eq_iff (by decide : (1 : ℕ) ≠ 0)).2 (by simpa using And.intro hq h1)
  rw [he]

example (n : ℕ) : (binomialRatGridCeil (n : ℚ)).1 = n+1 := by
  simpa using (binomial_rat_grid_ceil (n : ℚ)).1

example (η : ℚ) : (binomialTargetPacketGridded (0,0) (0,0) (-1) η).1 =
    (binomialTargetPacketDivided (0,0) (0,0) (-1) η).1 :=
  (binomial_target_gridded _ _ _ _).1

example (d z : ℚ × ℚ) (τ η : ℚ) :
    (binomialTargetPacketGridded d z τ η).1.1 = binomialTargetPacket d z τ η := by
  rw [(binomial_target_gridded _ _ _ _).1,(binomial_target_divided _ _ _ _).1,
    (binomial_target_registers _ _ _ _).1,(binomial_target_packet_traced _ _ _ _).1]

example (d z : ℚ × ℚ) (τ η : ℚ) :
    let r := binomialTargetPacketGridded d z τ η
    let old := binomialTargetPacketDivided d z τ η
    old.2.1+old.2.2 ≤ r.2.1+r.2.2.1+r.2.2.2 := by
  dsimp only
  rw [(binomial_target_gridded _ _ _ _).2.1]
  omega

-- A realizable noncommuting oracle consumes the exact same grid-generated record.
example : ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    let r := binomialTargetPacketGridded (1,1) (1,-1) (1/10) (1/1000)
    let L := binomialTargetInputBits (1,1) (1,-1) (1/10) (1/1000)
    let J := 15+4*L
    let K := 2141+800*L
    let W := 126+36*L
    let G := 44*J^2+24*J+10
    let R := W*(11*(2*W+1)^2+20*(2*W+1))
    let p := r.1.1
    let cs := binomialPacketWord (S := Fin 2) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex (1,1)) (rationalBinomialComplex (1,-1))
    r.2.1+r.2.2.1+r.2.2.2 ≤ G+132*K^2+R ∧ r.2.1 ≤ G ∧
    r.2.2.1+r.2.2.2 ≤ 132*K^2+R ∧ r.2.2.1 ≤ 132*K^2 ∧ r.2.2.2 ≤ R ∧
    p.bits ≤ 20000+7200*L ∧ r.1.2.length = 6 ∧ binomialTraceSteps r.1.2 ≤ W ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+((1/10 : ℚ) : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding ((p.beta : ℂ)⁻¹ • reenteredQuadraticTarget (rationalBinomialComplex (1,1))
      (rationalBinomialComplex (1,-1)) quadraticSharpTuple)
      (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*((1/1000 : ℚ) : ℝ)) := by
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction quadraticSharpTuple quadratic_sharp_block_contraction
  exact ⟨U,hU,binomial_gridded_target_resources (1,1) (1,-1) (1/10) (1/1000)
    (by norm_num) (by norm_num [rationalBinomialComplexSize]) (by norm_num)
    (Fin 2) quadraticSharpTuple U hU hs⟩

#eval let r := binomialTargetPacketGridded (1,1) (1,-1) (1/10) (1/1000)
      (r.1.2.map List.length,r.2,r.2.1+r.2.2.1+r.2.2.2,r.1.1.bits)
#eval let r := binomialTargetPacketGridded (0,0) (2,0) 1 0
      (r.1.2.map List.length,r.2,r.1.1.bits)

end Tests.MultivarNormCeil
