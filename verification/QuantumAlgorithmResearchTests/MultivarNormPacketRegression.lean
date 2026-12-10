import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPacketInputBounds
import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPacketRoot
import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialProgramTrace
import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialSquareCost
import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialArithmeticCost
import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialRegisterProgram
import QuantumAlgorithmResearch.MultivarNorm.QuadraticNormAttainer
import Mathlib.Tactic.NormNum.NatSqrt
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Arithmetic
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Comparison
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
import Qatlib.Concepts.BlockEncoding.Basic
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding

set_option autoImplicit false
set_option warningAsError true

namespace Tests.MultivarNormPacket
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator

example (A B : ℤ) (D N : ℕ) (hD : 0 < D) (hN : 0 < N) :
    (binomialIntegerPacket A B D N).decode = binomialScalarSphere (binomialCommonInput A B D) N :=
  binomial_packet_decode A B D N hD hN

example (A B : ℤ) (D N : ℕ) (hD : 0 < D) (hN : 0 < N) (hc : A^2+B^2 ≤ (D : ℤ)^2) :
    let p := binomialIntegerPacket A B D N
    0 < p.den ∧ p.den ≤ 5*((N : ℤ)*D)^2 ∧
    |p.x| ≤ p.den ∧ |p.y| ≤ p.den ∧ |p.r| ≤ p.den ∧
    p.bits ≤ 4*(3+2*(N.size+D.size))+3 := binomial_packet_storage A B D N hD hN hc

#print axioms QuantumAlgorithmResearch.MultivarNorm.binomial_packet_decode
#print axioms QuantumAlgorithmResearch.MultivarNorm.binomial_packet_storage
#print axioms QuantumAlgorithmResearch.MultivarNorm.binomial_program_packet
#print axioms QuantumAlgorithmResearch.MultivarNorm.binomial_target_packet_circuit

#eval binomialIntegerPacket 1 1 2 16
#eval (binomialIntegerPacket 1 1 2 16).bits

private theorem sample_packet : binomialIntegerPacket 1 1 2 16 = ⟨1728,1728,2404,3428⟩ := by
  norm_num [binomialIntegerPacket,binomialPacketRoot,binomialCommonInput,rationalBinomialComplexSquare]
example : (binomialIntegerPacket 1 1 2 16).decode = (432/857,432/857,601/857) := by
  rw [sample_packet]; norm_num [BinomialScalarPacket.decode]
example : (binomialIntegerPacket 1 1 2 16).bits = 49 := by rw [sample_packet]; decide
example : binomialIntegerPacket 0 0 1 16 = ⟨0,0,1024,1024⟩ := by
  norm_num [binomialIntegerPacket,binomialPacketRoot,binomialCommonInput,rationalBinomialComplexSquare]
example : binomialIntegerPacket 3 4 5 16 = ⟨7680,10240,0,12800⟩ := by
  norm_num [binomialIntegerPacket,binomialPacketRoot,binomialCommonInput,rationalBinomialComplexSquare]
example : (binomialIntegerPacket (-1) 1 2 16).decode = (-432/857,432/857,601/857) := by
  norm_num [BinomialScalarPacket.decode,binomialIntegerPacket,binomialPacketRoot,
    binomialCommonInput,rationalBinomialComplexSquare]

-- This literal contains no coefficients, root function or oracle; it is a saved finite record.
private def savedPurePacket : BinomialProgramPacket :=
  ⟨16,⟨512,0,0,512⟩,⟨0,0,1024,1024⟩,⟨512,0,0,512⟩,true,true⟩

private theorem saved_packet_eq : savedPurePacket = binomialProgramPacket 1 (0,0) (1,0) (9/10) := by
  have hceil : ⌈(400/27 : ℚ)⌉₊ = 15 :=
    (Nat.ceil_eq_iff (by decide)).2 ⟨by norm_num,by norm_num⟩
  have hgrid : binomialScalarPrecisionGrid (9/10) = 16 := by
    unfold binomialScalarPrecisionGrid
    norm_num
    rw [hceil]
  norm_num [savedPurePacket,binomialProgramPacket,hgrid,binomialRationalPacket,binomialIntegerPacket,
    binomialPacketRoot,binomialCommonInput,rationalBinomialComplexSquare,
    binomialRationalCoupling,binomialGradeEnabled]

example (S : Type) [Fintype S] [DecidableEq S] :
    binomialPacketWord (S := S) savedPurePacket =
      binomialCoordinateWord (S := S) 1 (rationalBinomialComplex (1,0))
        (binomialApproxNumericalGate 1 (0,0) (1,0) (9/10)) 1 := by
  rw [saved_packet_eq]
  simpa only [Rat.cast_one] using (binomial_program_packet 1 (0,0) (1,0) (9/10)).2 S

-- Exact zero flags must survive serialization, rather than a floating rank threshold.
example : (binomialProgramPacket 0 (0,0) (0,0) (9/10)).grade0 = false ∧
    (binomialProgramPacket 1 (0,0) (0,0) (9/10)).grade1 = false ∧
    (binomialProgramPacket (1/1000000) (0,0) (0,1) (9/10)).grade1 = true := by
  norm_num [binomialProgramPacket,binomialGradeEnabled]

-- The stored target program runs on an actually realizable, noncommuting original tuple.
example : ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    let p := binomialTargetPacket (1,1) (1,-1) (1/10) (1/1000)
    let cs := binomialPacketWord (S := Fin 2) p.program
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding ((p.beta : ℂ)⁻¹ • reenteredQuadraticTarget (rationalBinomialComplex (1,1))
      (rationalBinomialComplex (1,-1)) quadraticSharpTuple)
      (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*((1/1000 : ℚ) : ℝ)) := by
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction quadraticSharpTuple quadratic_sharp_block_contraction
  exact ⟨U,hU,binomial_target_packet_circuit (1,1) (1,-1) (1/10) (1/1000)
    (by norm_num) (by norm_num [rationalBinomialComplexSize]) (by norm_num)
    (Fin 2) quadraticSharpTuple U hU hs⟩

example (t : ℚ) (d u : ℚ × ℚ) (η : ℚ) (hu : ‖rationalBinomialComplex u‖ ≤ 1)
    (hd : (t : ℝ)^2+‖rationalBinomialComplex d‖ ≤ 1) :
    (binomialProgramPacket t d u η).bits ≤
      47+25*(binomialScalarPrecisionGrid η).size+
        8*((binomialScalarInputDen u).size+
          (binomialScalarInputDen (binomialRationalCoupling t d)).size+t.den.size) :=
  binomial_program_packet_bits t d u η hu hd

example (t : ℚ) (d : ℚ × ℚ) (ht : t^2 ≤ 1) :
    binomialScalarInputDen (binomialRationalCoupling t d) ≤ (d.1.den*d.2.den)*t.den^4 :=
  binomial_coupling_den_bound t d ht

example : binomialScalarInputDen (binomialRationalCoupling 1 (0,0)) = 1 := by
  norm_num [binomialScalarInputDen,binomialRationalCoupling]

#print axioms QuantumAlgorithmResearch.MultivarNorm.binomial_program_input_bits

end Tests.MultivarNormPacket

namespace Tests.MultivarNormPacket
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator

-- Payload accounting includes a sign bit, even for zero, and a positive denominator.
example : binomialRatPayload 0 = 2 := by decide
example : binomialRatPayload (-17/32) = 12 := by
  norm_num [binomialRatPayload]
  decide
example : binomialTargetInputBits (0,0) (0,0) 0 0 = 12 := by decide

example (β : ℚ) (p : BinomialProgramPacket) :
    (BinomialTargetPacket.mk β p).bits = binomialRatPayload β+p.bits := rfl

example (β : ℚ) (p : BinomialProgramPacket) :
    p.bits < (BinomialTargetPacket.mk β p).bits := by
  dsimp [BinomialTargetPacket.bits,binomialRatPayload]
  omega

-- The same saved program can have very different beta payloads.
example : (BinomialTargetPacket.mk (1/2) savedPurePacket).bits <
    (BinomialTargetPacket.mk (1/1048576) savedPurePacket).bits := by
  change binomialRatPayload (1/2)+savedPurePacket.bits <
    binomialRatPayload (1/1048576)+savedPurePacket.bits
  have h : binomialRatPayload (1/2) < binomialRatPayload (1/1048576) := by
    norm_num [binomialRatPayload]
    decide
  omega

-- Original pure-xy input reaches t=1: the singular coupling case is not excluded.
example : rationalBinomialComplexAmplitude (0,0) (2,0) 1 = 1 := by
  norm_num [rationalBinomialComplexAmplitude,rationalBinomialAmplitude,
    rationalBinomialComplexSlack,rationalBinomialComplexUpper,rationalBinomialComplexSize,
    rationalBinomialComplexSquare,rationalBinomialScale,rationalBinomialNorm,
    rationalBinomialGrid,rationalBinomialSqrtDown]

example (τ η : ℚ) (hτ : 0 < τ) :
    (binomialTargetPacket (0,0) (2,0) τ η).bits ≤
      20000+7200*binomialTargetInputBits (0,0) (2,0) τ η :=
  binomial_target_input_bits (0,0) (2,0) τ η hτ (by norm_num [rationalBinomialComplexSize])

-- No lower bound on coefficient size, and no defect spectral-gap hypothesis.
example (r τ η : ℚ) (hr : 0 < r) (hτ : 0 < τ) :
    (binomialTargetPacket (r,0) (0,-r) τ η).bits ≤
      20000+7200*binomialTargetInputBits (r,0) (0,-r) τ η := by
  apply binomial_target_input_bits _ _ _ _ hτ
  simp only [rationalBinomialComplexSize,abs_zero,abs_neg,abs_of_pos hr]
  linarith

-- Zero precision still has a storage bound, but is not used for the circuit error claim.
example : (binomialTargetPacket (0,0) (2,0) 1 0).bits ≤
    20000+7200*binomialTargetInputBits (0,0) (2,0) 1 0 :=
  binomial_target_input_bits _ _ _ _ (by norm_num) (by norm_num [rationalBinomialComplexSize])

-- The payload bound and oracle behavior belong to one record on a realizable noncommuting tuple.
example : ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    let p := binomialTargetPacket (1,1) (1,-1) (1/10) (1/1000)
    let cs := binomialPacketWord (S := Fin 2) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex (1,1)) (rationalBinomialComplex (1,-1))
    p.bits ≤ 20000+7200*binomialTargetInputBits (1,1) (1,-1) (1/10) (1/1000) ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+((1/10 : ℚ) : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding ((p.beta : ℂ)⁻¹ • reenteredQuadraticTarget (rationalBinomialComplex (1,1))
      (rationalBinomialComplex (1,-1)) quadraticSharpTuple)
      (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*((1/1000 : ℚ) : ℝ)) := by
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction quadraticSharpTuple quadratic_sharp_block_contraction
  exact ⟨U,hU,binomial_target_packet_resources (1,1) (1,-1) (1/10) (1/1000)
    (by norm_num) (by norm_num [rationalBinomialComplexSize]) (by norm_num)
    (Fin 2) quadraticSharpTuple U hU hs⟩

#eval let d : ℚ × ℚ := (1,1)
      let z : ℚ × ℚ := (1,-1)
      let p := binomialTargetPacket d z (1/10) (1/1000)
      (binomialTargetInputBits d z (1/10) (1/1000),
        binomialRatPayload p.beta,p.program.bits,p.bits)

end Tests.MultivarNormPacket

namespace Tests.MultivarNormPacket
open QuantumAlgorithmResearch.MultivarNorm

example : binomialBinarySqrt 0 = (0,[]) := rfl

-- Four actual trials, including two rejections before the accepted bits 2 and 1.
example : binomialBinarySqrt 10 =
    (3,[⟨8,8,64⟩,⟨4,4,16⟩,⟨2,2,4⟩,⟨1,3,9⟩]) := by decide

example (k : ℕ) : (binomialBinarySqrt (k*k)).1 = k := by
  rw [(binomial_binary_sqrt _).1,Nat.sqrt_eq]

example : (binomialBinarySqrt (2^256-1)).1 = 2^128-1 := by
  rw [(binomial_binary_sqrt _).1]
  symm
  apply Nat.eq_sqrt.mpr
  norm_num
example : (binomialBinarySqrt (2^256-1)).2.length = 256 := by
  rw [(binomial_binary_sqrt _).2.1]
  have hi : (2^256-1 : ℕ).size ≤ 256 := Nat.size_le.mpr (by norm_num)
  have lo : 255 < (2^256-1 : ℕ).size := Nat.lt_size.mpr (by norm_num)
  omega

example (A B : ℤ) (D N : ℕ) (hD : 0 < D) (hN : 0 < N) :
    (binomialIntegerPacketBinary A B D N).1.decode =
      binomialScalarSphere (binomialCommonInput A B D) N := by
  rw [(binomial_integer_packet_binary A B D N).1]
  exact binomial_packet_decode A B D N hD hN

example : (binomialIntegerPacketBinary 1 1 2 16).1 = ⟨1728,1728,2404,3428⟩ := by
  rw [(binomial_integer_packet_binary _ _ _ _).1]
  exact sample_packet

example : (binomialIntegerPacketBinary 1 1 2 16).2.length = 8 := by
  rw [(binomial_integer_packet_binary _ _ _ _).2]
  norm_num [binomialCommonInput,rationalBinomialComplexSquare]
  decide

-- Unit-circle defect zero requires zero root trials, without an artificial gap.
example : (binomialIntegerPacketBinary 3 4 5 16).2.length = 0 := by
  rw [(binomial_integer_packet_binary _ _ _ _).2]
  norm_num [binomialCommonInput,rationalBinomialComplexSquare]

-- Zero grid and denominator still preserve the totalized old packet semantics.
example (A B : ℤ) : (binomialIntegerPacketBinary A B 0 0).1 =
    binomialIntegerPacket A B 0 0 := (binomial_integer_packet_binary _ _ _ _).1

example (q : ℚ) (N : ℕ) :
    ((binomialBinarySqrt ⌊q*(N : ℚ)^2⌋₊).1 : ℚ)/N = rationalBinomialSqrtDown q N :=
  binomial_binary_sqrt_down q N

#eval let r := binomialIntegerPacketBinary 1 1 2 16
      (r.1,r.2.length)

end Tests.MultivarNormPacket

namespace Tests.MultivarNormPacket
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator

-- The actual lower-root value is computed by the very trace being returned.
example : binomialSqrtDownTraced (5/8) 4 =
    (3/4,[⟨8,8,64⟩,⟨4,4,16⟩,⟨2,2,4⟩,⟨1,3,9⟩]) := by
  have hm : ⌊(5/8 : ℚ)*(4 : ℚ)^2⌋₊ = 10 := by norm_num
  have hr : binomialBinarySqrt 10 =
      (3,[⟨8,8,64⟩,⟨4,4,16⟩,⟨2,2,4⟩,⟨1,3,9⟩]) := by decide
  change (((binomialBinarySqrt ⌊(5/8 : ℚ)*4^2⌋₊).1 : ℚ)/4,
    (binomialBinarySqrt ⌊(5/8 : ℚ)*4^2⌋₊).2) = _
  rw [hm,hr]
  norm_num

-- Zero target and singular relative slack do not weaken the unconditional producer identity.
example (η : ℚ) : (binomialTargetPacketTraced (0,0) (0,0) (-1) η).1 =
    binomialTargetPacket (0,0) (0,0) (-1) η :=
  (binomial_target_packet_traced _ _ _ _).1

-- Zero precision is allowed for execution counts, not for the circuit error theorem.
example : binomialTraceSteps (binomialTargetPacketTraced (0,0) (2,0) 1 0).2 ≤
    126+36*binomialTargetInputBits (0,0) (2,0) 1 0 :=
  (binomial_target_trace_bounds _ _ _ _ (by norm_num)
    (by norm_num [rationalBinomialComplexSize])).2.1

example : binomialTraceSteps [] = 0 ∧ binomialTraceBits [] = 0 := ⟨rfl,rfl⟩

-- No hidden positive lower bound on the coefficient magnitude.
example (r τ η : ℚ) (hr : 0 < r) (hτ : 0 < τ) :
    binomialTraceSteps (binomialTargetPacketTraced (r,0) (0,-r) τ η).2 ≤
      126+36*binomialTargetInputBits (r,0) (0,-r) τ η := by
  apply (binomial_target_trace_bounds _ _ _ _ hτ ?_).2.1
  simp only [rationalBinomialComplexSize,abs_zero,abs_neg,abs_of_pos hr]
  linarith

-- A single actually produced record has both the root budget and noncommuting oracle semantics.
example : ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    let run := binomialTargetPacketTraced (1,1) (1,-1) (1/10) (1/1000)
    let p := run.1
    let cs := binomialPacketWord (S := Fin 2) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex (1,1)) (rationalBinomialComplex (1,-1))
    let L := binomialTargetInputBits (1,1) (1,-1) (1/10) (1/1000)
    p.bits ≤ 20000+7200*L ∧ run.2.length = 6 ∧ binomialTraceSteps run.2 ≤ 126+36*L ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+((1/10 : ℚ) : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding ((p.beta : ℂ)⁻¹ • reenteredQuadraticTarget (rationalBinomialComplex (1,1))
      (rationalBinomialComplex (1,-1)) quadraticSharpTuple)
      (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*((1/1000 : ℚ) : ℝ)) := by
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction quadraticSharpTuple quadratic_sharp_block_contraction
  exact ⟨U,hU,binomial_traced_target_resources (1,1) (1,-1) (1/10) (1/1000)
    (by norm_num) (by norm_num [rationalBinomialComplexSize]) (by norm_num)
    (Fin 2) quadraticSharpTuple U hU hs⟩

-- Executed diagnostics: root groups, trial count, trace payload and unchanged target payload.
#eval let run := binomialTargetPacketTraced (1,1) (1,-1) (1/10) (1/1000)
      (run.2.map List.length,binomialTraceSteps run.2,binomialTraceBits run.2,run.1.bits)
#eval let run := binomialTargetPacketTraced (0,0) (2,0) 1 0
      (run.2.map List.length,binomialTraceSteps run.2,binomialTraceBits run.2)

end Tests.MultivarNormPacket

namespace Tests.MultivarNormPacket
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator

-- The final carry is retained, not silently truncated modulo the declared width.
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAdd 3 [true,true,true] [true] false =
    ([false,false,false,true],15) := by decide

-- Unequal widths and leading zeros are covered by the actual Boolean operations.
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitMul [true,true] [true,false,true] =
    ([true,true,true,true,false,false,false],56) := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitMul [false,false] [] = ([false,false,false,false],20) := by decide
example (ys : List Bool) : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitMul [] ys = ([],0) := rfl

-- A large input does not need kernel evaluation of all multiplier cells.
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitMul (2^256 : ℕ).bits (2^256 : ℕ).bits).2 = 11*257^2 := by
  rw [(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_square _).2,Nat.size_pow]

example : binomialBinarySqrtBitSquares 10 =
    ((3,[⟨8,8,64⟩,⟨4,4,16⟩,⟨2,2,4⟩,⟨1,3,9⟩]),363) := by
  rw [binomial_binary_sqrt_bit_squares]
  decide

example (η : ℚ) : (binomialTargetPacketBitSquares (0,0) (0,0) (-1) η).1.1 =
    binomialTargetPacket (0,0) (0,0) (-1) η := by
  rw [(binomial_target_bit_squares _ _ _ _).1,(binomial_target_packet_traced _ _ _ _).1]

example : ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    let r := binomialTargetPacketBitSquares (1,1) (1,-1) (1/10) (1/1000)
    let L := binomialTargetInputBits (1,1) (1,-1) (1/10) (1/1000)
    let p := r.1.1
    let cs := binomialPacketWord (S := Fin 2) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex (1,1)) (rationalBinomialComplex (1,-1))
    r.2 ≤ 11*(126+36*L)*(33+8*L)^2 ∧ p.bits ≤ 20000+7200*L ∧
    r.1.2.length = 6 ∧ binomialTraceSteps r.1.2 ≤ 126+36*L ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+((1/10 : ℚ) : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding ((p.beta : ℂ)⁻¹ • reenteredQuadraticTarget (rationalBinomialComplex (1,1))
      (rationalBinomialComplex (1,-1)) quadraticSharpTuple)
      (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*((1/1000 : ℚ) : ℝ)) := by
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction quadraticSharpTuple quadratic_sharp_block_contraction
  exact ⟨U,hU,binomial_bit_square_target_resources (1,1) (1,-1) (1/10) (1/1000)
    (by norm_num) (by norm_num [rationalBinomialComplexSize]) (by norm_num)
    (Fin 2) quadraticSharpTuple U hU hs⟩

#eval let r := binomialTargetPacketBitSquares (1,1) (1,-1) (1/10) (1/1000)
      (r.1.2.map List.length,binomialTraceSteps r.1.2,r.2,r.1.1.bits)
#eval let r := binomialTargetPacketBitSquares (0,0) (2,0) 1 0
      (r.1.2.map List.length,r.2)

end Tests.MultivarNormPacket

namespace Tests.MultivarNormPacket
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator

example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialNatAdd 7 1 = (8,15) := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialNatLE 0 0 = (true,0) := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialNatLE 7 8 = (true,20) := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialNatLE 8 7 = (false,20) := by decide

-- Carry true is <=, carry false is <, including redundant high zero bits.
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitCompare 4 [true,false,false] [true] true = (true,20) := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitCompare 4 [true,false,false] [true] false = (false,20) := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitCompare 3 [] [false,false,false] true = (true,15) := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitCompare 3 [false,false,true] [true,true] true = (false,15) := by decide

-- Wide equality is a semantic consequence, not an increased kernel recursion budget.
example : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialNatLE (2^256) (2^256)).1 = true ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialNatLE (2^256) (2^256)).2 = 1285 := by
  have h := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_nat_le (2^256) (2^256)
  refine ⟨h.1.mpr le_rfl,?_⟩
  simpa only [Nat.size_pow,max_self] using h.2

example : binomialBinarySqrtBitArithmetic 10 =
    ((3,[⟨8,8,64⟩,⟨4,4,16⟩,⟨2,2,4⟩,⟨1,3,9⟩]),518) := by
  rw [binomial_binary_sqrt_bit_arithmetic]
  have h : binomialBinarySqrt 10 = (3,[⟨8,8,64⟩,⟨4,4,16⟩,⟨2,2,4⟩,⟨1,3,9⟩]) := by decide
  rw [h]
  decide

example (η : ℚ) : (binomialTargetPacketBitArithmetic (0,0) (0,0) (-1) η).1.1 =
    binomialTargetPacket (0,0) (0,0) (-1) η := by
  rw [(binomial_target_bit_arithmetic _ _ _ _).1,(binomial_target_packet_traced _ _ _ _).1]

example (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) :
    (binomialTargetPacketBitSquares d z τ η).2 ≤ (binomialTargetPacketBitArithmetic d z τ η).2 := by
  rw [(binomial_target_bit_squares _ _ _ _).2]
  exact (binomial_target_arithmetic_overhead _ _ _ _ hτ hc).1

-- A real noncommuting oracle consumes the same costed result, with the old error premise.
example : ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    let r := binomialTargetPacketBitArithmetic (1,1) (1,-1) (1/10) (1/1000)
    let L := binomialTargetInputBits (1,1) (1,-1) (1/10) (1/1000)
    let p := r.1.1
    let cs := binomialPacketWord (S := Fin 2) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex (1,1)) (rationalBinomialComplex (1,-1))
    r.2 ≤ (126+36*L)*(11*(33+8*L)^2+5*(33+8*L)+5*(126+36*L)) ∧
    p.bits ≤ 20000+7200*L ∧ r.1.2.length = 6 ∧ binomialTraceSteps r.1.2 ≤ 126+36*L ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+((1/10 : ℚ) : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding ((p.beta : ℂ)⁻¹ • reenteredQuadraticTarget (rationalBinomialComplex (1,1))
      (rationalBinomialComplex (1,-1)) quadraticSharpTuple)
      (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*((1/1000 : ℚ) : ℝ)) := by
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction quadraticSharpTuple quadratic_sharp_block_contraction
  exact ⟨U,hU,binomial_bit_arithmetic_target_resources (1,1) (1,-1) (1/10) (1/1000)
    (by norm_num) (by norm_num [rationalBinomialComplexSize]) (by norm_num)
    (Fin 2) quadraticSharpTuple U hU hs⟩

#eval let r := binomialTargetPacketBitArithmetic (1,1) (1,-1) (1/10) (1/1000)
      (r.1.2.map List.length,binomialTraceSteps r.1.2,binomialSquareWork r.1.2,r.2,r.1.1.bits)
#eval let r := binomialTargetPacketBitArithmetic (0,0) (2,0) 1 0
      (r.1.2.map List.length,binomialSquareWork r.1.2,r.2)

end Tests.MultivarNormPacket

namespace Tests.MultivarNormPacket
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator

-- Numeric halving is realized by tail even when redundant high zeros remain.
example : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue [true,false,true,false].tail = 2 := by decide
example : binomialRegisterSqrt [] = (([],[]),0) := by decide
example : (binomialRegisterSqrt (10 : ℕ).bits).1.1 = [true,true,false,false] := by decide
example : ((binomialRegisterSqrt (10 : ℕ).bits).1.2.map (fun t => t.candidate.length)) =
    [5,4,3,4] := by decide

-- Padding is not normalized for free: this schedule differs from the old 518-gate run.
example : binomialRegisterRoot 10 =
    ((3,[⟨8,8,64⟩,⟨4,4,16⟩,⟨2,2,4⟩,⟨1,3,9⟩]),1026) := by decide

example (n : ℕ) : (binomialRegisterRoot n).1.1 = Nat.sqrt n := by
  rw [(binomial_register_root n).1,(binomial_binary_sqrt n).1]

-- Large-input widths use the full theorem, without relaxing kernel limits.
example : (binomialRegisterSqrt (2^256 : ℕ).bits).1.1.length ≤ 515 := by
  have h := (binomial_register_sqrt (2^256)).2.2.1
  simpa only [Nat.size_pow] using h

example (η : ℚ) : (binomialTargetPacketRegisters (0,0) (0,0) (-1) η).1.1 =
    binomialTargetPacket (0,0) (0,0) (-1) η := by
  rw [(binomial_target_registers _ _ _ _).1,(binomial_target_packet_traced _ _ _ _).1]

-- The original noncommuting access model consumes the very register-produced target.
example : ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    let r := binomialTargetPacketRegisters (1,1) (1,-1) (1/10) (1/1000)
    let L := binomialTargetInputBits (1,1) (1,-1) (1/10) (1/1000)
    let W := 126+36*L
    let p := r.1.1
    let cs := binomialPacketWord (S := Fin 2) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex (1,1)) (rationalBinomialComplex (1,-1))
    r.2 ≤ W*(11*(2*W+1)^2+20*(2*W+1)) ∧
    p.bits ≤ 20000+7200*L ∧ r.1.2.length = 6 ∧ binomialTraceSteps r.1.2 ≤ W ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+((1/10 : ℚ) : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding ((p.beta : ℂ)⁻¹ • reenteredQuadraticTarget (rationalBinomialComplex (1,1))
      (rationalBinomialComplex (1,-1)) quadraticSharpTuple)
      (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*((1/1000 : ℚ) : ℝ)) := by
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction quadraticSharpTuple quadratic_sharp_block_contraction
  exact ⟨U,hU,binomial_register_target_resources (1,1) (1,-1) (1/10) (1/1000)
    (by norm_num) (by norm_num [rationalBinomialComplexSize]) (by norm_num)
    (Fin 2) quadraticSharpTuple U hU hs⟩

#eval let r := binomialTargetPacketRegisters (1,1) (1,-1) (1/10) (1/1000)
      (r.1.2.map List.length,binomialTraceSteps r.1.2,r.2,r.1.1.bits)
#eval let r := binomialTargetPacketRegisters (0,0) (2,0) 1 0
      (r.1.2.map List.length,r.2,r.1.1.bits)

end Tests.MultivarNormPacket
