import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPacketInputBounds
import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPacketRoot
import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialProgramTrace
import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialSquareCost
import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialArithmeticCost
import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialRegisterProgram
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Arithmetic
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Comparison
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
import Qatlib.Concepts.BlockEncoding.Basic
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding

/-! Permanent full G84/G85 expectations.
The full numerical-gate and instruction-word identity and all signal/oracle
quantifiers are retained independently of the research contract aliases. -/
set_option autoImplicit false
namespace Tests.MultivarNormPacketContracts
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator

def ExpectedG84 : Prop := ∀ (t : ℚ) (d u : ℚ × ℚ) (η : ℚ),
  binomialPacketNumericalGate (binomialProgramPacket t d u η) = binomialApproxNumericalGate t d u η ∧
  ∀ (S : Type) [Fintype S] [DecidableEq S],
    binomialPacketWord (S := S) (binomialProgramPacket t d u η) =
      binomialCoordinateWord (S := S) t (rationalBinomialComplex u) (binomialApproxNumericalGate t d u η) 1

example : ExpectedG84 := binomial_program_packet

#print axioms binomial_program_packet

def ExpectedG85 : Prop := ∀ (d z : ℚ × ℚ) (τ η : ℚ), 0 < τ →
  0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z → 0 < η →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ),
  U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ →
  (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
    Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A →
  let p := binomialTargetPacket d z τ η
  let cs := binomialPacketWord (S := S) p.program
  let Q := (p.beta : ℂ)⁻¹ • reenteredQuadraticTarget (rationalBinomialComplex d) (rationalBinomialComplex z) A
  WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
  Qatlib.Concepts.BlockEncoding.BlockEncoding Q (evaluate (quadraticRaw U) cs)
    quadraticExternal quadraticExternal 1 (20*(η : ℝ))

example : ExpectedG85 := binomial_target_packet_circuit

#print axioms binomial_target_packet_circuit

end Tests.MultivarNormPacketContracts

namespace Tests.MultivarNormPacketContracts
open QuantumAlgorithmResearch.MultivarNorm

-- Independent complete source-budget expectation, not an alias of the proof's type.
def ExpectedG86 : Prop := ∀ (d z : ℚ × ℚ) (τ η : ℚ),
  let L := binomialTargetInputBits d z τ η
  let ε := rationalBinomialComplexSlack τ
  let N := rationalBinomialGrid ε
  let β := rationalBinomialComplexScale d z τ
  let t := rationalBinomialComplexAmplitude d z τ
  let u := rationalBinomialComplexInternal d z τ
  (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight ε).size ≤ 5+2*L ∧ N.size ≤ 16+4*L ∧
  (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (rationalBinomialComplexUpper d ε)).size ≤ 54+22*L ∧
  (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (rationalBinomialComplexUpper z ε)).size ≤ 54+22*L ∧
  (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight β).size ≤ 118+46*L ∧
  (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight t).size ≤ 206+76*L ∧
  (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (d.1/β)).size ≤ 118+47*L ∧
  (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (d.2/β)).size ≤ 118+47*L ∧
  (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight u.1).size ≤ 532+199*L ∧
  (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight u.2).size ≤ 532+199*L

example : ExpectedG86 := binomial_source_height_bits

#print axioms binomial_source_height_bits

-- Eta positivity is not needed for finite storage; semantic accuracy still needs it.
def ExpectedG87 : Prop := ∀ (d z : ℚ × ℚ) (τ η : ℚ), 0 < τ →
  0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z →
  (binomialTargetPacket d z τ η).bits ≤ 20000+7200*binomialTargetInputBits d z τ η

example : ExpectedG87 := binomial_target_input_bits

#print axioms binomial_target_input_bits
#print axioms binomial_target_packet_resources

end Tests.MultivarNormPacketContracts

namespace Tests.MultivarNormPacketContracts
open QuantumAlgorithmResearch.MultivarNorm

/-- Independent complete expected type for the explicit execution backend. -/
def ExpectedG88 : Prop := ∀ n : ℕ,
  (binomialBinarySqrt n).1 = Nat.sqrt n ∧
  (binomialBinarySqrt n).2.length = n.size ∧
  ∀ t ∈ (binomialBinarySqrt n).2,
    t.square = t.candidate*t.candidate ∧ t.bit.size ≤ n.size+1 ∧
    t.candidate.size ≤ n.size+1 ∧ t.square.size ≤ 2*n.size+1

/-- No domain assumptions are omitted from the packet identity: none are needed. -/
def ExpectedG89 : Prop := ∀ (A B : ℤ) (D N : ℕ),
  (binomialIntegerPacketBinary A B D N).1 = binomialIntegerPacket A B D N ∧
  (binomialIntegerPacketBinary A B D N).2.length =
    (⌊(1-rationalBinomialComplexSquare (binomialCommonInput A B D))*(N : ℚ)^2⌋₊).size

example : ExpectedG88 := binomial_binary_sqrt
example : ExpectedG89 := binomial_integer_packet_binary

#print axioms binomial_binary_sqrt
#print axioms binomial_integer_packet_binary
#print axioms binomial_binary_sqrt_down

end Tests.MultivarNormPacketContracts

namespace Tests.MultivarNormPacketContracts
open QuantumAlgorithmResearch.MultivarNorm

-- Full independent expectations for the executed producer, not a type alias of its proof.
def ExpectedG90 : Prop := ∀ (d z : ℚ × ℚ) (τ η : ℚ),
  (binomialTargetPacketTraced d z τ η).1 = binomialTargetPacket d z τ η ∧
  (binomialTargetPacketTraced d z τ η).2.length = 6

def ExpectedG91 : Prop := ∀ (d z : ℚ × ℚ) (τ η : ℚ), 0 < τ →
  0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z →
  let L := binomialTargetInputBits d z τ η
  let traces := (binomialTargetPacketTraced d z τ η).2
  binomialTraceSteps traces ≤ 6*((rationalBinomialGrid (rationalBinomialComplexSlack τ)).size+
    (binomialScalarPrecisionGrid η).size) ∧
  binomialTraceSteps traces ≤ 126+36*L ∧
  (∀ xs ∈ traces, ∀ t ∈ xs,
    t.square = t.candidate*t.candidate ∧ t.bit.size ≤ 33+8*L ∧
    t.candidate.size ≤ 33+8*L ∧ t.square.size ≤ 65+16*L) ∧
  binomialTraceBits traces ≤ (126+36*L)*(131+32*L)

example : ExpectedG90 := binomial_target_packet_traced
example : ExpectedG91 := binomial_target_trace_bounds

#print axioms binomial_target_packet_traced
#print axioms binomial_target_trace_bounds
#print axioms binomial_traced_target_resources

end Tests.MultivarNormPacketContracts

namespace Tests.MultivarNormPacketContracts
open QuantumAlgorithmResearch.MultivarNorm

def ExpectedG92 : Prop := ∀ xs ys : List Bool,
  Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitMul xs ys).1 = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue ys ∧
  (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitMul xs ys).1.length ≤ 2*xs.length+ys.length ∧
  (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitMul xs ys).2 = 5*xs.length^2+6*xs.length*ys.length

def ExpectedG93 : Prop :=
  (∀ (d z : ℚ × ℚ) (τ η : ℚ),
    (binomialTargetPacketBitSquares d z τ η).1 = binomialTargetPacketTraced d z τ η ∧
    (binomialTargetPacketBitSquares d z τ η).2 =
      binomialSquareWork (binomialTargetPacketTraced d z τ η).2) ∧
  (∀ (d z : ℚ × ℚ) (τ η : ℚ), 0 < τ →
    0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z →
    let L := binomialTargetInputBits d z τ η
    (binomialTargetPacketBitSquares d z τ η).2 ≤ 11*(126+36*L)*(33+8*L)^2)

example : ExpectedG92 := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_mul
example : ExpectedG93 := ⟨binomial_target_bit_squares,binomial_target_square_work⟩
#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_mul
#print axioms binomial_target_bit_squares
#print axioms binomial_target_square_work
#print axioms binomial_bit_square_target_resources

end Tests.MultivarNormPacketContracts

namespace Tests.MultivarNormPacketContracts
open QuantumAlgorithmResearch.MultivarNorm

-- Independent full expectations retain both carry conventions and valid input widths.
def ExpectedG94 : Prop :=
  (∀ a b : ℕ, Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialNatAdd a b = (a+b,5*max a.size b.size)) ∧
  (∀ (k : ℕ) (xs ys : List Bool) (c : Bool), xs.length ≤ k → ys.length ≤ k →
    ((Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitCompare k xs ys c).1 = true ↔
      Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs+1 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue ys+c.toNat) ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitCompare k xs ys c).2 = 5*k)

example : ExpectedG94 := ⟨Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_nat_add,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_compare⟩

def ExpectedG95 : Prop :=
  (∀ (d z : ℚ × ℚ) (τ η : ℚ),
    (binomialTargetPacketBitArithmetic d z τ η).1 = binomialTargetPacketTraced d z τ η ∧
    (binomialTargetPacketBitArithmetic d z τ η).2 =
      binomialArithmeticWork (binomialTargetPacketTraced d z τ η).2) ∧
  (∀ (d z : ℚ × ℚ) (τ η : ℚ), 0 < τ →
    0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z →
    let L := binomialTargetInputBits d z τ η
    let S := 126+36*L
    let C := 33+8*L
    (binomialTargetPacketBitArithmetic d z τ η).2 ≤ S*(11*C^2+5*C+5*S))

example : ExpectedG95 := ⟨binomial_target_bit_arithmetic,binomial_target_arithmetic_work⟩

#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_compare
#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_nat_add
#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_nat_le
#print axioms binomial_binary_sqrt_bit_arithmetic
#print axioms binomial_target_bit_arithmetic
#print axioms binomial_target_arithmetic_overhead
#print axioms binomial_target_arithmetic_work
#print axioms binomial_bit_arithmetic_target_resources

end Tests.MultivarNormPacketContracts

namespace Tests.MultivarNormPacketContracts
open QuantumAlgorithmResearch.MultivarNorm

-- The raw-register width and complete decoded trace are part of the expected theorem.
def ExpectedG96 : Prop := ∀ n : ℕ,
  let w := n.size
  let r := binomialRegisterSqrt n.bits
  (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue r.1.1,r.1.2.map BinomialRegisterTrial.decode) = binomialBinarySqrt n ∧
  r.1.2.length = w ∧ r.1.1.length ≤ 2*w+1 ∧
  (∀ t ∈ r.1.2, t.bit.length ≤ 2*w+1 ∧ t.candidate.length ≤ 2*w+1 ∧
    t.square.length ≤ 3*(2*w+1)) ∧
  r.2 ≤ w*(11*(2*w+1)^2+20*(2*w+1))

example : ExpectedG96 := binomial_register_sqrt

def ExpectedG97 : Prop :=
  (∀ (d z : ℚ × ℚ) (τ η : ℚ),
    (binomialTargetPacketRegisters d z τ η).1 = binomialTargetPacketTraced d z τ η ∧
    (binomialTargetPacketRegisters d z τ η).2 ≤
      binomialRegisterWorkBound (binomialTargetPacketTraced d z τ η).2) ∧
  (∀ (d z : ℚ × ℚ) (τ η : ℚ), 0 < τ →
    0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z →
    let S := 126+36*binomialTargetInputBits d z τ η
    (binomialTargetPacketRegisters d z τ η).2 ≤ S*(11*(2*S+1)^2+20*(2*S+1)))

example : ExpectedG97 := ⟨binomial_target_registers,binomial_target_register_work⟩

#print axioms binomial_bit_tail_value
#print axioms binomial_register_sqrt
#print axioms binomial_register_root
#print axioms binomial_target_registers
#print axioms binomial_target_register_work
#print axioms binomial_register_target_resources

end Tests.MultivarNormPacketContracts
