module

public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Comparison
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialSquareCost
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Arithmetic
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPacketData
public import Qatlib.Concepts.BlockEncoding.Basic

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding

/-! # Actual addition, square and comparison work in the shared root producer

All three values determine the same execution, rather than being charged by a replay.
Halving, initial shifts, conversions, rational arithmetic and machine overhead remain separate.
-/
namespace QuantumAlgorithmResearch.MultivarNorm

private theorem run_arithmetic_spec (n k a p : ℕ) :
    (binomialSqrtRunBitArithmetic n k a p).1 = binomialSqrtRun n k a p ∧
    (binomialSqrtRunBitArithmetic n k a p).2 =
      ((binomialSqrtRun n k a p).2.map (BinomialSqrtTrial.arithmeticGates n.size)).sum := by
  induction k generalizing a p with
  | zero => simp [binomialSqrtRunBitArithmetic,binomialSqrtRun]
  | succ k ih =>
    have ha := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_nat_add a (p/2)
    have hm := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_square (a+p/2)
    have hc := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_nat_le ((a+p/2)*(a+p/2)) n
    have hr := ih (if (a+p/2)*(a+p/2) ≤ n then a+p/2 else a) (p/2)
    simp only [binomialSqrtRunBitArithmetic,binomialSqrtRun,ha,hm.1,hm.2,
      hc.1,hc.2,hr.1,hr.2,List.map_cons,List.sum_cons,
      BinomialSqrtTrial.arithmeticGates,Nat.add_sub_cancel]
    trivial

/-- All three Boolean operations preserve the exact root and every accepted/rejected trial. -/
theorem binomial_binary_sqrt_bit_arithmetic (n : ℕ) :
    binomialBinarySqrtBitArithmetic n =
      (binomialBinarySqrt n,binomialArithmeticWork [(binomialBinarySqrt n).2]) := by
  apply Prod.ext
  · exact (run_arithmetic_spec n n.size 0 (1 <<< n.size)).1
  · simp only [binomialArithmeticWork,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,(binomial_binary_sqrt n).2.1]
    exact (run_arithmetic_spec n n.size 0 (1 <<< n.size)).2

private theorem sqrt_down_spec (q : ℚ) (N : ℕ) :
    binomialSqrtDownBitArithmetic q N =
      (binomialSqrtDownTraced q N,binomialArithmeticWork [(binomialSqrtDownTraced q N).2]) := by
  simp only [binomialSqrtDownBitArithmetic,binomialSqrtDownTraced,binomial_binary_sqrt_bit_arithmetic]

private theorem upper_spec (c : ℚ × ℚ) (ε : ℚ) :
    binomialComplexUpperBitArithmetic c ε =
      (binomialComplexUpperTraced c ε,binomialArithmeticWork [(binomialComplexUpperTraced c ε).2]) := by
  simp only [binomialComplexUpperBitArithmetic,binomialComplexUpperTraced,sqrt_down_spec]

private theorem integer_spec (A B : ℤ) (D N : ℕ) :
    binomialIntegerPacketBitArithmetic A B D N =
      (binomialIntegerPacketBinary A B D N,
        binomialArithmeticWork [(binomialIntegerPacketBinary A B D N).2]) := by
  simp only [binomialIntegerPacketBitArithmetic,binomialIntegerPacketBinary,binomial_binary_sqrt_bit_arithmetic]

private theorem rational_spec (c : ℚ × ℚ) (N : ℕ) :
    binomialRationalPacketBitArithmetic c N =
      (binomialRationalPacketTraced c N,binomialArithmeticWork [(binomialRationalPacketTraced c N).2]) := by
  exact integer_spec _ _ _ _

private theorem program_spec (t : ℚ) (d u : ℚ × ℚ) (η : ℚ) :
    binomialProgramPacketBitArithmetic t d u η =
      (binomialProgramPacketTraced t d u η,binomialArithmeticWork (binomialProgramPacketTraced t d u η).2) := by
  simp only [binomialProgramPacketBitArithmetic,binomialProgramPacketTraced,rational_spec]
  simp [binomialArithmeticWork,Nat.add_assoc]

/-- The actual candidate and decision computations preserve the whole target and trace. -/
theorem binomial_target_bit_arithmetic (d z : ℚ × ℚ) (τ η : ℚ) :
    (binomialTargetPacketBitArithmetic d z τ η).1 = binomialTargetPacketTraced d z τ η ∧
    (binomialTargetPacketBitArithmetic d z τ η).2 =
      binomialArithmeticWork (binomialTargetPacketTraced d z τ η).2 := by
  have he : binomialTargetPacketBitArithmetic d z τ η =
      (binomialTargetPacketTraced d z τ η,binomialArithmeticWork (binomialTargetPacketTraced d z τ η).2) := by
    simp only [binomialTargetPacketBitArithmetic,binomialTargetPacketTraced,upper_spec,
      sqrt_down_spec,program_spec]
    simp [binomialArithmeticWork,Nat.add_assoc]
  exact ⟨congrArg (fun r => r.1) he,congrArg (fun r => r.2) he⟩

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

private theorem trial_extra (t : BinomialSqrtTrial) (C S w : ℕ)
    (hc : t.candidate.size ≤ C) (hb : t.bit.size ≤ C)
    (hs : t.square.size ≤ S) (hw : w ≤ S) :
    11*t.candidate.size^2 ≤ t.arithmeticGates w ∧
    t.arithmeticGates w ≤ 11*t.candidate.size^2+5*C+5*S := by
  have ha := Nat.size_le_size (Nat.sub_le t.candidate t.bit)
  have hm : max (t.candidate-t.bit).size t.bit.size ≤ C := max_le (ha.trans hc) hb
  have hn : max t.square.size w ≤ S := max_le hs hw
  have hm' := Nat.mul_le_mul_left 5 hm
  have hn' := Nat.mul_le_mul_left 5 hn
  unfold BinomialSqrtTrial.arithmeticGates
  constructor <;> omega

private theorem list_extra (xs : List BinomialSqrtTrial) (C S w : ℕ) (hw : w ≤ S)
    (h : ∀ t ∈ xs, t.candidate.size ≤ C ∧ t.bit.size ≤ C ∧ t.square.size ≤ S) :
    (xs.map (fun t => 11*t.candidate.size^2)).sum ≤ (xs.map (BinomialSqrtTrial.arithmeticGates w)).sum ∧
    (xs.map (BinomialSqrtTrial.arithmeticGates w)).sum ≤
      (xs.map (fun t => 11*t.candidate.size^2)).sum+xs.length*(5*C+5*S) := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    obtain ⟨hc,hb,hs⟩ := h t (by simp)
    obtain ⟨hl,hu⟩ := trial_extra t C S w hc hb hs hw
    obtain ⟨hxl,hxu⟩ := ih (fun u hu => h u (by simp [hu]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    constructor <;> omega

private theorem group_length_le (traces : List (List BinomialSqrtTrial))
    (xs : List BinomialSqrtTrial) (hxs : xs ∈ traces) : xs.length ≤ binomialTraceSteps traces := by
  induction traces with
  | nil => simp at hxs
  | cons ys traces ih =>
    simp only [List.mem_cons] at hxs
    rcases hxs with rfl | hxs
    · simp only [binomialTraceSteps,List.map_cons,List.sum_cons]; omega
    · have h := ih hxs
      simp only [binomialTraceSteps,List.map_cons,List.sum_cons] at h ⊢
      omega

private theorem traces_extra (traces : List (List BinomialSqrtTrial)) (C S : ℕ)
    (h : ∀ xs ∈ traces, xs.length ≤ S ∧
      ∀ t ∈ xs, t.candidate.size ≤ C ∧ t.bit.size ≤ C ∧ t.square.size ≤ S) :
    binomialSquareWork traces ≤ binomialArithmeticWork traces ∧
    binomialArithmeticWork traces ≤ binomialSquareWork traces+binomialTraceSteps traces*(5*C+5*S) := by
  induction traces with
  | nil => simp [binomialSquareWork,binomialArithmeticWork,binomialTraceSteps]
  | cons xs traces ih =>
    obtain ⟨hw,hxs⟩ := h xs (by simp)
    obtain ⟨hl,hu⟩ := list_extra xs C S xs.length hw hxs
    obtain ⟨htl,htu⟩ := ih (fun ys hy => h ys (by simp [hy]))
    simp only [binomialSquareWork,binomialArithmeticWork,binomialTraceSteps,List.map_cons,
      List.sum_cons,Nat.add_mul] at *
    constructor <;> omega

/-- Addition/comparison add at most quadratic work to the already counted trial squares. -/
theorem binomial_target_arithmetic_overhead (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) :
    let L := binomialTargetInputBits d z τ η
    let S := 126+36*L
    let C := 33+8*L
    let traces := (binomialTargetPacketTraced d z τ η).2
    binomialSquareWork traces ≤ (binomialTargetPacketBitArithmetic d z τ η).2 ∧
    (binomialTargetPacketBitArithmetic d z τ η).2 ≤ binomialSquareWork traces+5*S*(C+S) := by
  let L := binomialTargetInputBits d z τ η
  let S := 126+36*L
  let C := 33+8*L
  let traces := (binomialTargetPacketTraced d z τ η).2
  obtain ⟨_,hs,hw,_⟩ := binomial_target_trace_bounds d z τ η hτ hc
  have h : ∀ xs ∈ traces, xs.length ≤ S ∧
      ∀ t ∈ xs, t.candidate.size ≤ C ∧ t.bit.size ≤ C ∧ t.square.size ≤ S := by
    intro xs hx
    refine ⟨(group_length_le traces xs hx).trans hs,?_⟩
    intro t ht
    obtain ⟨_,hb,hc,hq⟩ := hw xs hx t ht
    exact ⟨hc,hb,by dsimp [S,L]; omega⟩
  obtain ⟨hl,hu⟩ := traces_extra traces C S h
  rw [(binomial_target_bit_arithmetic d z τ η).2]
  refine ⟨hl,?_⟩
  calc
    binomialArithmeticWork traces ≤ binomialSquareWork traces+binomialTraceSteps traces*(5*C+5*S) := hu
    _ ≤ binomialSquareWork traces+S*(5*C+5*S) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _
    _ = binomialSquareWork traces+5*S*(C+S) := by ring

/-- All charged trial arithmetic has a cubic Boolean-gate bound, not a machine-time bound. -/
theorem binomial_target_arithmetic_work (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) :
    let L := binomialTargetInputBits d z τ η
    let S := 126+36*L
    let C := 33+8*L
    (binomialTargetPacketBitArithmetic d z τ η).2 ≤ S*(11*C^2+5*C+5*S) := by
  have h := (binomial_target_arithmetic_overhead d z τ η hτ hc).2
  have hs := binomial_target_square_work d z τ η hτ hc
  rw [(binomial_target_bit_squares d z τ η).2] at hs
  dsimp only
  nlinarith

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- One actual Boolean-arithmetic run supplies both its gate work and the original-query semantics. -/
theorem binomial_bit_arithmetic_target_resources (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) (hη : 0 < η)
    (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ)
    (hs : (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
      Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A) :
    let r := binomialTargetPacketBitArithmetic d z τ η
    let L := binomialTargetInputBits d z τ η
    let p := r.1.1
    let cs := binomialPacketWord (S := S) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex d) (rationalBinomialComplex z)
    let Q := (p.beta : ℂ)⁻¹ •
      reenteredQuadraticTarget (rationalBinomialComplex d) (rationalBinomialComplex z) A
    r.2 ≤ (126+36*L)*(11*(33+8*L)^2+5*(33+8*L)+5*(126+36*L)) ∧
    p.bits ≤ 20000+7200*L ∧ r.1.2.length = 6 ∧ binomialTraceSteps r.1.2 ≤ 126+36*L ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+(τ : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding Q (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*(η : ℝ)) := by
  refine ⟨binomial_target_arithmetic_work d z τ η hτ hc,?_⟩
  rw [(binomial_target_bit_arithmetic d z τ η).1]
  exact binomial_traced_target_resources d z τ η hτ hc hη S A U hU hs

end QuantumAlgorithmResearch.MultivarNorm
