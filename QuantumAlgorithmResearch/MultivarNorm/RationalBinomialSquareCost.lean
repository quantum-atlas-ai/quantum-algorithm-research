module

public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Arithmetic
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialProgramTrace
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPacketData
public import Qatlib.Concepts.BlockEncoding.Basic

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding

/-! # Boolean multiplication supplies every root trial in the shared target producer

The charged work is scheduled XOR/AND/OR gates in trial multiplication only.
Other integer arithmetic, conversion, allocation and control costs are not included.
-/
namespace QuantumAlgorithmResearch.MultivarNorm

private theorem run_square_spec (n k a p : ℕ) :
    (binomialSqrtRunBitSquares n k a p).1 = binomialSqrtRun n k a p ∧
    (binomialSqrtRunBitSquares n k a p).2 =
      ((binomialSqrtRun n k a p).2.map (fun t => 11*t.candidate.size^2)).sum := by
  induction k generalizing a p with
  | zero => simp [binomialSqrtRunBitSquares,binomialSqrtRun]
  | succ k ih =>
    have hm := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_square (a+p/2)
    have hr := ih (if (a+p/2)*(a+p/2) ≤ n then a+p/2 else a) (p/2)
    simp only [binomialSqrtRunBitSquares,binomialSqrtRun,hm.1,hm.2,
      hr.1,hr.2,List.map_cons,List.sum_cons]
    trivial

/-- The new multiplication determines the same accepted root and every actual trial. -/
theorem binomial_binary_sqrt_bit_squares (n : ℕ) :
    binomialBinarySqrtBitSquares n =
      (binomialBinarySqrt n,binomialSquareWork [(binomialBinarySqrt n).2]) := by
  apply Prod.ext
  · exact (run_square_spec n n.size 0 (1 <<< n.size)).1
  · simpa only [binomialBinarySqrtBitSquares,binomialBinarySqrt,
      binomialSquareWork,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero] using (run_square_spec n n.size 0 (1 <<< n.size)).2

private theorem sqrt_down_spec (q : ℚ) (N : ℕ) :
    binomialSqrtDownBitSquares q N =
      (binomialSqrtDownTraced q N,binomialSquareWork [(binomialSqrtDownTraced q N).2]) := by
  simp only [binomialSqrtDownBitSquares,binomialSqrtDownTraced,binomial_binary_sqrt_bit_squares]

private theorem upper_spec (c : ℚ × ℚ) (ε : ℚ) :
    binomialComplexUpperBitSquares c ε =
      (binomialComplexUpperTraced c ε,binomialSquareWork [(binomialComplexUpperTraced c ε).2]) := by
  simp only [binomialComplexUpperBitSquares,binomialComplexUpperTraced,sqrt_down_spec]

private theorem integer_spec (A B : ℤ) (D N : ℕ) :
    binomialIntegerPacketBitSquares A B D N =
      (binomialIntegerPacketBinary A B D N,
        binomialSquareWork [(binomialIntegerPacketBinary A B D N).2]) := by
  simp only [binomialIntegerPacketBitSquares,binomialIntegerPacketBinary,binomial_binary_sqrt_bit_squares]

private theorem rational_spec (c : ℚ × ℚ) (N : ℕ) :
    binomialRationalPacketBitSquares c N =
      (binomialRationalPacketTraced c N,binomialSquareWork [(binomialRationalPacketTraced c N).2]) := by
  exact integer_spec _ _ _ _

private theorem program_spec (t : ℚ) (d u : ℚ × ℚ) (η : ℚ) :
    binomialProgramPacketBitSquares t d u η =
      (binomialProgramPacketTraced t d u η,binomialSquareWork (binomialProgramPacketTraced t d u η).2) := by
  simp only [binomialProgramPacketBitSquares,binomialProgramPacketTraced,rational_spec]
  simp [binomialSquareWork,Nat.add_assoc]

/-- The costed producer computes the complete target and trace, not a disconnected replay. -/
theorem binomial_target_bit_squares (d z : ℚ × ℚ) (τ η : ℚ) :
    (binomialTargetPacketBitSquares d z τ η).1 = binomialTargetPacketTraced d z τ η ∧
    (binomialTargetPacketBitSquares d z τ η).2 =
      binomialSquareWork (binomialTargetPacketTraced d z τ η).2 := by
  have he : binomialTargetPacketBitSquares d z τ η =
      (binomialTargetPacketTraced d z τ η,binomialSquareWork (binomialTargetPacketTraced d z τ η).2) := by
    simp only [binomialTargetPacketBitSquares,binomialTargetPacketTraced,upper_spec,
      sqrt_down_spec,program_spec]
    simp [binomialSquareWork,Nat.add_assoc]
  exact ⟨congrArg (fun r => r.1) he,congrArg (fun r => r.2) he⟩

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

private theorem list_work_le (xs : List BinomialSqrtTrial) (C : ℕ)
    (h : ∀ t ∈ xs, t.candidate.size ≤ C) :
    (xs.map (fun t => 11*t.candidate.size^2)).sum ≤ xs.length*(11*C^2) := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    have ht := Nat.mul_le_mul_left 11 (Nat.pow_le_pow_left (h t (by simp)) 2)
    have hx := ih (fun u hu => h u (by simp [hu]))
    simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm] using
      Nat.add_le_add ht hx

private theorem square_work_le (traces : List (List BinomialSqrtTrial)) (C : ℕ)
    (h : ∀ xs ∈ traces, ∀ t ∈ xs, t.candidate.size ≤ C) :
    binomialSquareWork traces ≤ binomialTraceSteps traces*(11*C^2) := by
  induction traces with
  | nil => simp [binomialSquareWork,binomialTraceSteps]
  | cons xs traces ih =>
    have hx := list_work_le xs C (h xs (by simp))
    have ht := ih (fun ys hy => h ys (by simp [hy]))
    simpa only [binomialSquareWork,binomialTraceSteps,List.map_cons,List.sum_cons,Nat.add_mul] using
      Nat.add_le_add hx ht

/-- Cubic Boolean multiplication work for all actual root trials, not total generator time. -/
theorem binomial_target_square_work (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) :
    let L := binomialTargetInputBits d z τ η
    (binomialTargetPacketBitSquares d z τ η).2 ≤ 11*(126+36*L)*(33+8*L)^2 := by
  let L := binomialTargetInputBits d z τ η
  obtain ⟨_,hs,hw,_⟩ := binomial_target_trace_bounds d z τ η hτ hc
  rw [(binomial_target_bit_squares d z τ η).2]
  calc
    binomialSquareWork (binomialTargetPacketTraced d z τ η).2 ≤
        binomialTraceSteps (binomialTargetPacketTraced d z τ η).2*(11*(33+8*L)^2) :=
      square_work_le _ _ (fun xs hx t ht => (hw xs hx t ht).2.2.1)
    _ ≤ (126+36*L)*(11*(33+8*L)^2) := Nat.mul_le_mul_right _ hs
    _ = 11*(126+36*L)*(33+8*L)^2 := by ring

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- The same Boolean-square run supplies the original oracle consumer and its separate work ledger. -/
theorem binomial_bit_square_target_resources (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) (hη : 0 < η)
    (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ)
    (hs : (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
      Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A) :
    let r := binomialTargetPacketBitSquares d z τ η
    let L := binomialTargetInputBits d z τ η
    let p := r.1.1
    let cs := binomialPacketWord (S := S) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex d) (rationalBinomialComplex z)
    let Q := (p.beta : ℂ)⁻¹ •
      reenteredQuadraticTarget (rationalBinomialComplex d) (rationalBinomialComplex z) A
    r.2 ≤ 11*(126+36*L)*(33+8*L)^2 ∧
    p.bits ≤ 20000+7200*L ∧ r.1.2.length = 6 ∧ binomialTraceSteps r.1.2 ≤ 126+36*L ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+(τ : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding Q (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*(η : ℝ)) := by
  refine ⟨binomial_target_square_work d z τ η hτ hc,?_⟩
  rw [(binomial_target_bit_squares d z τ η).1]
  exact binomial_traced_target_resources d z τ η hτ hc hη S A U hU hs

end QuantumAlgorithmResearch.MultivarNorm
