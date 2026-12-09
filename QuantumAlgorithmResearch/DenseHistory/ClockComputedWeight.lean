import QuantumAlgorithmResearch.DenseHistory.ClockThresholdArithmetic
import QuantumAlgorithmResearch.DenseHistory.ClockThresholdClip
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComputedMean
import Mathlib.Data.Rat.Floor
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ReferenceError.MixturePaths
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! The actual arithmetic graph supplies the comparison word from raw clock bits.
The quotient range follows from the clock polynomial; it is not an oracle premise. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped BigOperators

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock

/-- Raw clock words use the LSB convention of the arithmetic graph. -/
def clockLabel (n : ℕ) (x : Reg n) : Fin (2^n) :=
  bitVecEquiv n (fun j => x (Fin.rev j))

theorem clockLabel_val (n : ℕ) (x : Reg n) :
    (clockLabel n x).val = booleanWordLSBValue n x := rfl

def rationalClockWeight (n m d : ℕ) (primitive : Bool) (x : Reg n) : ℚ :=
  if primitive then rationalPrimitiveWeight (2^n) m d (clockLabel n x)
  else rationalPolynomialWeight (2^n) m d (clockLabel n x)

theorem rationalClockWeight_abs (n m d : ℕ) (hd : Odd d) (primitive : Bool) (x : Reg n) :
    |rationalClockWeight n m d primitive x| ≤ 1 := by
  cases primitive
  · exact rationalPolynomialWeight_abs _ _ _ (by positivity) hd _
  · exact rationalPrimitiveWeight_abs _ _ _ (by positivity) hd _

theorem clock_threshold_model_ratio (n m d : ℕ) (primitive : Bool) (x : Reg n) :
    (clockThresholdModelNumerator n (clockIntegerCoefficients (2^n) m d) primitive
      (booleanWordLSBValue n x):ℚ) /
        (clockThresholdModelDenominator n (clockIntegerDenominator (2^n) m d) primitive:ℚ) =
          rationalClockWeight n m d primitive x := by
  have hp := clockIntegerNumerator_ratio (2^n) m d (by positivity) (clockLabel n x)
  have ha := clockMidpointNumerator_cast (2^n) (by positivity) (clockLabel n x)
  simp only [clockLabel_val] at hp ha
  have hE : (clockIntegerDenominator (2^n) m d:ℚ) ≠ 0 := by
    exact_mod_cast (clockIntegerDenominator_pos (2^n) m d (by positivity)).ne'
  have hN : ((2:ℕ)^n:ℚ) ≠ 0 := by positivity
  cases primitive
  · exact hp
  · simp only [clockThresholdModelNumerator,clockThresholdModelDenominator,ite_true,
      Int.cast_mul,Int.cast_neg]
    change (-(clockMidpointNumerator (2^n) (booleanWordLSBValue n x):ℚ)*
        (clockIntegerNumerator (2^n) m d (booleanWordLSBValue n x):ℚ)) /
        ((2^(n+1)*clockIntegerDenominator (2^n) m d:ℕ):ℚ) = _
    rw [show rationalClockWeight n m d true x =
      -(rationalSymmetricMidpoint (2^n) (clockLabel n x)/2)*
        rationalPolynomialWeight (2^n) m d (clockLabel n x) from rfl, ← hp, ← ha]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    change _ = -((clockMidpointNumerator (2^n) (booleanWordLSBValue n x):ℚ)/(2:ℚ)^n/2)*_
    field_simp

private theorem quotient_floor (bits D : ℕ) (hD : 0 < D) (V : ℤ) (a : ℚ)
    (he : (V:ℚ)/(D:ℚ) = a) :
    ((2:ℤ)^bits*((D:ℤ)+V))/(2*(D:ℤ)) = ⌊(2:ℚ)^bits*(1+a)/2⌋ := by
  have hd : (D:ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hf := Rat.floor_intCast_div_natCast ((2:ℤ)^bits*((D:ℤ)+V)) (2*D)
  simp only [Nat.cast_mul,Nat.cast_ofNat] at hf
  rw [← hf]
  congr 1
  rw [← he]
  push_cast
  field_simp

/-- The actual signed quotient is the floor of the desired shifted weight. -/
theorem clock_weight_quotient (n m d bits : ℕ) (primitive : Bool) (x : Reg n) :
    clockThresholdArithmeticValue n (clockIntegerCoefficients (2^n) m d)
      (clockIntegerDenominator (2^n) m d) bits primitive x =
        ⌊(2:ℚ)^bits*(1+rationalClockWeight n m d primitive x)/2⌋ := by
  rw [clock_threshold_arithmetic_value]
  apply quotient_floor
  · have := clockIntegerDenominator_pos (2^n) m d (by positivity)
    cases primitive <;> simp only [clockThresholdModelDenominator,Bool.false_eq_true,ite_false,ite_true]
    · assumption
    · positivity
  · exact clock_threshold_model_ratio n m d primitive x

private theorem signed_magnitude (U : ℕ) (a : Reg (U+1)) :
    (booleanWordSignedValue U (fun j => a j.castSucc) (a (Fin.last U))).natAbs =
      booleanWordLSBValue U (fun j => a j.castSucc) := by
  unfold booleanWordSignedValue
  split <;> simp

/-- The generated quotient is nonnegative, and its magnitude is the natural floor. -/
theorem clock_weight_magnitude (n m d bits : ℕ) (hd : Odd d) (primitive : Bool) (x : Reg n) :
    let U := clockThresholdOutputWidth n bits
      (clockThresholdWidth n (clockIntegerCoefficients (2^n) m d) (clockIntegerDenominator (2^n) m d)) primitive
    let a := clockThresholdArithmeticWord n (clockIntegerCoefficients (2^n) m d)
      (clockIntegerDenominator (2^n) m d) bits primitive x
    booleanWordLSBValue U (fun j => a j.castSucc) =
      ⌊(2:ℚ)^bits*(1+rationalClockWeight n m d primitive x)/2⌋₊ := by
  dsimp only
  rw [← signed_magnitude,show booleanWordSignedValue _ _ _ =
    clockThresholdArithmeticValue n (clockIntegerCoefficients (2^n) m d)
      (clockIntegerDenominator (2^n) m d) bits primitive x from rfl,clock_weight_quotient]
  have ha := (abs_le.mp (rationalClockWeight_abs n m d hd primitive x)).1
  have hy : 0 ≤ (2:ℚ)^bits*(1+rationalClockWeight n m d primitive x)/2 := by
    apply div_nonneg _ (by norm_num)
    exact mul_nonneg (by positivity) (by linarith)
  have hn := congrArg Int.toNat (Int.natAbs_of_nonneg (Int.floor_nonneg.mpr hy))
  simpa only [Int.toNat_natCast,Int.floor_toNat] using hn

/-- No supplied threshold oracle: the word is computed coherently from the raw label. -/
theorem clock_weight_word (n m d bits : ℕ) (hd : Odd d) (primitive : Bool) (x : Reg n) :
    clockWeightWord n m d bits primitive x =
      weightThresholdWord bits (rationalClockWeight n m d primitive x) := by
  let cs := clockIntegerCoefficients (2^n) m d
  let E := clockIntegerDenominator (2^n) m d
  let U := clockThresholdOutputWidth n bits (clockThresholdWidth n cs E) primitive
  let p := clockThresholdArithmetic n cs E bits primitive
  have hm := clock_weight_magnitude n m d bits hd primitive x
  change booleanWordLSBValue U (fun j => booleanDAGValue p.graph x (p.output j.castSucc)) =
    ⌊(2:ℚ)^bits*(1+rationalClockWeight n m d primitive x)/2⌋₊ at hm
  have hbound : ⌊(2:ℚ)^bits*(1+rationalClockWeight n m d primitive x)/2⌋₊ ≤ 2^bits := by
    apply Nat.floor_le_of_le
    have ha := (abs_le.mp (rationalClockWeight_abs n m d hd primitive x)).2
    push_cast
    have hp : (0:ℚ) ≤ 2^bits := by positivity
    nlinarith
  have hr : booleanWordLSBValue U (fun j => booleanDAGValue p.graph x (p.output j.castSucc)) ≤ 2^bits :=
    hm.le.trans hbound
  apply (bitVecEquiv bits).injective
  apply Fin.ext
  change (bitVecEquiv bits (fun j => booleanDAGValue (clockThresholdClip p bits
    (clockThresholdOutputWidth_ge _ _ _ _)).graph x
      ((clockThresholdClip p bits (clockThresholdOutputWidth_ge _ _ _ _)).output j))).val = _
  rw [clock_threshold_clip_value p bits (clockThresholdOutputWidth_ge _ _ _ _) x hr,hm]
  simp only [weightThresholdWord,Equiv.apply_symm_apply,weightThreshold]

open Matrix QuantumAlgorithmResearch.RitzQuantumAccess

/-- The physical frame contains raw clock bits and zero workspace only. Arithmetic,
comparison and the paid arithmetic inverse produce the specified diagonal corner. -/
theorem clock_weight_corner (n m d bits : ℕ) (hd : Odd d) (primitive : Bool) :
    let p := clockWeightProgram n m d bits primitive
    (q1ComputedMeanFrame p)ᴴ * reflectionProgramMatrix (q1ComputedMeanSteps p) * q1ComputedMeanFrame p =
      Matrix.diagonal (fun x : Reg n => (thresholdWeight bits (rationalClockWeight n m d primitive x):ℂ)) := by
  dsimp only
  rw [q1_computed_mean_corner]
  congr 1
  funext x
  change (q1ComparisonValue bits (clockWeightWord n m d bits primitive x):ℂ) = _
  rw [clock_weight_word n m d bits hd primitive x]
  simp only [q1ComparisonValue,weightThresholdWord,Equiv.apply_symm_apply,thresholdWeight]
  push_cast
  rfl

open scoped Matrix.Norms.L2Operator

/-- Uniform error of the actual compressed signal, in operator norm. -/
theorem clock_weight_corner_error (n m d bits : ℕ) (hd : Odd d) (primitive : Bool) :
    let p := clockWeightProgram n m d bits primitive
    ‖Matrix.diagonal (fun x : Reg n => (rationalClockWeight n m d primitive x:ℂ)) -
      (q1ComputedMeanFrame p)ᴴ * reflectionProgramMatrix (q1ComputedMeanSteps p) * q1ComputedMeanFrame p‖ ≤
        2/(2:ℝ)^bits := by
  dsimp only
  rw [clock_weight_corner n m d bits hd primitive,Matrix.diagonal_sub,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro x
  have he := thresholdWeight_error bits (rationalClockWeight n m d primitive x)
    (rationalClockWeight_abs n m d hd primitive x)
  have hr : |(rationalClockWeight n m d primitive x:ℝ)-
      (thresholdWeight bits (rationalClockWeight n m d primitive x):ℝ)| ≤ 2/(2:ℝ)^bits := by
    have hcast : ((|rationalClockWeight n m d primitive x-
        thresholdWeight bits (rationalClockWeight n m d primitive x)|:ℚ):ℝ) ≤
        ((2/(2:ℚ)^bits:ℚ):ℝ) := Rat.cast_le.mpr he
    simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using hcast
  change ‖(rationalClockWeight n m d primitive x:ℂ)-
    (thresholdWeight bits (rationalClockWeight n m d primitive x):ℂ)‖ ≤ _
  rw [← Complex.ofReal_ratCast (rationalClockWeight n m d primitive x),
    ← Complex.ofReal_ratCast (thresholdWeight bits (rationalClockWeight n m d primitive x)),
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact hr

/-- A single explicit node bound covers arithmetic, endpoint clipping and bit reversal. -/
def clockWeightNodeBound (n m d bits : ℕ) (primitive : Bool) : ℕ :=
  let cs := clockIntegerCoefficients (2^n) m d
  let E := clockIntegerDenominator (2^n) m d
  clockHornerNodeBound n cs + booleanSignedExprBudget n (clockIndexExpr n) + 1 +
    booleanSignedExprBudget (clockThresholdWidth n cs E) (clockThresholdExpr n bits primitive) + bits

theorem clock_weight_nodes (n m d bits : ℕ) (primitive : Bool) :
    (clockWeightProgram n m d bits primitive).nodes ≤ clockWeightNodeBound n m d bits primitive := by
  have hh := (clock_horner_resources n (clockIntegerCoefficients (2^n) m d)).1
  have hi := (boolean_signed_expr_resources n (clockIndexExpr n)).1
  have ht := (boolean_signed_expr_resources
    (clockThresholdWidth n (clockIntegerCoefficients (2^n) m d) (clockIntegerDenominator (2^n) m d))
    (clockThresholdExpr n bits primitive)).1
  change (clockHornerProgram n (clockIntegerCoefficients (2^n) m d)).nodes +
    (booleanSignedExprProgram n (clockIndexExpr n)).nodes + 1 +
    (booleanSignedExprProgram
      (clockThresholdWidth n (clockIntegerCoefficients (2^n) m d) (clockIntegerDenominator (2^n) m d))
      (clockThresholdExpr n bits primitive)).nodes + bits ≤ _
  dsimp only [clockWeightNodeBound]
  omega

/-- Charges refer to the very program in `clock_weight_corner`, including both
arithmetic passes and every allocated DAG node. No Hamiltonian oracle is queried here. -/
theorem clock_weight_resources (n m d bits : ℕ) (primitive : Bool) :
    let p := clockWeightProgram n m d bits primitive
    let C := clockWeightNodeBound n m d bits primitive
    let gs := q1ComputedMeanSteps p
    reflectionLegal gs ∧ gs.length ≤ 60*C+16*bits^2+30*bits+1 ∧
      QueryCount (reflectionCompile gs) = 0 ∧ GateCount (reflectionCompile gs) = gs.length ∧
      q1ComputedMeanWires p ≤ n+C+4*bits+1 ∧
      reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1ComputedMeanWires p)) ℂ := by
  have hr := q1_computed_mean_resources n bits (clockWeightProgram n m d bits primitive)
  have hn := clock_weight_nodes n m d bits primitive
  refine ⟨hr.1,?_,hr.2.2.2.1,hr.2.2.2.2.1,?_,hr.2.2.2.2.2⟩
  · have := hr.2.2.1
    dsimp only at *
    omega
  · dsimp only [q1ComputedMeanWires]
    omega

end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock
