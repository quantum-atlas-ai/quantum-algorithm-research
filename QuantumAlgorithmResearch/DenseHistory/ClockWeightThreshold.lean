import QuantumAlgorithmResearch.DenseHistory.RoundedPauliClock
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComparisonEncoding
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

/-! Rational clock weights and finite comparison thresholds. The existing physical
comparison program represents a b-bit threshold strictly below 2^b. Clipping its
upper endpoint is explicit and charged, including the weight +1. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped BigOperators

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock

def rationalMidpoint (N : ℕ) (j : Fin N) : ℚ := ((j:ℚ)+1/2)/N
def rationalSymmetricMidpoint (N : ℕ) (j : Fin N) : ℚ := 4*rationalMidpoint N j-2
def rationalPolynomialWeight (N m d : ℕ) (j : Fin N) : ℚ :=
  (∑ r ∈ Finset.range (d+1), ((-1:ℚ)^r/(Nat.factorial (2*r+1):ℚ))*
    rationalSymmetricMidpoint N j^(2*r))^(2*m)
def rationalPrimitiveWeight (N m d : ℕ) (j : Fin N) : ℚ :=
  -(rationalSymmetricMidpoint N j/2)*rationalPolynomialWeight N m d j

def weightThreshold (bits : ℕ) (a : ℚ) : ℕ :=
  min (2^bits-1) ⌊(2:ℚ)^bits*(1+a)/2⌋₊
def thresholdWeight (bits : ℕ) (a : ℚ) : ℚ :=
  2*(weightThreshold bits a:ℚ)/(2:ℚ)^bits-1

theorem weightThreshold_lt (bits : ℕ) (a : ℚ) : weightThreshold bits a < 2^bits := by
  have hp : 0 < 2^bits := by positivity
  exact lt_of_le_of_lt (min_le_left _ _) (by omega)

/-- The mean circuit uses the existing MSB-first representation. -/
def weightThresholdWord (bits : ℕ) (a : ℚ) : Reg bits :=
  (bitVecEquiv bits).symm ⟨weightThreshold bits a,weightThreshold_lt bits a⟩

theorem weightThreshold_spec (bits : ℕ) (a : ℚ) (ha : |a| ≤ 1) :
    let y := (2:ℚ)^bits*(1+a)/2
    (weightThreshold bits a:ℚ) ≤ y ∧ y ≤ (weightThreshold bits a:ℚ)+1 := by
  let y := (2:ℚ)^bits*(1+a)/2
  have ha' := abs_le.mp ha
  have hp : (0:ℚ) < 2^bits := by positivity
  have hn : 1 ≤ (2^bits:ℕ) := Nat.two_pow_pos bits
  have ha0 : 0 ≤ 1+a := by linarith [ha'.1]
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hyM : y ≤ (2:ℚ)^bits := by dsimp [y]; nlinarith
  have hf : (⌊y⌋₊:ℚ) ≤ y := Nat.floor_le hy
  have hf' : y < (⌊y⌋₊:ℚ)+1 := Nat.lt_floor_add_one y
  change (min (2^bits-1) ⌊y⌋₊:ℕ) ≤ y ∧ y ≤ (min (2^bits-1) ⌊y⌋₊:ℕ)+1
  constructor
  · exact (show ((min (2^bits-1) ⌊y⌋₊:ℕ):ℚ) ≤ (⌊y⌋₊:ℚ) by exact_mod_cast min_le_right (2^bits-1) ⌊y⌋₊).trans hf
  · by_cases h : 2^bits-1 ≤ ⌊y⌋₊
    · rw [min_eq_left h, Nat.cast_sub hn, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      linarith
    · rw [min_eq_right (by omega)]
      exact hf'.le

/-- Clipping +1 is necessary for the actual threshold carrier and costs 2/2^bits. -/
theorem thresholdWeight_error (bits : ℕ) (a : ℚ) (ha : |a| ≤ 1) :
    |a-thresholdWeight bits a| ≤ 2/(2:ℚ)^bits := by
  have hs := weightThreshold_spec bits a ha
  dsimp only at hs
  have hp : (0:ℚ) < 2^bits := by positivity
  have hdiff : 0 ≤ (2:ℚ)^bits*(1+a)/2-(weightThreshold bits a:ℚ) := sub_nonneg.mpr hs.1
  have he : a-thresholdWeight bits a =
      2*((2:ℚ)^bits*(1+a)/2-(weightThreshold bits a:ℚ))/(2:ℚ)^bits := by
    unfold thresholdWeight
    field_simp
    ring
  rw [he, abs_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_right _ hp.le
  linarith [hs.2]

theorem thresholdWeight_abs (bits : ℕ) (a : ℚ) : |thresholdWeight bits a| ≤ 1 := by
  have hp : (0:ℚ) < 2^bits := by positivity
  have hlo : (0:ℚ) ≤ weightThreshold bits a := by positivity
  have hhi : (weightThreshold bits a:ℚ) ≤ (2:ℚ)^bits := by
    exact_mod_cast (weightThreshold_lt bits a).le
  have hd : 0 ≤ 2*(weightThreshold bits a:ℚ)/(2:ℚ)^bits := by positivity
  have hu : 2*(weightThreshold bits a:ℚ)/(2:ℚ)^bits ≤ 2 := by
    apply (div_le_iff₀ hp).mpr
    linarith
  exact abs_le.mpr ⟨by dsimp [thresholdWeight]; linarith, by dsimp [thresholdWeight]; linarith⟩

noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
open QuantumAlgorithmResearch.RitzQuantumAccess

theorem rationalSymmetricMidpoint_cast (N : ℕ) (j : Fin N) :
    (rationalSymmetricMidpoint N j:ℝ) = symmetricMidpoint N j := by
  simp only [rationalSymmetricMidpoint,rationalMidpoint,symmetricMidpoint,midpoint,
    Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat]

theorem rationalPolynomialWeight_cast (N m d : ℕ) (j : Fin N) :
    (rationalPolynomialWeight N m d j:ℝ) = polynomialWeight N m d j := by
  simp only [rationalPolynomialWeight,polynomialWeight,Rat.cast_pow,Rat.cast_sum,
    Rat.cast_mul,Rat.cast_div,Rat.cast_neg,Rat.cast_one,Rat.cast_natCast,rationalSymmetricMidpoint_cast]

theorem rationalPrimitiveWeight_cast (N m d : ℕ) (j l : Fin N) :
    (rationalPrimitiveWeight N m d j:ℝ) = primitiveWeight N (polynomialWeight N m d) (j,l) := by
  simp only [rationalPrimitiveWeight,primitiveWeight,Rat.cast_mul,Rat.cast_neg,Rat.cast_div,
    Rat.cast_ofNat,rationalSymmetricMidpoint_cast,rationalPolynomialWeight_cast]

theorem rationalPolynomialWeight_abs (N m d : ℕ) (hN : 0 < N) (hd : Odd d) (j : Fin N) :
    |rationalPolynomialWeight N m d j| ≤ 1 := by
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_abs,Rat.cast_one,rationalPolynomialWeight_cast] using polynomialWeight_abs N m d hN hd j

theorem rationalPrimitiveWeight_abs (N m d : ℕ) (hN : 0 < N) (hd : Odd d) (j : Fin N) :
    |rationalPrimitiveWeight N m d j| ≤ 1 := by
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_abs,Rat.cast_one,rationalPrimitiveWeight_cast N m d j j] using
    primitiveWeight_abs N hN (polynomialWeight N m d) (polynomialWeight_abs N m d hN hd) (j,j)

/-- Actual existing comparison circuit corner, with the upper-endpoint loss exposed.
This theorem alone does not supply the coherent arithmetic producing the threshold. -/
theorem weightThreshold_actual_corner (bits : ℕ) (a : ℚ) :
    let w := weightThresholdWord bits a
    ((q1ComparisonFrame bits)ᴴ * reflectionProgramMatrix (q1ComparisonMeanSteps bits) *
      q1ComparisonFrame bits) w w = (thresholdWeight bits a:ℂ) := by
  rw [q1_comparison_mean_corner]
  simp only [Matrix.diagonal_apply,q1ComparisonValue,weightThresholdWord,
    Equiv.apply_symm_apply,thresholdWeight]
  push_cast
  rfl

end
end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.Clock
