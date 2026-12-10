module

public import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutritScalarModel
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
noncomputable section

namespace QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutrit

private theorem parameter_power_bounds (n : ℕ) :
    |algebraicParameter^n-(13142798879565/10^13 : ℝ)^n| ≤
      (1/10^13 : ℝ)*n*(3/2 : ℝ)^(n-1) := by
  have hmem := algebraicParameter_mem
  have hv : |algebraicParameter| ≤ (3/2 : ℝ) := by
    rw [abs_le]
    constructor <;> norm_num [rootLowerBound, rootUpperBound] at hmem ⊢ <;> linarith [hmem.1, hmem.2]
  have hc : |(13142798879565/10^13 : ℝ)| ≤ (3/2 : ℝ) := by norm_num
  have hdiff : |algebraicParameter-(13142798879565/10^13 : ℝ)| ≤ (1/10^13 : ℝ) := by
    rw [abs_le]
    constructor <;> norm_num [rootLowerBound, rootUpperBound] at hmem ⊢ <;> linarith [hmem.1, hmem.2]
  apply (abs_pow_sub_pow_le algebraicParameter (13142798879565/10^13 : ℝ) n).trans
  gcongr
  exact max_le hv hc

private theorem source_polynomial_bounds :
    (-916729454/10^8 : ℝ) < sourceNumerator algebraicParameter ∧
    sourceNumerator algebraicParameter < (-916729453/10^8 : ℝ) ∧
    (-1226394755/10^8 : ℝ) < sourceDenominator algebraicParameter ∧
    sourceDenominator algebraicParameter < (-1226394754/10^8 : ℝ) := by
  have h1 := abs_le.mp (parameter_power_bounds 1)
  have h2 := abs_le.mp (parameter_power_bounds 2)
  have h3 := abs_le.mp (parameter_power_bounds 3)
  have h4 := abs_le.mp (parameter_power_bounds 4)
  have h5 := abs_le.mp (parameter_power_bounds 5)
  have h6 := abs_le.mp (parameter_power_bounds 6)
  have h7 := abs_le.mp (parameter_power_bounds 7)
  norm_num at h1 h2 h3 h4 h5 h6 h7
  unfold sourceNumerator sourceDenominator
  constructor
  · nlinarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2]
  constructor
  · nlinarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2]
  constructor <;>
    nlinarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,h7.1,h7.2]

theorem sourceDenominator_neg : sourceDenominator algebraicParameter < 0 := by
  have h := source_polynomial_bounds.2.2.2
  linarith

theorem sourceMass_bounds :
    (747499488/10^9 : ℝ) < sourceMass ∧ sourceMass < (747499492/10^9 : ℝ) := by
  have h := source_polynomial_bounds
  unfold sourceMass
  constructor
  · apply (lt_div_iff_of_neg sourceDenominator_neg).mpr
    nlinarith [h.1,h.2.1,h.2.2.1,h.2.2.2]
  · apply (div_lt_iff_of_neg sourceDenominator_neg).mpr
    nlinarith [h.1,h.2.1,h.2.2.1,h.2.2.2]


-- Exact quotient identities generated from the frozen integer polynomial.
private def clearedF (v x : ℝ) : ℝ :=
  -9*v^6*x^4 + 36*v^6*x^3 - 36*v^6*x^2 + 20*v^4*x^4 - 160*v^4*x^3 + 304*v^4*x^2 - 128*v^4*x + 56*v^3*x^3 - 168*v^3*x^2 + 112*v^3*x - 12*v^2*x^4 + 152*v^2*x^3 - 544*v^2*x^2 + 496*v^2*x - 128*v^2 - 80*v*x^3 + 560*v*x^2 - 736*v*x + 256*v - 128*x^2 + 256*x - 128

private def numeratorF (v : ℝ) : ℝ :=
  (-128*v^2 + 256*v - 128) * sourceNumerator v^0 * sourceDenominator v^4 +
    (-128*v^4 + 112*v^3 + 496*v^2 - 736*v + 256) * sourceNumerator v^1 * sourceDenominator v^3 +
    (-36*v^6 + 304*v^4 - 168*v^3 - 544*v^2 + 560*v - 128) * sourceNumerator v^2 * sourceDenominator v^2 +
    (36*v^6 - 160*v^4 + 56*v^3 + 152*v^2 - 80*v) * sourceNumerator v^3 * sourceDenominator v^1 +
    (-9*v^6 + 20*v^4 - 12*v^2) * sourceNumerator v^4 * sourceDenominator v^0

private theorem numeratorF_factor (v : ℝ) :
    numeratorF v = rootPolynomial v * (-104976*v^17 + 711504*v^16 + 3888*v^15 - 12279600*v^14 + 35998992*v^13 + 3886416*v^12 - 222897504*v^11 + 510530144*v^10 - 458491264*v^9 - 75613312*v^8 + 573574912*v^7 - 523831040*v^6 + 132348928*v^5 + 106578944*v^4 - 96145408*v^3 + 27693056*v^2 - 1523712*v - 442368) := by
  unfold numeratorF sourceNumerator sourceDenominator rootPolynomial
  ring

private theorem clearedF_zero : clearedF algebraicParameter sourceMass = 0 := by
  have hD : sourceDenominator algebraicParameter ≠ 0 := ne_of_lt sourceDenominator_neg
  have hclear : sourceDenominator algebraicParameter^4 *
      clearedF algebraicParameter sourceMass = numeratorF algebraicParameter := by
    unfold sourceMass clearedF numeratorF
    field_simp [hD]
    ring
  rw [numeratorF_factor, algebraicParameter_zero, zero_mul] at hclear
  exact (mul_eq_zero.mp hclear).resolve_left (pow_ne_zero 4 hD)
private def clearedFx (v x : ℝ) : ℝ :=
  -9*v^6*x^4 + 36*v^6*x^3 - 36*v^6*x^2 + 22*v^4*x^4 - 172*v^4*x^3 + 316*v^4*x^2 - 120*v^4*x + 48*v^3*x^3 - 112*v^3*x^2 + 16*v^3*x + 32*v^3 - 16*v^2*x^4 + 200*v^2*x^3 - 712*v^2*x^2 + 720*v^2*x - 224*v^2 - 96*v*x^3 + 640*v*x^2 - 864*v*x + 320*v - 128*x^2 + 256*x - 128

private def numeratorFx (v : ℝ) : ℝ :=
  (32*v^3 - 224*v^2 + 320*v - 128) * sourceNumerator v^0 * sourceDenominator v^4 +
    (-120*v^4 + 16*v^3 + 720*v^2 - 864*v + 256) * sourceNumerator v^1 * sourceDenominator v^3 +
    (-36*v^6 + 316*v^4 - 112*v^3 - 712*v^2 + 640*v - 128) * sourceNumerator v^2 * sourceDenominator v^2 +
    (36*v^6 - 172*v^4 + 48*v^3 + 200*v^2 - 96*v) * sourceNumerator v^3 * sourceDenominator v^1 +
    (-9*v^6 + 22*v^4 - 16*v^2) * sourceNumerator v^4 * sourceDenominator v^0

private theorem numeratorFx_factor (v : ℝ) :
    numeratorFx v = rootPolynomial v * (-104976*v^17 + 723168*v^16 + 171072*v^15 - 13151808*v^14 + 35498736*v^13 + 12319632*v^12 - 235625856*v^11 + 503019136*v^10 - 422313600*v^9 - 103475264*v^8 + 564671360*v^7 - 504328704*v^6 + 135091712*v^5 + 87973888*v^4 - 82163712*v^3 + 23044096*v^2 - 909312*v - 442368) := by
  unfold numeratorFx sourceNumerator sourceDenominator rootPolynomial
  ring

private theorem clearedFx_zero : clearedFx algebraicParameter sourceMass = 0 := by
  have hD : sourceDenominator algebraicParameter ≠ 0 := ne_of_lt sourceDenominator_neg
  have hclear : sourceDenominator algebraicParameter^4 *
      clearedFx algebraicParameter sourceMass = numeratorFx algebraicParameter := by
    unfold sourceMass clearedFx numeratorFx
    field_simp [hD]
    ring
  rw [numeratorFx_factor, algebraicParameter_zero, zero_mul] at hclear
  exact (mul_eq_zero.mp hclear).resolve_left (pow_ne_zero 4 hD)

private theorem parameter_pos : 0 < algebraicParameter :=
  lt_of_lt_of_le (by norm_num [rootLowerBound]) algebraicParameter_mem.1

theorem sharpError_bounds : (1397/10000 : ℝ) < sharpError ∧ sharpError < (699/5000 : ℝ) := by
  have hx := sourceMass_bounds
  have hv := algebraicParameter_mem
  have hx0 : 0 ≤ sourceMass := by linarith [hx.1]
  have hv0 : 0 ≤ algebraicParameter := parameter_pos.le
  have hxl0 : (0 : ℝ) ≤ 747499488/10^9 := by norm_num
  have hvl0 : 0 ≤ rootLowerBound := by norm_num [rootLowerBound]
  have hmon (i j : ℕ) :
      (747499488/10^9 : ℝ)^i*rootLowerBound^j ≤ sourceMass^i*algebraicParameter^j ∧
      sourceMass^i*algebraicParameter^j ≤ (747499492/10^9 : ℝ)^i*rootUpperBound^j := by
    constructor
    · exact mul_le_mul (pow_le_pow_left₀ hxl0 hx.1.le i)
        (pow_le_pow_left₀ hvl0 hv.1 j) (pow_nonneg hvl0 j) (pow_nonneg hx0 i)
    · exact mul_le_mul (pow_le_pow_left₀ hx0 hx.2.le i)
        (pow_le_pow_left₀ hv0 hv.2 j) (pow_nonneg hv0 j)
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 747499492/10^9) i)
  have h23 := hmon 2 3
  have h21 := hmon 2 1
  have h13 := hmon 1 3
  have h11 := hmon 1 1
  norm_num [rootLowerBound, rootUpperBound] at h23 h21 h13 h11 hv
  have hden : algebraicParameter*(sourceMass-2) < 0 :=
    mul_neg_of_pos_of_neg parameter_pos (by linarith [hx.2])
  unfold sharpError
  constructor
  · apply (lt_div_iff_of_neg hden).mpr
    nlinarith [h23.1,h23.2,h21.1,h21.2,h13.1,h13.2,h11.1,h11.2,hx.1,hx.2,hv.1,hv.2]
  · apply (div_lt_iff_of_neg hden).mpr
    nlinarith [h23.1,h23.2,h21.1,h21.2,h13.1,h13.2,h11.1,h11.2,hx.1,hx.2,hv.1,hv.2]

private theorem amplitude_jump_bounds :
    (8636/10000 : ℝ) < algebraicParameter^2/2 ∧ algebraicParameter^2/2 < (8637/10000 : ℝ) ∧
    (1363/10000 : ℝ) < jumpProbability ∧ jumpProbability < (1364/10000 : ℝ) := by
  have h := abs_le.mp (parameter_power_bounds 2)
  norm_num at h
  rw [jumpProbability, keepAmplitude_sq]
  constructor
  · nlinarith [h.1,h.2]
  constructor
  · nlinarith [h.1,h.2]
  constructor <;> nlinarith [h.1,h.2]

private theorem source_basic : 0 < sourceMass ∧ sourceMass < 1 := by
  have h := sourceMass_bounds
  constructor <;> linarith [h.1,h.2]

theorem witnessDiagonal_bounds : (1/25 : ℝ) < witnessDiagonal ∧ witnessDiagonal < (3/50 : ℝ) := by
  have hx := sourceMass_bounds
  have ha := amplitude_jump_bounds
  have hd : 0 < 2-sourceMass := by linarith [hx.2]
  have hf : (79/100 : ℝ) < 1/(2-sourceMass) ∧ 1/(2-sourceMass) < (4/5 : ℝ) := by
    constructor
    · apply (lt_div_iff₀ hd).mpr
      linarith [hx.1,hx.2]
    · apply (div_lt_iff₀ hd).mpr
      linarith [hx.1,hx.2]
  have hdiff : (3/50 : ℝ) < algebraicParameter^2/2-1/(2-sourceMass) ∧
      algebraicParameter^2/2-1/(2-sourceMass) < (2/25 : ℝ) := by
    constructor <;> linarith [ha.1,ha.2.1,hf.1,hf.2]
  have hL : witnessDiagonal = sourceMass*(algebraicParameter^2/2-1/(2-sourceMass)) := by
    unfold witnessDiagonal
    ring
  rw [hL]
  simp only [one_div]
  constructor
  · have hm := mul_lt_mul (by linarith [hx.1] : (74/100 : ℝ) < sourceMass)
      hdiff.1.le (by norm_num : (0 : ℝ) < 3/50) source_basic.1.le
    norm_num at hm
    linarith
  · have hm := mul_lt_mul (by linarith [hx.2] : sourceMass < (3/4 : ℝ))
      hdiff.2.le (by linarith [hdiff.1] : 0 < algebraicParameter^2/2-1/(2-sourceMass))
      (by norm_num : (0 : ℝ) ≤ 3/4)
    norm_num at hm
    exact hm

theorem witness_sum_pos : 0 < sharpError+witnessDiagonal := by
  have he := sharpError_bounds.1
  have hL := witnessDiagonal_bounds.1
  linarith

theorem same_phase_pos : 0 < 2-algebraicParameter*(2-sourceMass) := by
  have hv := algebraicParameter_mem.2
  norm_num [rootUpperBound] at hv
  have hx := sourceMass_bounds
  have hm := mul_le_mul (by linarith : algebraicParameter ≤ (3/2 : ℝ))
    (by linarith [hx.1] : 2-sourceMass ≤ (63/50 : ℝ))
    (by linarith [hx.2] : 0 ≤ 2-sourceMass) (by norm_num : (0 : ℝ) ≤ 3/2)
  norm_num at hm
  linarith

theorem testRatioSquared_bounds : 0 < testRatioSquared ∧ testRatioSquared < (1/2 : ℝ) := by
  have he := sharpError_bounds
  have hL := witnessDiagonal_bounds
  have ht := amplitude_jump_bounds
  have hx := sourceMass_bounds
  have htx : (9/100 : ℝ) < jumpProbability*sourceMass ∧
      jumpProbability*sourceMass < (11/100 : ℝ) := by
    constructor
    · have hm := mul_lt_mul ht.2.2.1 hx.1.le
        (by norm_num : (0 : ℝ) < 747499488/10^9) jumpProbability_nonneg
      norm_num at hm
      linarith
    · have hm := mul_lt_mul ht.2.2.2 hx.2.le source_basic.1
        (by norm_num : (0 : ℝ) ≤ 1364/10000)
      norm_num at hm
      linarith
  have hj : 1-algebraicParameter^2/2 = jumpProbability := by
    rw [jumpProbability, keepAmplitude_sq]
  unfold testRatioSquared
  rw [hj]
  constructor
  · exact div_pos (by linarith [he.1,hL.2,htx.2]) witness_sum_pos
  · apply (div_lt_iff₀ witness_sum_pos).mpr
    linarith [he.2,hL.1,htx.1]

private def cubicGeneric (v e a : ℝ) : ℝ :=
  (2-a)*e^2-(2-a)*e*(1-v^2/2)*a/2+
    (v^2/2)*(1-v^2/2)*a^2*(2-a)/2-a*(1-a)*(v-1)^2-(1-v^2/2)*a^2/2

private def cubicDerivative8 (v e x : ℝ) : ℝ :=
  -8*e^2-4*e*x*v^2+8*e*x+4*e*v^2-8*e+
    3*x^2*v^4-6*x^2*v^2-4*x*v^4+28*x*v^2-32*x*v+8*x-8*v^2+16*v-8

private theorem cubic_clear (v x : ℝ) (hv : v ≠ 0) (hx : x-2 ≠ 0) :
    v^2*(x-2)*(8*cubicGeneric v
      ((x^2*v^3-x^2*v-2*x*v^3+7*x*v-4*x-4*v+4)/(v*(x-2))) x) =
      clearedF v x := by
  unfold cubicGeneric clearedF
  field_simp [hv,hx]
  ring

private theorem derivative_clear (v x : ℝ) (hv : v ≠ 0) (hx : x-2 ≠ 0) :
    v^2*(x-2)^2*cubicDerivative8 v
      ((x^2*v^3-x^2*v-2*x*v^3+7*x*v-4*x-4*v+4)/(v*(x-2))) x =
      clearedFx v x := by
  unfold cubicDerivative8 clearedFx
  field_simp [hv,hx]
  ring

private theorem cubic_stationary :
    cubicGeneric algebraicParameter sharpError sourceMass = 0 ∧
      cubicDerivative8 algebraicParameter sharpError sourceMass = 0 := by
  have hv : algebraicParameter ≠ 0 := ne_of_gt parameter_pos
  have hx : sourceMass-2 ≠ 0 := by linarith [source_basic.2]
  have hF := cubic_clear algebraicParameter sourceMass hv hx
  have hFx := derivative_clear algebraicParameter sourceMass hv hx
  change algebraicParameter^2*(sourceMass-2)*(8*cubicGeneric algebraicParameter sharpError sourceMass) =
    clearedF algebraicParameter sourceMass at hF
  change algebraicParameter^2*(sourceMass-2)^2*cubicDerivative8 algebraicParameter sharpError sourceMass =
    clearedFx algebraicParameter sourceMass at hFx
  rw [clearedF_zero] at hF
  rw [clearedFx_zero] at hFx
  constructor
  · have hc := (mul_eq_zero.mp hF).resolve_left (mul_ne_zero (pow_ne_zero 2 hv) hx)
    linarith
  · exact (mul_eq_zero.mp hFx).resolve_left (mul_ne_zero (pow_ne_zero 2 hv) (pow_ne_zero 2 hx))

private theorem div_mul_square_cancel (a b : ℝ) (hb : b ≠ 0) : a/b*b^2 = a*b := by
  field_simp [hb]

private theorem generic_eigen_relation (v x e : ℝ) (hx : 2-x ≠ 0)
    (hs : e+(v^2/2*x-x/(2-x)) ≠ 0) :
    2*(2-x)^2*((e-(v^2/2*x-x/(2-x))-(1-v^2/2)*x/2)/(e+(v^2/2*x-x/(2-x))))*
        ((v^2/2*x-x/(2-x))+e)^2-
      (2-v*(2-x))^2*x*(1-x) = 2*(2-x)*cubicGeneric v e x := by
  have hc : ((e-(v^2/2*x-x/(2-x))-(1-v^2/2)*x/2)/(e+(v^2/2*x-x/(2-x))))*
      ((v^2/2*x-x/(2-x))+e)^2 =
        (e-(v^2/2*x-x/(2-x))-(1-v^2/2)*x/2)*(e+(v^2/2*x-x/(2-x))) := by
    rw [add_comm (v^2/2*x-x/(2-x)) e]
    exact div_mul_square_cancel _ _ hs
  rw [mul_assoc (2*(2-x)^2),hc]
  unfold cubicGeneric
  field_simp [hx]
  ring

theorem eigen_square :
    2*(2-sourceMass)^2*testRatioSquared*(witnessDiagonal+sharpError)^2 =
      (2-algebraicParameter*(2-sourceMass))^2*sourceMass*(1-sourceMass) := by
  have hd : 2-sourceMass ≠ 0 := by linarith [source_basic.2]
  have hs : sharpError+witnessDiagonal ≠ 0 := ne_of_gt witness_sum_pos
  have h := generic_eigen_relation algebraicParameter sourceMass sharpError hd hs
  change 2*(2-sourceMass)^2*testRatioSquared*(witnessDiagonal+sharpError)^2-
    (2-algebraicParameter*(2-sourceMass))^2*sourceMass*(1-sourceMass) =
      2*(2-sourceMass)*cubicGeneric algebraicParameter sharpError sourceMass at h
  rw [cubic_stationary.1, mul_zero] at h
  exact sub_eq_zero.mp h

private theorem generic_center_linear (v x : ℝ) (hv : v ≠ 0) (hx : x-2 ≠ 0) :
    v*(2-x)*(3*(v^2/2*x-x/(2-x))+(1-v^2/2)*x-
      (x^2*v^3-x^2*v-2*x*v^3+7*x*v-4*x-4*v+4)/(v*(x-2))) =
      2*(2-v*(2-x))*(1-x) := by
  have hx' : 2-x ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hx))
  field_simp [hv,hx,hx']
  ring

theorem center_square :
    (algebraicParameter^2/2)*((1/2 : ℝ)-testRatioSquared)^2*sourceMass =
      testRatioSquared*(1-sourceMass) := by
  have hs : sharpError+witnessDiagonal ≠ 0 := ne_of_gt witness_sum_pos
  have hratio : (1-2*testRatioSquared)*(sharpError+witnessDiagonal) =
      3*witnessDiagonal+(1-algebraicParameter^2/2)*sourceMass-sharpError := by
    unfold testRatioSquared
    field_simp [hs]
    ring
  have hlin := generic_center_linear algebraicParameter sourceMass (ne_of_gt parameter_pos)
    (by linarith [source_basic.2] : sourceMass-2 ≠ 0)
  change algebraicParameter*(2-sourceMass)*
    (3*witnessDiagonal+(1-algebraicParameter^2/2)*sourceMass-sharpError) =
      2*(2-algebraicParameter*(2-sourceMass))*(1-sourceMass) at hlin
  rw [← hratio] at hlin
  have hsq := congrArg (fun z : ℝ => z^2) hlin
  have hscaled : (8*(2-sourceMass)^2*(sharpError+witnessDiagonal)^2)*
      ((algebraicParameter^2/2)*((1/2 : ℝ)-testRatioSquared)^2*sourceMass-
        testRatioSquared*(1-sourceMass)) = 0 := by
    linear_combination sourceMass*hsq-4*(1-sourceMass)*eigen_square
  have hfac : 8*(2-sourceMass)^2*(sharpError+witnessDiagonal)^2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (by linarith [source_basic.2])))
      (pow_ne_zero 2 hs)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hscaled).resolve_left hfac)

private theorem generic_factor (v x e : ℝ) (hx : x ≠ 0) (he : e ≠ 0)
    (hF : cubicGeneric v e x = 0) (hFx : cubicDerivative8 v e x = 0) (a : ℝ) :
    cubicGeneric v e a = 2*e^2*(1-a/x)^2*
      (1-((v^2/2)*(1-v^2/2)*x^2/(4*e^2))*a) := by
  have hscaled : x^2*cubicGeneric v e a =
      (x-a)^2*(2*e^2-(v^2/2)*(1-v^2/2)*x^2*a/2) := by
    unfold cubicGeneric cubicDerivative8 at *
    linear_combination a*(2*x-a)*hF+(a*x*(a-x)/8)*hFx
  calc
    cubicGeneric v e a =
        ((x-a)^2*(2*e^2-(v^2/2)*(1-v^2/2)*x^2*a/2))/x^2 := by
      apply (eq_div_iff (pow_ne_zero 2 hx)).mpr
      simpa only [mul_comm] using hscaled
    _ = _ := by
      field_simp [hx,he]
      ring

theorem cubic_factor (a : ℝ) : cubicPolynomial a =
    2*sharpError^2*(1-a/sourceMass)^2*(1-factorSlope*a) := by
  have he : sharpError ≠ 0 := ne_of_gt (by linarith [sharpError_bounds.1])
  have h := generic_factor algebraicParameter sourceMass sharpError (ne_of_gt source_basic.1)
    he cubic_stationary.1 cubic_stationary.2 a
  simpa only [cubicPolynomial, cubicGeneric, factorSlope, jumpProbability, keepAmplitude_sq] using h

theorem factorSlope_nonneg : 0 ≤ factorSlope := by
  unfold factorSlope
  exact div_nonneg
    (mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) jumpProbability_nonneg)
      (sq_nonneg _))
    (mul_nonneg (by norm_num) (sq_nonneg _))

theorem factorSlope_le_one : factorSlope ≤ 1 := by
  have he : 0 < sharpError := by linarith [sharpError_bounds.1]
  have hj : jumpProbability < sharpError := by
    linarith [amplitude_jump_bounds.2.2.2,sharpError_bounds.1]
  have hend : cubicPolynomial 1 =
      (sharpError-jumpProbability)*(sharpError+jumpProbability/2) := by
    unfold cubicPolynomial
    rw [jumpProbability, keepAmplitude_sq]
    ring
  have hp : 0 < cubicPolynomial 1 := by
    rw [hend]
    exact mul_pos (sub_pos.mpr hj) (by linarith [jumpProbability_nonneg])
  rw [cubic_factor] at hp
  have hcoef : 0 ≤ 2*sharpError^2*(1-1/sourceMass)^2 := by positivity
  by_contra hn
  have hlast : 1-factorSlope*1 ≤ 0 := by linarith
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hcoef hlast)) hp

/-- The internal algebraic certificate follows from the frozen polynomial root,
its isolating interval, and exact polynomial identities checked by the kernel. -/
theorem algebraic_certificate : AlgebraicCertificate where
  source_pos := source_basic.1
  source_lt_one := source_basic.2
  error_lower := sharpError_bounds.1
  error_upper := sharpError_bounds.2
  jump_lt_error := by linarith [amplitude_jump_bounds.2.2.2,sharpError_bounds.1]
  ratio_pos := testRatioSquared_bounds.1
  ratio_lt_half := testRatioSquared_bounds.2
  witness_sum_pos := witness_sum_pos
  same_phase_pos := same_phase_pos
  center_square := center_square
  eigen_square := eigen_square
  factor := cubic_factor
  slope_nonneg := factorSlope_nonneg
  slope_le_one := factorSlope_le_one


end QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutrit
