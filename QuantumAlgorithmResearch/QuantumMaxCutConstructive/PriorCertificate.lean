import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# A strict cap on one prior scalar certificate family

This is a pure algebraic bound.  The interval for the Gaussian correlation is
an explicit hypothesis, not a theorem about that distribution.  The result caps
the cited scalar lower-bound formula; it is not an upper bound on the energy or
approximation ratio of the prior algorithm itself.

The encoded formulas and version-sensitive provenance are documented in
`R04-prior-certificate-comparison.md`
(2504.15276v1 equations (20)/(24), contrasted with the ESA 2025 version).
Their source verification and the actual Gaussian interval remain separate
obligations; this new conditional cap is not claimed as a theorem of that paper.
-/

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PriorCertificate

noncomputable section

def priorRadius : ℝ := 4193 / 10000

def priorExcess : ℝ := 2579 / 20000

def priorDenominator : ℝ := 22579 / 10000

def correlationLo : ℝ := 7251 / 20000

def correlationHi : ℝ := 36257 / 100000

def priorCap : ℝ := 614299 / 1000000

def proposedRatio : ℝ := 6143 / 10000

def oldPartialNumerator (R u : ℝ) : ℝ :=
  1 + R * (1 - u ^ 2) + priorExcess * u * (1 + (1 + u) * R)

def oldMatchingNumerator : ℝ := 1 + 3 * priorExcess

def squareA : ℝ := correlationLo * (1 - priorExcess)

def squareB : ℝ := priorExcess * (1 + correlationHi)

def squareC : ℝ := 1 + correlationHi

def squareCenter : ℝ := 1391 / 5000

def quadraticMajorant (u : ℝ) : ℝ := squareC + squareB * u - squareA * u ^ 2

theorem prior_parameters :
    priorExcess = (3 * priorRadius - 1) / 2 ∧
      priorDenominator = 1 + 3 * priorRadius := by
  norm_num [priorExcess, priorRadius, priorDenominator]

theorem squareA_pos : 0 < squareA := by
  norm_num [squareA, correlationLo, priorExcess]

theorem square_slope_nonneg : 0 ≤ 2 * squareA * squareCenter - squareB := by
  norm_num [squareA, squareB, squareCenter, correlationLo, correlationHi, priorExcess]

theorem square_constant_lt_cap :
    squareC + squareA * squareCenter ^ 2 < priorCap * priorDenominator := by
  norm_num [squareC, squareA, squareCenter, priorCap, priorDenominator,
    correlationLo, correlationHi, priorExcess]

/-- The complete square identity has only a nonnegative square and a
nonnegative multiple of `u` subtracted from its constant term. -/
theorem complete_square_identity (u : ℝ) :
    quadraticMajorant u =
      squareC + squareA * squareCenter ^ 2 -
        squareA * (u - squareCenter) ^ 2 -
        (2 * squareA * squareCenter - squareB) * u := by
  unfold quadraticMajorant
  ring

theorem quadraticMajorant_lt_cap (u : ℝ) (hu : 0 ≤ u) :
    quadraticMajorant u < priorCap * priorDenominator := by
  have hs : 0 ≤ squareA * (u - squareCenter) ^ 2 :=
    mul_nonneg (le_of_lt squareA_pos) (sq_nonneg (u - squareCenter))
  have hl : 0 ≤ (2 * squareA * squareCenter - squareB) * u :=
    mul_nonneg square_slope_nonneg hu
  rw [complete_square_identity]
  linarith [square_constant_lt_cap]

/-- All uses of the correlation interval are coefficientwise.  No Gaussian
fact is inferred from these hypotheses. -/
theorem oldPartialNumerator_le_majorant (R u : ℝ)
    (hlo : correlationLo ≤ R) (hhi : R ≤ correlationHi) (hu : 0 ≤ u) :
    oldPartialNumerator R u ≤ quadraticMajorant u := by
  have hq : 0 ≤ priorExcess := by norm_num [priorExcess]
  have hqc : 0 ≤ 1 - priorExcess := by norm_num [priorExcess]
  have hconst : 0 ≤ correlationHi - R := sub_nonneg.mpr hhi
  have hlinear : 0 ≤ priorExcess * (correlationHi - R) * u :=
    mul_nonneg (mul_nonneg hq hconst) hu
  have hquadratic : 0 ≤ (R - correlationLo) * (1 - priorExcess) * u ^ 2 :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hlo) hqc) (sq_nonneg u)
  norm_num [oldPartialNumerator, quadraticMajorant, squareA, squareB, squareC,
    correlationLo, correlationHi, priorExcess] at *
  nlinarith

theorem oldPartialNumerator_le_cap (R u : ℝ)
    (hlo : correlationLo ≤ R) (hhi : R ≤ correlationHi) (hu : 0 ≤ u) :
    oldPartialNumerator R u ≤ priorCap * priorDenominator :=
  le_trans (oldPartialNumerator_le_majorant R u hlo hhi hu)
    (le_of_lt (quadraticMajorant_lt_cap u hu))

theorem oldMatchingNumerator_le_cap :
    oldMatchingNumerator ≤ priorCap * priorDenominator := by
  norm_num [oldMatchingNumerator, priorExcess, priorCap, priorDenominator]

/-- A cap for every angle and mixture in the prior scalar analysis, conditional
only on the displayed correlation interval.  The algebra in fact works for all
`u ≥ 0`; the upper bound records the intended sine-parameter domain. -/
theorem old_scalar_family_le_cap (R u μ : ℝ)
    (hlo : correlationLo ≤ R) (hhi : R ≤ correlationHi)
    (hu0 : 0 ≤ u) (_hu1 : u ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    μ * oldPartialNumerator R u + (1 - μ) * oldMatchingNumerator ≤
      priorCap * priorDenominator := by
  have hp := mul_le_mul_of_nonneg_left
    (oldPartialNumerator_le_cap R u hlo hhi hu0) hμ0
  have hm := mul_le_mul_of_nonneg_left oldMatchingNumerator_le_cap
    (sub_nonneg.mpr hμ1)
  calc
    μ * oldPartialNumerator R u + (1 - μ) * oldMatchingNumerator ≤
        μ * (priorCap * priorDenominator) + (1 - μ) * (priorCap * priorDenominator) :=
      add_le_add hp hm
    _ = priorCap * priorDenominator := by ring

theorem old_scalar_family_lt_proposed (R u μ : ℝ)
    (hlo : correlationLo ≤ R) (hhi : R ≤ correlationHi)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    μ * oldPartialNumerator R u + (1 - μ) * oldMatchingNumerator <
      proposedRatio * priorDenominator := by
  have hcap := old_scalar_family_le_cap R u μ hlo hhi hu0 hu1 hμ0 hμ1
  have hstrict : priorCap * priorDenominator < proposedRatio * priorDenominator := by
    norm_num [priorCap, proposedRatio, priorDenominator]
  exact lt_of_le_of_lt hcap hstrict

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PriorCertificate
