import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Sqrt
/-!
# Dynamical Conditioning, Preparation-Query Characterization, and Positive-Scale LCU Comparison Model

This module defines the quantitative models for:
1. Known unitary SVD dilation, dyadic window query upper bounds, and two-sided preparation-query
   characterization (`sections/dynamical_conditioning.tex` and `sections/query_lower_bound.tex`),
2. Spectral and Jordan block polynomial/exponential dynamical conditioning
   (`sections/dynamical_conditioning.tex`, Subsection 1.3),
3. Positive common-scale LCU invariance and single-copy optimal worst-case success probability
   (`sections/comparison.tex`)
from the research draft of the source repository.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

/-! ## Section 1: Known Unitary Dilation & Preparation-Query Characterization -/

/-- Complementary SVD diagonal entry `t = √(1 - s²)` in Lemma `dyn:known-dilation`
(`dynamical_conditioning.tex`, line 48). -/
def svdDilationComplement (s : ℝ) : ℝ :=
  Real.sqrt (1 - s ^ 2)

/-- Expected preparation-query count `((M_win + 1) / 2) E[T]` in Theorem `dyn:general-query-upper`
(`dynamical_conditioning.tex`, Eq. `dyn:query-upper-count`, line 166). -/
def expectedPreparationQueries (M_win E_T : ℝ) : ℝ :=
  (M_win + 1) / 2 * E_T

/-- Worst-case per-attempt preparation-query cap `2 M_win - 1`
(`dynamical_conditioning.tex`, line 169). -/
def perAttemptQueryCap (M_win : ℝ) : ℝ :=
  2 * M_win - 1

/-- Lower bound `((1 - ζ)² (1 - ε)² / 12) χ` on expected preparation queries in
Corollary `dyn:query-characterization` and Theorem `query:condition-lower`
(`dynamical_conditioning.tex`, line 188; `query_lower_bound.tex`, line 36). -/
def queryCharacterizationLowerBound (ζ ε χ : ℝ) : ℝ :=
  (1 - ζ) ^ 2 * (1 - ε) ^ 2 / 12 * χ

/-- Bounded-execution preparation-query lower bound `(p_0 (1 - ε) / 2) χ` in
Theorem `query:condition-lower` (`query_lower_bound.tex`, Eq. `query:bounded-bound`, line 41). -/
def queryBoundedLowerBound (p_0 ε χ : ℝ) : ℝ :=
  p_0 * (1 - ε) / 2 * χ

/-! ## Section 2: Spectral & Jordan Block Dynamical Conditioning (`dynamical_conditioning.tex`) -/

/-- Lower comparison constant `a_s = 1 / (2^(s - 1) (s - 1)!)` for a Jordan block of size `s`
(`dynamical_conditioning.tex`, line 276). -/
def jordanBlockLowerConst (s : ℕ) : ℝ :=
  1 / ((2 : ℝ) ^ (s - 1) * (Nat.factorial (s - 1) : ℝ))

/-- Polynomial lower envelope `a_s (1 + t)^(s - 1)` for a Jordan block of size `s`
(`dynamical_conditioning.tex`, line 275). -/
def jordanBlockPolyLower (s : ℕ) (t : ℝ) : ℝ :=
  jordanBlockLowerConst s * (1 + t) ^ (s - 1)

/-- Diagonal-and-corner entry modulus envelope `max(1, t^(s - 1) / (s - 1)!)` of `e^(t N_s)`
(`dynamical_conditioning.tex`, line 274). -/
def jordanBlockEntryEnvelope (s : ℕ) (t : ℝ) : ℝ :=
  max 1 (t ^ (s - 1) / (Nat.factorial (s - 1) : ℝ))

/-- Lower bound `K_S⁻² a_{m_+} a_{m_-} e^((α_+ - α_-) t) (1 + t)^(m_+ + m_- - 2)` on `cond_2(e^(t A))`
(`dynamical_conditioning.tex`, Theorem `dyn:jordan-growth`, lines 244–246 and 301–313). -/
def dynamicalConditionLower
    (K_S a_plus a_minus exp_spread t : ℝ) (m_plus m_minus : ℕ) : ℝ :=
  K_S⁻¹ ^ 2 * a_plus * a_minus * exp_spread * (1 + t) ^ (m_plus + m_minus - 2)

/-- Upper bound `K_S² b_{m_+} b_{m_-} e^((α_+ - α_-) t) (1 + t)^(m_+ + m_- - 2)` on `cond_2(e^(t A))`
(`dynamical_conditioning.tex`, Theorem `dyn:jordan-growth`, lines 244–246 and 301–313). -/
def dynamicalConditionUpper
    (K_S b_plus b_minus exp_spread t : ℝ) (m_plus m_minus : ℕ) : ℝ :=
  K_S ^ 2 * b_plus * b_minus * exp_spread * (1 + t) ^ (m_plus + m_minus - 2)

/-! ## Section 3: Positive Common-Scale LCU Invariance & Single-Copy Optimum (`comparison.tex`) -/

/-- Normalized LCU preparation weight `|c_j| / β(c)` (`comparison.tex`, line 28). -/
def normalizedLCUWeight (c_abs β : ℝ) : ℝ :=
  c_abs / β

/-- One-shot LCU success probability `‖A(c) ψ‖² / β(c)²` (`comparison.tex`, Eq. `comparison:lcu-probability`). -/
def lcuSuccessProbability (norm_A_psi β : ℝ) : ℝ :=
  norm_A_psi ^ 2 / β ^ 2

/-- Pointwise singular-value radius `R_t = √(1 + x²) + |x|` (`comparison.tex`, Eq. `cp:radius`). -/
def singleCopyRadius (x : ℝ) : ℝ :=
  Real.sqrt (1 + x ^ 2) + |x|

/-- Conjugate singular-value factor `R_t⁻¹ = √(1 + x²) - |x|` (`comparison.tex`, line 222). -/
def singleCopyRadiusConj (x : ℝ) : ℝ :=
  Real.sqrt (1 + x ^ 2) - |x|

/-- Optimal universal single-copy success probability `p*(t) = R_t⁻⁴`
(`comparison.tex`, Eq. `cp:family-optimum`). -/
def singleCopyOptimalProb (x : ℝ) : ℝ :=
  1 / (singleCopyRadius x) ^ 4

end QuantumAlgorithmResearch.LCHSCommutatorScaling
