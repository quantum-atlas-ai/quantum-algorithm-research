import Mathlib.Data.Real.Basic
/-!
# Actual OAA Amplification Word, Fixed-Quadrature Simulation, Pauli Commutator Profile, and Moment Barrier Model

This module defines the quantitative models for:
1. Raw 4th-order MPF non-contraction (`eq:noncontract`, Section 1 of `mpf-route.tex`),
2. Actual oblivious amplitude amplification word (`lem:actual`, `eq:six`, `eq:poly`, Section 2),
3. Fixed-quadrature simulation after actual amplification (`thm:quad`, `eq:raw`, `eq:outer`,
   `eq:schedule`, Section 3),
4. Heterogeneous schedule optimization (`prop:minimax`, `eq:serial`, Section 4),
5. Exact Pauli commutators and finite rational MPF profile (`prop:profile`, `thm:finite`,
   `eq:even`, `eq:odd`, `eq:rho`, `eq:finite`, Section 5),
6. Exact scalar normalization moment barrier (`prop:momentbarrier`, Section 6)
from `mpf-route.tex` (lines 65–570).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

/-! ## Section 1: Raw Fourth-Order MPF Non-Contraction (`mpf-route.tex`, Section 1) -/

/-- Scalar model `(4 v_2 - v_1) / 3` of the fourth-order combination `C = (4 V_2 - V_1) / 3`
(`mpf-route.tex`, Proposition 1, line 88). -/
def rawFourthOrderMPF (v1 v2 : ℝ) : ℝ :=
  (4 * v2 - v1) / 3

/-- Eigenvalue/inner-product Gram model `(16 + 1 - 8 cos φ) / 9` for `C† C`
(`mpf-route.tex`, Eq. `eq:noncontract`, line 90). -/
def rawFourthOrderGramCos (cos_phi : ℝ) : ℝ :=
  (16 + 1 - 8 * cos_phi) / 9

/-- Strang witness `i Z` coefficient difference `sin h - cos h sin h` between `e^(i h) V_1` and
`e^(i h) V_2` for `H = 2 X`, `L = I - Z` (`mpf-route.tex`, lines 105–107). -/
def strangPauliZCoeffDiff (sin_h cos_h : ℝ) : ℝ :=
  sin_h - cos_h * sin_h

/-! ## Section 2: Actual Amplification Word (`mpf-route.tex`, Section 2, Lemma `lem:actual`) -/

/-- Odd polynomial degree `d = 2 q + 1` of the OAA singular-value transformation `Q^q W`
(`mpf-route.tex`, line 128). -/
def oaaWordDegree (q : ℕ) : ℝ :=
  2 * (q : ℝ) + 1

/-- Cancelling identity LCU padding half-weight `(s - A) / 2` (`mpf-route.tex`, line 133). -/
def oaaPaddingHalfWeight (s A : ℝ) : ℝ :=
  (s - A) / 2

/-- Combined polar-factor and Lipschitz singular-value error `4 η + 2 η` (`mpf-route.tex`,
lines 161–170). -/
def oaaPolarPlusLipschitzError (η : ℝ) : ℝ :=
  4 * η + 2 * η

/-! ## Section 3: Fixed-Quadrature Simulation After Actual Amplification (`mpf-route.tex`, Section 3) -/

/-- Raw one-step MPF error bound `C_m Δ^(p + 1) Φ_i + R_m(δ)` (`mpf-route.tex`, Eq. `eq:raw`). -/
def rawMPFStepBound (C_m Δ Φ_i R_m_delta : ℝ) (p : ℕ) : ℝ :=
  C_m * Δ ^ (p + 1) * Φ_i + R_m_delta

/-- Unnormalized outer LCU error bound `6 C_m T^(p + 1) Λ / r^p + 6 r α_Q R_m(δ)` after actual
stepwise amplification (`mpf-route.tex`, Theorem `thm:quad`, Eq. `eq:outer`). -/
def amplifiedOuterErrorBound (C_m T Λ r α_Q R_m_delta : ℝ) (p : ℕ) : ℝ :=
  6 * C_m * T ^ (p + 1) * Λ / r ^ p + 6 * r * α_Q * R_m_delta

/-- Normalized pure-state output error upper bound `2 e / τ` when `e = ‖Ŵ_Q - K‖ ≤ τ / 2`
(`mpf-route.tex`, line 269). -/
def pureStateNormalizedErrorBound (e τ : ℝ) : ℝ :=
  2 * e / τ

/-! ## Section 4: Heterogeneous Schedule Optimization (`mpf-route.tex`, Section 4) -/

/-- Minimizing coherent minimax node schedule `r_j = D_* / d_j`
(`mpf-route.tex`, Proposition `prop:minimax`, line 299). -/
def minimaxNodeSchedule (D_star d_j : ℝ) : ℝ :=
  D_star / d_j

/-- Fixed-precision remainder trade-off objective `g(r) = b / r^p + h r`
(`mpf-route.tex`, line 337). -/
def remainderTradeoff (b r h : ℝ) (p : ℕ) : ℝ :=
  b / r ^ p + h * r

/-! ## Section 5: Exact Pauli Commutators & Finite MPF Profile (`mpf-route.tex`, Section 5) -/

/-- Quadratic Pauli commutator multiplier `B(z) = 4 (ω² + a² z²)`
(`mpf-route.tex`, Proposition `prop:profile`, line 368). -/
def pauliProfileB (ω a z : ℝ) : ℝ :=
  4 * (ω ^ 2 + a ^ 2 * z ^ 2)

/-- Odd Pauli commutator ratio `D(z) = 2 a ω z (ω + a z) / (ω² + a² z²)`
(`mpf-route.tex`, Proposition `prop:profile`, line 369). -/
def pauliProfileD (ω a z : ℝ) : ℝ :=
  2 * a * ω * z * (ω + a * z) / (ω ^ 2 + a ^ 2 * z ^ 2)

/-- Even right-nested Pauli commutator norm sum `S_{2r}(z) = 4 a ω z B(z)^(r - 1)`
(`mpf-route.tex`, Eq. `eq:even`, line 372). -/
def pauliEvenCommutatorSum (r : ℕ) (ω a z : ℝ) : ℝ :=
  4 * a * ω * z * (pauliProfileB ω a z) ^ (r - 1)

/-- Odd right-nested Pauli commutator norm sum `S_{2r + 1}(z) = 8 a ω z (ω + a z) B(z)^(r - 1)`
(`mpf-route.tex`, Eq. `eq:odd`, line 373). -/
def pauliOddCommutatorSum (r : ℕ) (ω a z : ℝ) : ℝ :=
  8 * a * ω * z * (ω + a * z) * (pauliProfileB ω a z) ^ (r - 1)

/-- Rational step certificate `ρ_rat = θ / (2 (ω + a R_Q))` (`mpf-route.tex`, line 490). -/
def pauliRationalStepRadius (θ ω a R_Q : ℝ) : ℝ :=
  θ / (2 * (ω + a * R_Q))

/-- First-order (`m = 1`) polynomial moment combination `8 a ω (ω M_1 + a M_2)`
(`mpf-route.tex`, line 481). -/
def pauliFirstOrderMomentProfile (a ω M_1 M_2 : ℝ) : ℝ :=
  8 * a * ω * (ω * M_1 + a * M_2)

/-! ## Section 6: Exact Scalar Normalization Moment Barrier (`mpf-route.tex`, Section 6) -/

/-- Quadratic upper bound `(1 / 2) k² x²` for `1 - cos(k x)` (`mpf-route.tex`, line 551). -/
def quadratureCosineQuadraticBound (k x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * k ^ 2 * x ^ 2

/-- Second-moment lower bound `α / (8 E)` in Proposition `prop:momentbarrier`
(`mpf-route.tex`, lines 529–553). -/
def secondMomentBarrierLowerBound (α E : ℝ) : ℝ :=
  α / (8 * E)

/-- Squared support-radius lower bound `1 / (8 E)` in Proposition `prop:momentbarrier`
(`mpf-route.tex`, lines 534 and 558). -/
def radiusSqBarrierLowerBound (E : ℝ) : ℝ :=
  1 / (8 * E)

end QuantumAlgorithmResearch.LCHSCommutatorScaling
