import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
/-!
# Global Positive Certificate Volume Barrier and Kernel-Invariance Model

This module defines the finite positive-weight quadrature moments, two-point scalar
transfer contracts, multiproduct branch schedules, the global positive certificate
functional (Eq. `eq:local-weighted-depth` of `sections/locality_profile.tex` and
`sections/joint_certificate_barrier.tex`), and strip-exponential kernel moment upper-bound
contracts used in `GlobalCertificateBarrier.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open scoped BigOperators

/-- Total `L¹` weight mass `S = ∑ i, w i` of a finite quadrature rule. -/
def quadratureMass {K : ℕ} (w : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, w i

/-- Absolute frequency moment `μ_q = ∑ i, w i * |k i| ^ q` of order `q`. -/
def quadratureMoment {K : ℕ} (w k : Fin K → ℝ) (q : ℕ) : ℝ :=
  ∑ i : Fin K, w i * |k i| ^ q

/-- Real Laplace scalar transfer value `F(x) = ∑ i, w i * exp (-x * |k i|)` at attenuation `x`. -/
def scalarTransferLaplace {K : ℕ} (w k : Fin K → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin K, w i * Real.exp (-x * |k i|)

/-- Two-point real scalar transfer increment `F(0) - F(1) = ∑ i, w i * (1 - exp (-|k i|))`. -/
def scalarTransferIncrement {K : ℕ} (w k : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, w i * (1 - Real.exp (-|k i|))

/-- Two-point scalar transfer contract (`thm:global-certificate-barrier`,
`cor:optimal-kernel-barrier-invariance`):
captures any finite positive-weight quadrature rule whose transfer values `F0 = F(0)` and
`F1 = F(1)` approximate `1` and `e⁻¹` within `1/16`, with `|F0| ≤ S` and
`|F1 - F0| ≤ μ_1 = ∑ i, w i * |k i|`. -/
structure TwoPointScalarTransferContract {K : ℕ} (w k : Fin K → ℝ)
    (F0 F1 : ℝ) : Prop where
  nonneg_weights : ∀ i : Fin K, 0 ≤ w i
  zero_transfer_le_mass : |F0| ≤ quadratureMass w
  zero_target_error : |F0 - 1| ≤ 1 / 16
  unit_target_error : |F1 - Real.exp (-1)| ≤ 1 / 16
  increment_le_first_moment : |F1 - F0| ≤ quadratureMoment w k 1

/-- Weighted inverse branch-power sum `β_{2ℓ} = ∑ j, |a j| / (b j)^{2ℓ}` of an MPF schedule. -/
def mpfBeta {M : ℕ} (a : Fin M → ℝ) (b : Fin M → ℕ) (ℓ : ℕ) : ℝ :=
  ∑ j : Fin M, |a j| / ((b j : ℝ) ^ (2 * ℓ))

/-- Total `L¹` branch coefficient mass `A_m = ∑ j, |a j|` of an MPF schedule. -/
def mpfCoefficientMass {M : ℕ} (a : Fin M → ℝ) : ℝ :=
  ∑ j : Fin M, |a j|

/-- A multi-product schedule of `m` branches with integer time depth `r ≥ 1`,
branch coefficients `a` summing to `1`, strictly increasing positive integer branch
dilations `b`, maximum branch length `bMax`, and paid outer normalizer `C`. -/
structure MultiProductSchedule (m : ℕ) where
  r : ℕ
  a : Fin m → ℝ
  b : Fin m → ℕ
  bMax : ℕ
  C : ℝ
  hr : 1 ≤ r
  hm : 1 ≤ m
  ha_sum : ∑ j : Fin m, a j = 1
  hb_pos : ∀ j : Fin m, 1 ≤ b j
  hb_mono : StrictMono b
  hb_max : ∀ j : Fin m, b j ≤ bMax

/-- The step-dilation budget `Q = r * b_*` of a multi-product schedule. -/
def MultiProductSchedule.stepBudget {m : ℕ} (sched : MultiProductSchedule m) : ℕ :=
  sched.r * sched.bMax

/-- The order-`ℓ` summand of the global positive certificate (Eq. `eq:local-weighted-depth`). -/
def globalCertificateTerm {K M : ℕ} (w : Fin K → ℝ) (a : Fin M → ℝ) (b : Fin M → ℕ)
    (dBar G : Fin K → ℝ) (T : ℝ) (r m ℓ : ℕ) : ℝ :=
  (6 * mpfBeta a b ℓ * T ^ (2 * m + ℓ)) /
    ((3 : ℝ) ^ ℓ * (Nat.factorial ℓ : ℝ) * (r : ℝ) ^ (2 * m + ℓ - 1)) *
    ∑ i : Fin K, w i * (2 * dBar i) ^ ℓ * (G i) ^ (2 * m - 2 * ℓ)

/-- The top-order (`ℓ = m`) Dyson-product term of the global positive certificate. -/
def globalCertificateTopTerm {K M : ℕ} (w : Fin K → ℝ) (a : Fin M → ℝ) (b : Fin M → ℕ)
    (dBar : Fin K → ℝ) (T : ℝ) (r m : ℕ) : ℝ :=
  (6 * mpfBeta a b m * T ^ (3 * m)) /
    ((3 : ℝ) ^ m * (Nat.factorial m : ℝ) * (r : ℝ) ^ (3 * m - 1)) *
    ∑ i : Fin K, w i * (2 * dBar i) ^ m

/-- The full global positive certificate functional (Eq. `eq:local-weighted-depth`),
summing `globalCertificateTerm` over `ℓ ∈ [1, m]`. -/
def globalCertificateFunctional {K M : ℕ} (w : Fin K → ℝ) (a : Fin M → ℝ) (b : Fin M → ℕ)
    (dBar G : Fin K → ℝ) (T : ℝ) (r m : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc 1 m, globalCertificateTerm w a b dBar G T r m ℓ

/-- Strip-exponential kernel moment upper-bound contract (`prop:strip-exponential-kernel-moments`):
`μ_q ≤ (C_alpha * q)^q` for all `q ≥ 1`. -/
def StripExponentialMomentBound {K : ℕ} (w k : Fin K → ℝ) (C_alpha : ℝ) : Prop :=
  0 < C_alpha ∧ ∀ q : ℕ, 1 ≤ q → quadratureMoment w k q ≤ (C_alpha * (q : ℝ)) ^ q

/-- Linear commutator defect growth contract `dBar i ≥ c * N * |k i|`. -/
def LinearCommutatorGrowth {K : ℕ} (k dBar : Fin K → ℝ) (c N : ℝ) : Prop :=
  ∀ i : Fin K, c * N * |k i| ≤ dBar i

/-- Weak-coupling quadratic commutator defect growth contract `dBar i ≥ d2 * N * ω * (k i)^2`. -/
def QuadraticCommutatorGrowth {K : ℕ} (k dBar : Fin K → ℝ) (d2 N ω : ℝ) : Prop :=
  ∀ i : Fin K, d2 * N * ω * (k i) ^ 2 ≤ dBar i

/-- Linearly bounded commutator defect growth contract `0 ≤ dBar i ≤ cPlus * N * (1 + |k i|)`. -/
def BoundedLinearCommutatorGrowth {K : ℕ} (k dBar : Fin K → ℝ) (cPlus N : ℝ) : Prop :=
  ∀ i : Fin K, 0 ≤ dBar i ∧ dBar i ≤ cPlus * N * (1 + |k i|)

end QuantumAlgorithmResearch.LCHSCommutatorScaling
