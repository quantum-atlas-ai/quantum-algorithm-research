import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic
/-!
# Strip-Exponential Kernel Moments, Moment-Adaptive Schedule, and Bounded Pauli Direct Model

This module defines the strip-exponential kernel profile and envelope models, discrete
quadrature moment majorization contracts, moment-adaptive MPF step-depth thresholds and
error proxies, non-adaptive truncation cutoff ratios, and bounded single-qubit Pauli
direct comparator quantities from Proposition `prop:strip-exponential-kernel-moments`,
Proposition `prop:moment-adaptive-schedule`, and Proposition `prop:bounded-pauli-direct`
of `moment_comparison.tex`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open scoped BigOperators

/-! ## 1. Strip-Exponential Kernel Profile and Moment Models (`prop:strip-exponential-kernel-moments`) -/

/-- Unweighted strip-exponential envelope `x ^ q * exp(-α x)` (`moment_comparison.tex`, lines 119–127). -/
def stripExponentialEnvelope (α x : ℝ) (q : ℕ) : ℝ :=
  x ^ q * Real.exp (-α * x)

/-- Cauchy-weighted strip-exponential profile `f_{strip, α}(x) = x ^ q * exp(-α x) / (1 + x²)`
(`moment_comparison.tex`, Eq. in proof of Proposition `prop:strip-exponential-kernel-moments`). -/
def stripExponentialProfile (α x : ℝ) (q : ℕ) : ℝ :=
  x ^ q * Real.exp (-α * x) / (1 + x ^ 2)

/-- Peak bound `((q / (α e)) ^ q)` for `stripExponentialEnvelope α x q` on `[0, ∞)`. -/
def stripExponentialPeakBound (α : ℝ) (q : ℕ) : ℝ :=
  ((q : ℝ) / (α * Real.exp 1)) ^ q

/-- Discrete `q`-th absolute frequency moment `μ_q = ∑ i, w i * |k i| ^ q` of a finite
quadrature rule `(w, k)` (`moment_comparison.tex`, line 96). -/
def discreteQuadratureMoment {K : ℕ} (w k : Fin K → ℝ) (q : ℕ) : ℝ :=
  ∑ i : Fin K, w i * |k i| ^ q

/-- Contract for a finite quadrature rule `(w, k)` whose `q`-th absolute moment is
majorized by a strip-exponential grid bound `C_grid * (q / α) ^ q` uniformly in the
truncation bit-budget `b` and logarithmic taper parameter `s`. -/
def StripExponentialGridMajorization {K : ℕ} (w k : Fin K → ℝ)
    (α C_grid : ℝ) (q : ℕ) : Prop :=
  0 < α ∧ 0 ≤ C_grid ∧ (∀ i : Fin K, 0 ≤ w i) ∧
    discreteQuadratureMoment w k q ≤ C_grid * ((q : ℝ) / α) ^ q

/-- Local Pauli frequency node envelope `M(k) = ω + 2 a |k|` (`moment_comparison.tex`, line 145). -/
def pauliNodeEnvelope (ω a k : ℝ) : ℝ :=
  ω + 2 * a * |k|

/-- Local Pauli commutator defect `d(k) = 4 ω a |k|` (`moment_comparison.tex`, Eq. `eq:pauli-moment-profile`). -/
def pauliNodeDefect (ω a k : ℝ) : ℝ :=
  4 * ω * (a * |k|)

/-! ## 2. Moment-Adaptive Schedule Models (`prop:moment-adaptive-schedule`) -/

/-- Single-node moment-adaptive PF error proxy `((C_moment * q * T) / (q * r)) ^ q`
at step depth `r` and order `q = 2 m`. -/
def momentAdaptiveErrorTerm (C_moment T : ℝ) (r q : ℕ) : ℝ :=
  ((C_moment * (q : ℝ) * T) / ((q : ℝ) * (r : ℝ))) ^ q

/-- Reduced moment-adaptive PF error proxy `(C_moment * T / r) ^ q` after canceling `q > 0`. -/
def momentAdaptiveReducedErrorTerm (C_moment T : ℝ) (r q : ℕ) : ℝ :=
  (C_moment * T / (r : ℝ)) ^ q

/-- Constant moment-adaptive step-depth threshold `2 * C₀ * T` for a strip-exponential
kernel, independent of both order `q = 2 m` and bit-precision `b`. -/
def stripExponentialDepthThreshold (C₀ T : ℝ) : ℝ :=
  2 * C₀ * T

/-- Logarithmic-taper moment-adaptive step-depth threshold `2 * C₀ * s * T`, scaling
linearly with the taper order `s = ⌈log₂ b⌉`. -/
def taperedDepthThreshold (C₀ T : ℝ) (s : ℕ) : ℝ :=
  2 * C₀ * (s : ℝ) * T

/-- Strip-exponential moment majorant proxy `Ȳ_α = 4 + 2 C_α p`
(`moment_comparison.tex`, line 196). -/
def stripExponentialMomentProxy (C_α : ℝ) (p : ℕ) : ℝ :=
  4 + 2 * C_α * (p : ℝ)

/-- Tapered moment majorant proxy `Ȳ_β = 4 + 2 C_* p s` (`moment_comparison.tex`, line 195). -/
def taperedMomentProxy (C_star : ℝ) (p s : ℕ) : ℝ :=
  4 + 2 * C_star * (p : ℝ) * (s : ℝ)

/-- Strip-exponential truncation radius `R_α = c₀ b / α` (`moment_comparison.tex`, line 93). -/
def stripTruncationRadius (c₀ α : ℝ) (b : ℕ) : ℝ :=
  c₀ * (b : ℝ) / α

/-- Non-adaptive worst-node cutoff ratio `(R_α / q) ^ q` before accounting for `exp(-α x)`. -/
def nonAdaptiveCutoffRatio (R_α : ℝ) (q : ℕ) : ℝ :=
  (R_α / (q : ℝ)) ^ q

/-! ## 3. Bounded Single-Qubit Pauli Direct Comparator Models (`prop:bounded-pauli-direct`) -/

/-- `q`-fold nested commutator norm upper bound `(2 B) ^ q` for a bounded generator `‖A(s)‖ ≤ B`. -/
def boundedPauliNestedCommutatorBound (B : ℝ) (q : ℕ) : ℝ :=
  (2 * B) ^ q

/-- Direct product-formula step-error proxy `((2 B T) / (q r)) ^ q` at step depth `r`
and order `q` for a bounded generator `‖A(s)‖ ≤ B`. -/
def boundedPauliDirectStepError (B T : ℝ) (r q : ℕ) : ℝ :=
  ((2 * B * T) / ((q : ℝ) * (r : ℝ))) ^ q

/-- Direct Pauli two-qubit block-encoding error `e = 2 δ + S ε / 2¹⁶`
(`moment_comparison.tex`, line 296). -/
def directPauliBlockError (δ S ε : ℝ) : ℝ :=
  2 * δ + S * ε / (2 : ℝ) ^ (16 : ℕ)

/-- Direct Pauli normalized output trace-norm error bound `4 e / (1 / 8) = 32 e`
(`moment_comparison.tex`, line 299). -/
def directPauliTraceErrorBound (e : ℝ) : ℝ :=
  4 * e / (1 / 8)

/-- Direct Pauli successful postselection amplitude lower bound `(1 / 8 - e) / S`
(`moment_comparison.tex`, line 300). -/
def directPauliAmplitudeLowerBound (e S : ℝ) : ℝ :=
  (1 / 8 - e) / S

end QuantumAlgorithmResearch.LCHSCommutatorScaling
