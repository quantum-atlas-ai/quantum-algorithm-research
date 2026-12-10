import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
/-!
# Independent-Copy Tensor Volume Profile and Real-Axis Factorial/Commutator Schedules Model

This module defines the independent-copy tensor volume profile terms, critical-path scaling
expressions, factorized local amplification schedule bound, real-axis factorial MPF remainder and
weighted simulation bounds, and global double-commutator MPF certificate and adaptive order
schedule bounds from
`tensor_volume.tex`,
`real_axis_schedule.tex`,
and
`real_axis_commutator.tex`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.TensorRealAxisSchedule

/-! ## Section 1: Independent-Copy Tensor Volume Profile & Factorized Amplification (`tensor_volume.tex`) -/

/-- Level-`l` product-defect term in the independent-copy tensor volume profile
`(N.choose l) * (β_{2l} (d_0 / 24)^l (2 l M_0)^(2 m - 2 l) / (2 m - 2 l)!) * |h|^(2 m + l)`
(`tensor_volume.tex`, Theorem `thm:tensor-volume-profile`, Eq. `eq:tensor-volume-profile`,
lines 31–36). -/
def tensorVolumeProfileTerm (N m l : ℕ) (β_2l d0 M0 h : ℝ) : ℝ :=
  (Nat.choose N l : ℝ) *
    (β_2l * (d0 / 24) ^ l * (2 * (l : ℝ) * M0) ^ (2 * m - 2 * l) /
      (Nat.factorial (2 * m - 2 * l) : ℝ)) *
    |h| ^ (2 * m + l)

/-- Critical-path product scale `N^m h^(3 m)` evaluated along `N = n^3` and `h = c / n`
(`tensor_volume.tex`, Proposition `prop:tensor-volume-obstruction`, lines 155–170). -/
def criticalPathProductScale (n m : ℕ) (c : ℝ) : ℝ :=
  ((n : ℝ) ^ 3) ^ m * (c / (n : ℝ)) ^ (3 * m)

/-- False linear-volume scale `N h^(2 m + 1)` evaluated along `N = n^3` and `h = c / n`
(`tensor_volume.tex`, Proposition `prop:tensor-volume-obstruction`, lines 155–158). -/
def criticalPathLinearVolumeScale (n m : ℕ) (c : ℝ) : ℝ :=
  ((n : ℝ) ^ 3) * (c / (n : ℝ)) ^ (2 * m + 1)

/-- Factorized single-copy amplified simulation error bound
`N β_2 T^(2 m + 1) weightedProfileSum / (4 (2 m - 2)! r^(2 m))`
(`tensor_volume.tex`, Proposition `prop:factorized-copy-amplification`,
Eq. `eq:factorized-copy-schedule`, lines 246–248). -/
def factorizedCopySimBound (N r m : ℕ) (β2 T weightedProfileSum : ℝ) : ℝ :=
  (N : ℝ) * β2 * T ^ (2 * m + 1) * weightedProfileSum /
    (4 * (Nat.factorial (2 * m - 2) : ℝ) * (r : ℝ) ^ (2 * m))

/-! ## Section 2: Real-Axis Factorial MPF Remainder & Schedule (`real_axis_schedule.tex`) -/

/-- Real-axis factorial one-step MPF error bound `(A_m + 1) (|h| M(k))^(p + 1) / (p + 1)!`
(`real_axis_schedule.tex`, Lemma `lem:real-axis-mpf`, line 19). -/
def realAxisMPFBound (A_m h M_k : ℝ) (p : ℕ) : ℝ :=
  (A_m + 1) * (|h| * M_k) ^ (p + 1) / (Nat.factorial (p + 1) : ℝ)

/-- Real-axis weighted simulation error bound
`6 (A_m + 1) T^(p + 1) weightSum X^(p + 1) / ((p + 1)! r^p)`
(`real_axis_schedule.tex`, Eq. `eq:real-axis-weighted` and Proposition `prop:factorial-schedule`,
lines 54–70). -/
def realAxisWeightedSimBound (A_m T weightSum X : ℝ) (p r : ℕ) : ℝ :=
  6 * (A_m + 1) * T ^ (p + 1) * weightSum * X ^ (p + 1) /
    ((Nat.factorial (p + 1) : ℝ) * (r : ℝ) ^ p)

/-! ## Section 3: Global Double-Commutator MPF Certificate & Adaptive Order (`real_axis_commutator.tex`) -/

/-- Global double-commutator one-step MPF error bound
`β_2 d |t|^(p + 1) M^(p - 2) / (24 (p - 2)!)`
(`real_axis_commutator.tex`, Theorem `thm:global-commutator-mpf`, Eq. `eq:global-commutator-mpf`,
line 26). -/
def globalCommutatorMPFBound (β2 d t M : ℝ) (p : ℕ) : ℝ :=
  β2 * d * |t| ^ (p + 1) * M ^ (p - 2) / (24 * (Nat.factorial (p - 2) : ℝ))

/-- Ratio of the global double-commutator one-step bound to the norm-factorial bound
`(β_2 / (A_m + 1)) (d / M³) ((p - 1) p (p + 1) / 24)`
(`real_axis_commutator.tex`, Eq. `eq:global-certificate-ratio`, lines 122–123). -/
def globalCertificateRatio (β2 A_m d M : ℝ) (p : ℕ) : ℝ :=
  (β2 / (A_m + 1)) * (d / M ^ 3) * (((p : ℝ) - 1) * (p : ℝ) * ((p : ℝ) + 1) / 24)

/-- Anticommuting Pauli double-commutator profile `d_i = 4 ω² |k_i| + 8 ω k_i²` at `a = 1`
(`real_axis_commutator.tex`, line 148). -/
def pauliCommutatorProfile (ω k_i : ℝ) : ℝ :=
  4 * ω ^ 2 * |k_i| + 8 * ω * k_i ^ 2

/-- Adaptive-order commutator simulation majorant `(3 / 2) ω 2⁻ᵐ`
(`real_axis_commutator.tex`, Proposition `prop:adaptive-commutator-order`, line 210). -/
def adaptiveCommutatorSimMajorant (ω : ℝ) (m : ℕ) : ℝ :=
  (3 / 2 : ℝ) * ω * (2 : ℝ)⁻¹ ^ m

end QuantumAlgorithmResearch.LCHSCommutatorScaling.TensorRealAxisSchedule
