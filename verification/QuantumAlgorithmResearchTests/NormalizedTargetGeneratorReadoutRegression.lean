module

public import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetGeneratorReadout
public import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetSqrt
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Algebra
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.NormalizedTargetGeneratorReadoutRegression

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.HspRecovery.SieveLaw
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- The actual one-controlled-query word for the structured comparator at its supplied
closed form uses its optimal Gram scale and supplies a uniform success floor and
square-root precision on the supplied joint input. -/
public theorem canonical_structured_lchs_paid_precision {n r : ℕ}
    (P Q : Operator n) (a ω ν t : ℝ)
    (hPh : P.IsHermitian) (hQh : Q.IsHermitian)
    (hP : P * P = 1) (hQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (hν : 0 < ν) (hsq : ν ^ 2 = ω ^ 2 - a ^ 2)
    (M : Operator n)
    (hM : M = (Real.exp (-a * t) : ℂ) •
      rescaledStep P Q a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν))
    (X Y : Matrix (Fin r × Fin n) (Fin r × Fin n) ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (hX1 : Matrix.trace X = 1) (hY1 : Matrix.trace Y = 1)
    (η ξ : ℝ) (hprep : Matrix.traceNorm (X - Y) ≤ η) :
    let c := Real.cos (ν * t)
    let s := Real.sin (ν * t) / ν
    let d := a * s
    let R := sharpGramRadius d
    let K := ((R⁻¹ : ℝ) : ℂ) • rescaledStep P Q a ω c s
    ∃ u v x y : ℝ,
      let S := generatorHalfRotation P u v
      let B := generatorPrepareRotation x y
      let Qs := if 0 ≤ d then Q else -Q
      let word := generatorReadoutWord S B
      let U := evaluate (generatorSelector Qs) word
      ∃ _hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin n) ℂ,
        adjointQueryCount word = 1 ∧ adjointGateCount word = 4 ∧
        readoutKraus U 0 0 = K ∧
        (Real.exp (-a * t) : ℂ) • ((R : ℂ) • K) = M ∧
        ∀ (V : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ)
          (hV : V ∈ Matrix.unitaryGroup (Fin 2 × Fin n) ℂ), ‖V - U‖ ≤ ξ →
          let A := ChannelAmplification ((readoutInstrument V hV 0).branch 0) r X
          let T := ChannelAmplification (conjBranch K) r Y
          let p := (Matrix.trace A).re
          let q := (Matrix.trace T).re
          1 / (R * R) ^ (2 : ℕ) ≤ q ∧
            (max 0 (Real.sqrt (max 0 (q - η / 2)) - ξ)) ^ (2 : ℕ) ≤ p ∧
            (q = 0 → T = 0 ∧ normalizedPositiveBranch T = 0 ∧
              p ≤ η / 2 + ξ ∧ p ≤ (Real.sqrt (η / 2) + ξ) ^ (2 : ℕ)) ∧
            (ξ < Real.sqrt (q - η / 2) →
              0 < p ∧ Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch T) / 2 ≤
                ξ / Real.sqrt (q - η / 2) + η / (2 * q)) := by
  intro c s d R K
  have hcurve : c ^ 2 + (ω ^ 2 - a ^ 2) * s ^ 2 = 1 := by
    change Real.cos (ν * t) ^ 2 + (ω ^ 2 - a ^ 2) * (Real.sin (ν * t) / ν) ^ 2 = 1
    rw [← hsq, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hν.ne')]
    nlinarith [Real.sin_sq_add_cos_sq (ν * t)]
  have hcurve' : c ^ 2 + (ω * s) ^ 2 - d ^ 2 = 1 := by
    calc
      _ = c ^ 2 + (ω ^ 2 - a ^ 2) * s ^ 2 := by dsimp only [d]; ring
      _ = 1 := hcurve
  obtain ⟨u, v, x, y, hU, hQuery, hGate, hK⟩ := canonical_generator_readout
    P Q c (ω * s) d hPh hQh hP hQ hPQ hcurve'
  let U := evaluate (generatorSelector (if 0 ≤ d then Q else -Q))
    (generatorReadoutWord (generatorHalfRotation P u v) (generatorPrepareRotation x y))
  change readoutKraus U 0 0 =
    ((R⁻¹ : ℝ) : ℂ) • rescaledStep P Q (a * s) (ω * s) c 1 at hK
  rw [rescaledStep_physical_coefficients] at hK
  have hCorner : readoutKraus U 0 0 = K := hK
  let F := rescaledStep P Q a ω c s
  have hR : 0 < R := add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 (by positivity)) (abs_nonneg _)
  have hPhys : (Real.exp (-a * t) : ℂ) • ((R : ℂ) • K) = M := by
    change (Real.exp (-a * t) : ℂ) • ((R : ℂ) • (((R⁻¹ : ℝ) : ℂ) • F)) = _
    rw [smul_smul (R : ℂ), ← Complex.ofReal_mul, mul_inv_cancel₀ hR.ne', Complex.ofReal_one, one_smul]
    exact hM.symm
  have hLeft : rescaledStep P Q a ω c (-s) * F = 1 :=
    (rescaledStep_inverse P Q a ω c s hP hQ hPQ hcurve).1
  have hInv : F⁻¹ * F = 1 := by rw [Matrix.inv_eq_left_inv hLeft]; exact hLeft
  let L := (R : ℂ) • F⁻¹
  have hLK : L * K = 1 := by
    change ((R : ℂ) • F⁻¹) * (((R⁻¹ : ℝ) : ℂ) • F) = 1
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hR.ne', Complex.ofReal_one, one_smul, hInv]
  have hNegCurve : c ^ 2 + (ω * (-s)) ^ 2 - (a * (-s)) ^ 2 = 1 := by
    simpa only [mul_neg, neg_sq] using hcurve'
  have hInvNorm := sharp_gram_operator_norm P Q c (ω * (-s)) (a * (-s))
    hPh hQh hP hQ hPQ hNegCurve
  rw [rescaledStep_physical_coefficients] at hInvNorm
  have hRad : sharpGramRadius (a * (-s)) = R := by
    change sharpGramRadius (a * (-s)) = sharpGramRadius (a * s)
    simp [sharpGramRadius, mul_neg]
  have hNorm : ‖F⁻¹‖ ≤ R := by
    rw [Matrix.inv_eq_left_inv hLeft]
    simpa only [hRad] using hInvNorm
  have hL : ‖L‖ ≤ R * R := by
    change ‖(R : ℂ) • F⁻¹‖ ≤ R * R
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    exact mul_le_mul_of_nonneg_left hNorm hR.le
  have hFloor := conjugation_mass_lower_of_left_inverse K L (R * R)
    (mul_pos hR hR) hL hLK Y hY hY1
  refine ⟨u, v, x, y, hU, hQuery, hGate, hCorner, hPhys, ?_⟩
  intro V hV hgate
  have hIdeal : (readoutInstrument U hU 0).branch 0 = conjBranch K := by
    change conjBranch (readoutKraus U 0 0) = _
    rw [hCorner]
  have h := common_readout_sqrt_precision V U hV hU 0 X Y hX hY hX1 hY1 η ξ hprep hgate
  rw [hIdeal] at h
  exact ⟨hFloor, h⟩

run_cmd
  for axiomName in (← Lean.collectAxioms ``canonical_structured_lchs_paid_precision) do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
      throwError "Unexpected axiom {axiomName} in canonical_structured_lchs_paid_precision."

end Qatlib.Tests.NormalizedTargetGeneratorReadoutRegression
