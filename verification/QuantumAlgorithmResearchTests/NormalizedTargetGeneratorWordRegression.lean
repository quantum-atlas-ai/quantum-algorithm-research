module

import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetGeneratorReadout
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Algebra
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.NormalizedTargetGeneratorWordRegression

open Matrix
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- The structured comparator uses one controlled query and four gates at its optimal Gram
scale. Scaling the extracted corner recovers the supplied closed form. -/
theorem canonical_structured_lchs_exact_word {n : ℕ}
    (P Q : Operator n) (a ω ν t : ℝ)
    (hPh : P.IsHermitian) (hQh : Q.IsHermitian)
    (hP : P * P = 1) (hQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (hν : 0 < ν) (hsq : ν ^ 2 = ω ^ 2 - a ^ 2)
    (M : Operator n)
    (hM : M = (Real.exp (-a * t) : ℂ) •
      rescaledStep P Q a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν)) :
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
      U ∈ Matrix.unitaryGroup (Fin 2 × Fin n) ℂ ∧
        adjointQueryCount word = 1 ∧ adjointGateCount word = 4 ∧
        readoutKraus U 0 0 = K ∧
        (Real.exp (-a * t) : ℂ) • ((R : ℂ) • K) = M := by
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
  exact ⟨u, v, x, y, hU, hQuery, hGate, hCorner, hPhys⟩


run_cmd do
  for n in [``canonical_structured_lchs_exact_word, ``generator_word_all_readouts,
      ``canonical_generator_readout, ``shared_generator_word_exact] do
    for a in ← Lean.collectAxioms n do
      unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{n} uses {a}"

end Qatlib.Tests.NormalizedTargetGeneratorWordRegression
