import QuantumAlgorithmResearch.CouplingWarmStart.FactoryPrecision
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelHelpers
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs

/-! Literal arithmetic thresholds and same-source runtime consumers. The
native comparator, finite selector and total-cost obligations remain open. -/
open Qatlib QuantumAlgorithmResearch.CouplingWarmStart Matrix
open scoped BigOperators ComplexOrder
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

example : factoryAmplitudeThreshold 1 5 3 = 3 := by norm_num [factoryAmplitudeThreshold]
example : factoryAmplitudeThreshold 4 5 3 = 7 := by norm_num [factoryAmplitudeThreshold]
example (d h : ℕ) (hd : 0 < d) : factoryAmplitudeThreshold d d h = 2 ^ h :=
  factoryAmplitudeThreshold_full d h hd

-- The actual integer sqrt/div implementation, rather than a real-floor oracle.
example (a d h : ℕ) (hd : 0 < d) :
    (Nat.sqrt ((2^h)^2*a/d) : ℝ) ≤ (2^h : ℝ)*Real.sqrt ((a : ℝ)/d) ∧
    (2^h : ℝ)*Real.sqrt ((a : ℝ)/d) < (Nat.sqrt ((2^h)^2*a/d) : ℝ)+1 :=
  factoryAmplitudeThreshold_spec a d h hd

-- All retry exits are included at the minimum permitted precision h=3.
example (a d : ℕ) (hd : 0 < d) (ha : a ≤ d) :
    Matrix.traceNorm
      (factoryEnvironment 3 (fun b => Nat.sqrt (64 * (if b then a else d-a) / d)) 12 -
        outerProduct (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment ((a : ℝ)/d))) / 2 ≤ 1/4 := by
  have hb := factoryRationalEnvironment_error a d 3 hd ha (by decide)
  have he : factoryRationalThresholds a d 3 =
      fun b => Nat.sqrt (64 * (if b then a else d-a) / d) := by
    funext b
    rfl
  rw [he, factoryRationalAmplitude_source a d hd ha] at hb
  convert hb using 1
  norm_num

-- The source is the pre-existing heat-bath source on the full data register;
-- no henv or final-state certificate is an input to this theorem.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (a d h : ℕ) (hd : 0 < d) (ha : a ≤ d) (hh : 3 ≤ h) (m : ℕ)
    (ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : ρ.PosSemidef) (htρ : Matrix.trace ρ = 1) :
    let p := (a : ℝ) / d
    let hq := Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment_normalized p (by positivity)
      ((div_le_one (by exact_mod_cast hd)).mpr (by exact_mod_cast ha))
    let A := fun b : Bool => Nat.sqrt ((2^h)^2 * (if b then a else d-a) / d)
    Matrix.traceNorm
      ((hcFullRun (fun _ => hcFactoryChannel G hn h A (4*h)) m).map ρ -
        (hcFullRun (fun _ => hcFullAverageChannel G (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment p) hq hn) m).map ρ) / 2 ≤
      (m : ℝ) * (2 / (2 ^ h : ℝ)) :=
  hcRationalFactoryRun_error G hn a d h hd ha hh m ρ hρ htρ

-- Rational fugacity uses numerator u and complementary numerator v.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (u v h : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hh : 3 ≤ h) (m : ℕ) (ρ : Matrix (Reg n) (Reg n) ℂ)
    (hρ : ρ.PosSemidef) (htρ : Matrix.trace ρ = 1) :
    let lam := (u : ℝ) / v
    let hlam : 0 < lam := div_pos (by exact_mod_cast hu) (by exact_mod_cast hv)
    Matrix.traceNorm
      ((hcFullRun (fun _ => hcFactoryChannel G hn h
        (fun b => Nat.sqrt ((2^h)^2 * (if b then u else v) / (u+v))) (4*h)) m).map ρ -
        (hcFullRun (fun _ => hcPhysicalChannel G lam hlam hn) m).map ρ) / 2 ≤
      (m : ℝ) * (2 / (2 ^ h : ℝ)) := by
  have hb := hcRationalFactoryRun_fugacity_error G hn u v h hu hv hh m ρ hρ htρ
  have he : factoryRationalThresholds u (u+v) h =
      fun b => Nat.sqrt ((2^h)^2 * (if b then u else v) / (u+v)) := by
    funext b
    cases b <;> simp [factoryRationalThresholds, factoryAmplitudeThreshold]
  rw [he] at hb
  exact hb

namespace IndependentRationalFactoryAudit

/-- The two asymmetric thresholds are evaluated by the actual integer program. -/
theorem rational_thresholds_exact :
    factoryRationalThresholds 1 5 3 = fun b => if b then 3 else 7 := by
  funext b
  cases b <;> norm_num [factoryRationalThresholds, factoryAmplitudeThreshold]

private theorem threshold_width : ∀ b, factoryRationalThresholds 1 5 3 b ≤ 2 ^ 3 := by
  intro b
  rw [rational_thresholds_exact]
  cases b <;> norm_num

/-- A concrete successful mass distinct from the conditional normalization. -/
theorem asymmetric_actual_mass :
    factorySuccessMass 3 (factoryRationalThresholds 1 5 3) = 29 / 64 := by
  rw [factorySuccessMass_formula 3 _ threshold_width, rational_thresholds_exact]
  norm_num

/-- Coherence of the unnormalized measured successful branch. -/
theorem asymmetric_success_offdiagonal :
    factorySuccessDensity 3 (factoryRationalThresholds 1 5 3) false true = (21 / 128 : ℂ) := by
  rw [factorySuccessDensity_coefficient 3 _ threshold_width, rational_thresholds_exact]
  norm_num [Matrix.smul_apply, outerProduct, map_ofNat]

/-- Every retry count retains the failed mass. The L=0 branch has zero
coherence; free postselection would incorrectly give constant 21/58. -/
theorem asymmetric_retry_offdiagonal (L : ℕ) :
    factoryEnvironment 3 (factoryRationalThresholds 1 5 3) L 0 1 =
      (21 / 128 : ℂ) * ∑ k ∈ Finset.range L, (35 / 64 : ℂ) ^ k := by
  rw [factoryEnvironment, factoryRetryDensity_closed]
  change
    ((∑ k ∈ Finset.range L, (((1 - factorySuccessMass 3 (factoryRationalThresholds 1 5 3) : ℝ) : ℂ) ^ k)) •
      factorySuccessDensity 3 (factoryRationalThresholds 1 5 3) +
      (((1 - factorySuccessMass 3 (factoryRationalThresholds 1 5 3) : ℝ) : ℂ) ^ L) •
        outerProduct (Qatlib.Foundations.PureStateMath.Ket false)) false true = _
  simp only [Matrix.add_apply, Matrix.smul_apply]
  rw [asymmetric_success_offdiagonal, asymmetric_actual_mass]
  norm_num [outerProduct, Qatlib.Foundations.PureStateMath.Ket]
  ring

end IndependentRationalFactoryAudit
