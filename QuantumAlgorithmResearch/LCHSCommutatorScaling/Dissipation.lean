import QuantumAlgorithmResearch.LCHSCommutatorScaling.Bounds
import QuantumAlgorithmResearch.LCHSCommutatorScaling.Evolution
import Mathlib.Analysis.SpecialFunctions.Exp
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
set_option backward.isDefEq.respectTransparency false
/-! # Physical exponential decay for the anticommuting family

The closed-form physical evolution contains a scalar attenuation multiplying a
uniformly bounded rescaled operator. Positive attenuation therefore gives actual
operator-norm convergence to zero, for every finite register.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix Filter
open scoped Matrix.Norms.L2Operator Topology

/-- The physical evolution has an explicit exponential envelope at every real time. -/
theorem physical_evolution_norm_bound
    (I : Type) [Fintype I] [DecidableEq I] (P Q : Matrix I I ℂ) (a ω ν t : ℝ)
    (hPu : P ∈ Matrix.unitaryGroup I ℂ) (hQu : Q ∈ Matrix.unitaryGroup I ℂ)
    (hP : P * P = 1) (hQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (hν : 0 < ν) (hsq : ν ^ 2 = ω ^ 2 - a ^ 2) :
    ‖NormedSpace.exp (t • (-(a : ℂ) • (1 : Matrix I I ℂ) +
      Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω))‖ ≤
      Real.exp (-a * t) * (1 + (|ω| + |a|) / ν) := by
  rw [physical_evolution_closed_form I P Q a ω ν t hP hQ hPQ hν.ne' hsq,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left
    ((rescaled_norm_le_mass P Q a ω (Real.cos (ν * t))
      (Real.sin (ν * t) / ν) hPu hQu).trans (rescaled_time_mass_bound a ω ν t hν))
    (Real.exp_pos _).le

/-- Positive attenuation makes the actual physical matrix exponential tend to zero. -/
theorem physical_evolution_tendsto_zero
    (I : Type) [Fintype I] [DecidableEq I] (P Q : Matrix I I ℂ) (a ω ν : ℝ)
    (hPu : P ∈ Matrix.unitaryGroup I ℂ) (hQu : Q ∈ Matrix.unitaryGroup I ℂ)
    (hP : P * P = 1) (hQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (hν : 0 < ν) (hsq : ν ^ 2 = ω ^ 2 - a ^ 2) (ha : 0 < a) :
    Tendsto
      (fun t : ℝ => NormedSpace.exp (t • (-(a : ℂ) • (1 : Matrix I I ℂ) +
        Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω))) atTop (𝓝 0) := by
  have he : Tendsto (fun t : ℝ => Real.exp (-a * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr ha)).mpr tendsto_id)
  have hbound := fun t : ℝ =>
    physical_evolution_norm_bound I P Q a ω ν t hPu hQu hP hQ hPQ hν hsq
  apply squeeze_zero_norm hbound
  simpa only [zero_mul] using he.mul_const (1 + (|ω| + |a|) / ν)

/-- G14: an explicit envelope and actual operator-norm decay of the physical evolution. -/
theorem physical_norm_decay_and_tendsto
    (I : Type) [Fintype I] [DecidableEq I] (P Q : Matrix I I ℂ) (a ω ν : ℝ)
    (hPu : P ∈ Matrix.unitaryGroup I ℂ) (hQu : Q ∈ Matrix.unitaryGroup I ℂ)
    (hP : P * P = 1) (hQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (hν : 0 < ν) (hsq : ν ^ 2 = ω ^ 2 - a ^ 2) :
    (∀ t : ℝ,
      ‖NormedSpace.exp (t • (-(a : ℂ) • (1 : Matrix I I ℂ) +
        Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω))‖ ≤
        Real.exp (-a * t) * (1 + (|ω| + |a|) / ν)) ∧
    (0 < a → Tendsto
      (fun t : ℝ => NormedSpace.exp (t • (-(a : ℂ) • (1 : Matrix I I ℂ) +
        Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω))) atTop (𝓝 0)) := by
  exact ⟨fun t => physical_evolution_norm_bound I P Q a ω ν t hPu hQu hP hQ hPQ hν hsq,
    fun ha => physical_evolution_tendsto_zero I P Q a ω ν hPu hQu hP hQ hPQ hν hsq ha⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling
