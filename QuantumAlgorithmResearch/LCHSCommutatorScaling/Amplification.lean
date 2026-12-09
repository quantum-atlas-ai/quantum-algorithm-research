import QuantumAlgorithmResearch.LCHSCommutatorScaling.Success
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoefficientLCU
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Amplification window and paid access budget for the rescaled circuit

The exact circuit's uniform success bound supplies a finite mixture with
constant success. The ledger retains both directions of input preparation,
SELECT, and coefficient preparation. These are access counts; local gate
synthesis, finite-bit parameter computation, and sampling the mixture require
their own implementations.
-/
set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open Matrix
open scoped Matrix.Norms.L2Operator

private theorem amplification_repeated_counts (k : ℕ) (g : StaticLchsInstruction)
    (xs : List StaticLchsInstruction) :
    ((List.replicate k xs).flatten).count g = k * xs.count g := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.count_append, ih,
      Nat.add_mul, Nat.one_mul]
    omega

/-- G13: the actual weighted amplification window has constant success and
quadratic dependence on the structural bound in every paid access direction. -/
theorem rescaled_lcu_amplification_budget
    (I : Type) [Fintype I] [DecidableEq I] (P Q B : Matrix I I ℂ)
    (a ω ν t : ℝ) (i₀ : I)
    (hP : P ∈ Matrix.unitaryGroup I ℂ) (hQ : Q ∈ Matrix.unitaryGroup I ℂ)
    (hPP : P * P = 1) (hQQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (hB : B ∈ Matrix.unitaryGroup I ℂ) (hν : 0 < ν) (hsq : ν ^ 2 = ω ^ 2 - a ^ 2) :
    let coeff := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν)
    let V := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q
    let α := coefficientMass coeff
    let D := 1 + (|ω| + |a|) / ν
    let m := staticLchsWindow α (2 * α / D ^ 2)
    let S := Finset.univ.filter (fun x : Fin 3 × I => x.1 = 0)
    0 < m ∧ (m : ℝ) ≤ D ^ 2 + 1 ∧
    (1 / 8 : ℝ) ≤ ∑ j : Fin m, staticLchsIterationWeight m j *
      Qatlib.Foundations.PureStateMath.MeasureProb (Run (preparedMark S) (staticLchsCompile coeff V B 0 i₀ j.val)
        (Qatlib.Foundations.PureStateMath.Ket (0, i₀))) S ∧
    ∀ j : Fin m,
      ((staticLchsWord j.val).count .inputF +
        (staticLchsWord j.val).count .inputB : ℝ) ≤ 2 * D ^ 2 + 3 ∧
      ((staticLchsWord j.val).count .selectF +
        (staticLchsWord j.val).count .selectB : ℝ) ≤ 2 * D ^ 2 + 3 ∧
      (staticLchsWord j.val).count .coefF = 2 * j.val + 1 ∧
      (staticLchsWord j.val).count .coefB = 2 * j.val + 1 ∧
      (staticLchsWord j.val).count .reflect = j.val ∧
      (staticLchsWord j.val).count .mark = j.val ∧
      (staticLchsWord j.val).length = 10 * j.val + 4 := by
  dsimp only
  let c := Real.cos (ν * t)
  let s := Real.sin (ν * t) / ν
  let coeff := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s
  let V := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledUnitaries P Q
  let α := coefficientMass coeff
  let D := 1 + (|ω| + |a|) / ν
  let τ := 2 * α / D ^ 2
  let m := staticLchsWindow α τ
  let S := Finset.univ.filter (fun x : Fin 3 × I => x.1 = 0)
  let y₀ := Run (preparedMark S) (staticLchsCompile coeff V B 0 i₀ 0) (Qatlib.Foundations.PureStateMath.Ket (0, i₀))
  have hcs : c ^ 2 + (ω ^ 2 - a ^ 2) * s ^ 2 = 1 := by
    dsimp [c, s]
    rw [← hsq, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hν.ne')]
    nlinarith [Real.sin_sq_add_cos_sq (ν * t)]
  have hψ : ‖toEuclidean_fromVec (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀)‖ = 1 :=
    (normalized_iff_norm_toEuclidean_fromVec _).mp
      (normalized_applyGate hB (normalized_ket i₀))
  have hl := (rescaled_norm_and_inverse_bound P Q a ω c s hP hQ hPP hQQ hPQ hcs).2
    (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀)
  rw [hψ] at hl
  change 1 ≤ α * ‖toEuclidean_fromVec
    (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c s *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))‖ at hl
  have hα0 : 0 ≤ α := coefficientMass_nonneg coeff
  have hα : 0 < α := by
    by_contra hn
    have hz : α = 0 := le_antisymm (le_of_not_gt hn) hα0
    rw [hz, zero_mul] at hl
    norm_num at hl
  have hV := rescaledUnitaries_unitary P Q hP hQ
  have hD : 0 < D := by dsimp [D]; positivity
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hratio : 2 * α / τ = D ^ 2 := by
    dsimp [τ]
    field_simp [hα.ne', hD.ne']
  have hrootratio : τ / (2 * α) = 1 / D ^ 2 := by
    dsimp [τ]
    field_simp [hα.ne', hD.ne']
  obtain ⟨hm, hmb⟩ := static_lchs_window_bound α τ hα hτ
  rw [hratio] at hmb
  have hp : 1 / D ^ 4 ≤ Qatlib.Foundations.PureStateMath.MeasureProb y₀ S :=
    rescaled_lcu_time_uniform_success I P Q B a ω ν t i₀ hP hQ hPP hQQ hPQ hB hν hsq
  have hroot : τ / (2 * α) ≤ Real.sqrt (Qatlib.Foundations.PureStateMath.MeasureProb y₀ S) := by
    rw [hrootratio]
    have hsqrt := Real.sq_sqrt (measureProb_nonneg y₀ S)
    have hnonneg := Real.sqrt_nonneg (Qatlib.Foundations.PureStateMath.MeasureProb y₀ S)
    have hsmall : 0 ≤ 1 / D ^ 2 := by positivity
    have hpow : (1 / D ^ 2) ^ 2 ≤ (Real.sqrt (Qatlib.Foundations.PureStateMath.MeasureProb y₀ S)) ^ 2 := by
      rw [hsqrt]
      simpa only [div_pow, one_pow, ← pow_mul] using hp
    nlinarith
  have hsuccess := static_lchs_window_success_of_initial_mass I 3 coeff V B 0 i₀ τ
    hα hV hB hτ hroot
  refine ⟨hm, hmb, hsuccess, ?_⟩
  intro j
  obtain ⟨_, _, hsf, hsb, hif, hib, hcf, hcb, _, hlen⟩ :=
    static_lchs_actual_expanded_prepare_select_amplification
      I 3 coeff V B 0 i₀ j.val hα hV hB
  have hj : (j.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast j.isLt.le
  change (m : ℝ) ≤ D ^ 2 + 1 at hmb
  refine ⟨?_, ?_, hcf, hcb, ?_, ?_, hlen⟩
  · rw [hif, hib]
    push_cast
    linarith
  · rw [hsf, hsb]
    push_cast
    linarith
  · simp [staticLchsWord, amplification_repeated_counts]
  · simp [staticLchsWord, amplification_repeated_counts]

end QuantumAlgorithmResearch.LCHSCommutatorScaling
