import QuantumAlgorithmResearch.LCHSCommutatorScaling.Precision
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoefficientLCU
import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.LCU
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.BlockEncoding.LCU
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Physical output of an actual approximate block and its own amplification

The supplied block unitary is used verbatim, together with its actual adjoint.
The label type is arbitrary, including the numerical PREPARE backend's
`Option (Fin 2)`. No ideal coefficient circuit replaces the supplied block.
The matrix-macro amplification here requires a separate paid implementation.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open Matrix
open scoped Classical Matrix.Norms.L2Operator

private theorem actual_label_probability
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (j₀ : J) (y : Qatlib.Foundations.PureStateMath.QState (J × I)) :
    Qatlib.Foundations.PureStateMath.MeasureProb y (Finset.univ.filter (fun x : J × I => x.1 = j₀)) =
      Qatlib.Foundations.PureStateMath.MeasureProb (fun i => y (j₀, i)) Finset.univ := by
  simp only [Qatlib.Foundations.PureStateMath.MeasureProb, BornProb, Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp

private theorem actual_initial_branch
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix (J × I) (J × I) ℂ) (B : Matrix I I ℂ) (j₀ : J) (i₀ : I) :
    (fun i => preparedAAState (A * TensorGate (1 : Matrix J J ℂ) B)
      (j₀, i₀) (j₀, i)) =
      compress (prepareLift (I := I) (Qatlib.Foundations.PureStateMath.Ket j₀)) A
        (prepareLift (I := I) (Qatlib.Foundations.PureStateMath.Ket j₀)) *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀) := by
  have hentry (i x : I) :
      compress (prepareLift (I := I) (Qatlib.Foundations.PureStateMath.Ket j₀)) A
        (prepareLift (I := I) (Qatlib.Foundations.PureStateMath.Ket j₀)) i x = A (j₀, i) (j₀, x) := by
    simp [compress, Matrix.mul_apply, Matrix.conjTranspose_apply, prepareLift,
      Qatlib.Foundations.PureStateMath.Ket, Fintype.sum_prod_type, mul_ite, ite_mul, apply_ite]
  ext i
  simp [preparedAAState, ApplyGate, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    TensorGate, Qatlib.Foundations.PureStateMath.Ket, Fintype.sum_prod_type, Matrix.one_apply, mul_ite, ite_mul, hentry]

private theorem actual_prepared_span
    {H : Type} [Fintype H] [DecidableEq H]
    (A : Matrix H H ℂ) (x₀ : H) (S : Finset H)
    (hA : A ∈ unitaryGroup H ℂ) (k : ℕ) :
    ∃ a b : ℂ, ApplyGate ((preparedAAIterate A x₀ S) ^ k) (preparedAAState A x₀) =
      a • (preparedAAState A x₀ - Collapse (preparedAAState A x₀) S) +
        b • Collapse (preparedAAState A x₀) S := by
  let p := Qatlib.Foundations.PureStateMath.MeasureProb (preparedAAState A x₀) S
  induction k with
  | zero =>
    refine ⟨1, 1, ?_⟩
    simp [ApplyGate]
  | succ k ih =>
    obtain ⟨a, b, hab⟩ := ih
    obtain ⟨hbad, hgood⟩ := prepared_aa_two_component_step A x₀ S hA
    refine ⟨a * ((1 - 2 * p : ℝ) : ℂ) + b * ((-2 * p : ℝ) : ℂ),
      a * ((2 * (1 - p) : ℝ) : ℂ) + b * ((1 - 2 * p : ℝ) : ℂ), ?_⟩
    rw [pow_succ', applyGate_mul, hab]
    simp only [ApplyGate, Matrix.mulVec_add, Matrix.mulVec_smul] at hbad hgood ⊢
    rw [hbad, hgood]
    dsimp only [p]
    module

private theorem actual_prepared_collinear
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (C : Matrix (J × I) (J × I) ℂ) (j₀ : J) (i₀ : I) (k : ℕ)
    (hC : C ∈ unitaryGroup (J × I) ℂ) :
    let S := Finset.univ.filter (fun x : J × I => x.1 = j₀)
    ∃ z : ℂ,
      (fun i => Run (preparedMark S) (preparedAACircuit C (j₀, i₀) k)
        (Qatlib.Foundations.PureStateMath.Ket (j₀, i₀)) (j₀, i)) =
      z • (fun i => preparedAAState C (j₀, i₀) (j₀, i)) := by
  dsimp only
  let S := Finset.univ.filter (fun x : J × I => x.1 = j₀)
  rw [(prepared_aa_actual_circuit C (j₀, i₀) S k hC).2.2.2]
  obtain ⟨a, z, hz⟩ := actual_prepared_span C (j₀, i₀) S hC k
  rw [hz]
  refine ⟨z, ?_⟩
  ext i
  simp [collapse_apply, S]

private theorem actual_mixture (m : ℕ) (hm : 0 < m) (f : Fin m → ℝ) :
    (∑ j : Fin m, staticLchsIterationWeight m j * f j) =
      (∑ j : Fin m, f j) / (2 * (m : ℝ)) + f ⟨0, hm⟩ / 2 := by
  simp only [staticLchsIterationWeight, add_mul, Finset.sum_add_distrib]
  have hd : (∑ j : Fin m, (if j.val = 0 then (1 / 2 : ℝ) else 0) * f j) =
      f ⟨0, hm⟩ / 2 := by
    have he (j : Fin m) : j.val = 0 ↔ j = ⟨0, hm⟩ := by
      constructor
      · intro hj; exact Fin.ext hj
      · intro hj; simp [hj]
    simp only [he, ite_mul, zero_mul]
    simp [div_eq_mul_inv, mul_comm]
  rw [hd, ← Finset.mul_sum]
  ring

private theorem actual_prepared_window_success
    {H : Type} [Fintype H] [DecidableEq H]
    (A : Matrix H H ℂ) (x₀ : H) (S : Finset H) (α τ : ℝ)
    (hA : A ∈ unitaryGroup H ℂ) (hα : 0 < α) (hτ : 0 < τ)
    (hroot : τ / (2 * α) ≤ Real.sqrt (Qatlib.Foundations.PureStateMath.MeasureProb (preparedAAState A x₀) S)) :
    (1 / 8 : ℝ) ≤ ∑ j : Fin (staticLchsWindow α τ),
      staticLchsIterationWeight (staticLchsWindow α τ) j *
        Qatlib.Foundations.PureStateMath.MeasureProb (Run (preparedMark S) (preparedAACircuit A x₀ j.val) (Qatlib.Foundations.PureStateMath.Ket x₀)) S := by
  let m := staticLchsWindow α τ
  have hm : 0 < m := (static_lchs_window_bound α τ hα hτ).1
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let a := Qatlib.Foundations.PureStateMath.MeasureProb (preparedAAState A x₀) S
  let f := fun j : Fin m =>
    Qatlib.Foundations.PureStateMath.MeasureProb (Run (preparedMark S) (preparedAACircuit A x₀ j.val) (Qatlib.Foundations.PureStateMath.Ket x₀)) S
  have ha0 : 0 ≤ a := measureProb_nonneg _ _
  have hf0 : 0 ≤ ∑ j, f j := Finset.sum_nonneg (fun j _ => measureProb_nonneg _ _)
  have hfzero : f ⟨0, hm⟩ = a := by
    simp [f, a, preparedAACircuit, RepeatCircuit, preparedAAState]
  change (1 / 8 : ℝ) ≤ ∑ j : Fin m, staticLchsIterationWeight m j * f j
  rw [actual_mixture m hm f, hfzero]
  by_cases ha : 1 / 2 ≤ a
  · have hnonneg : 0 ≤ (∑ j, f j) / (2 * (m : ℝ)) := div_nonneg hf0 (by positivity)
    linarith
  · have ha1 : a < 1 / 2 := lt_of_not_ge ha
    have hratio : 0 < τ / (2 * α) := by positivity
    have haPos : 0 < a := Real.sqrt_pos.mp (lt_of_lt_of_le hratio hroot)
    let θ := Real.arcsin (Real.sqrt a)
    have hθ0 : 0 < θ := Real.arcsin_pos.mpr (Real.sqrt_pos.mpr haPos)
    have hroot1 : Real.sqrt a < 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt ha0 (show a < 1 by linarith)
    have hθ1 : θ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hroot1
    have hsin : Real.sin θ = Real.sqrt a :=
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg a]) hroot1.le
    have hprob : a = (Real.sin θ) ^ 2 := by rw [hsin, Real.sq_sqrt ha0]
    have hcos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1⟩
    have hcosHalf : 1 / 2 ≤ Real.cos θ := by
      have ht := Real.sin_sq_add_cos_sq θ
      rw [← hprob] at ht
      nlinarith
    have hsin2 : Real.sqrt a ≤ Real.sin (2 * θ) := by
      rw [Real.sin_two_mul, hsin]
      nlinarith [Real.sqrt_nonneg a]
    have hwindow : 2 * α / τ ≤ (m : ℝ) := by
      exact (Nat.le_ceil (2 * α / τ)).trans (by
        exact_mod_cast (le_max_right 1 (Nat.ceil (2 * α / τ))))
    have hprod : (1 : ℝ) = (2 * α / τ) * (τ / (2 * α)) := by field_simp
    have hmature : 1 ≤ (m : ℝ) * Real.sin (2 * θ) := by
      rw [hprod]
      exact mul_le_mul hwindow (hroot.trans hsin2) (by positivity) hmR.le
    have hu := prepared_aa_uniform_success_lower A x₀ S θ m hA hm hθ0 hθ1 hprob hmature
    change (1 / 4 : ℝ) ≤ (∑ j, f j) / (m : ℝ) at hu
    have he : (∑ j, f j) / (2 * (m : ℝ)) = ((∑ j, f j) / (m : ℝ)) / 2 := by ring
    rw [he]
    linarith

/-- G18: a certified actual block yields the physical normalized output and
a successful window using that block's own forward and adjoint matrices. -/
theorem actual_block_physical_amplification
    (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (P Q B : Matrix I I ℂ) (A : Matrix (J × I) (J × I) ℂ)
    (a ω ν t α ε : ℝ) (j₀ : J) (i₀ : I)
    (hP : P ∈ Matrix.unitaryGroup I ℂ) (hQ : Q ∈ Matrix.unitaryGroup I ℂ)
    (hPP : P * P = 1) (hQQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (hB : B ∈ Matrix.unitaryGroup I ℂ) (hν : 0 < ν)
    (hsq : ν ^ 2 = ω ^ 2 - a ^ 2) (hε : 0 < ε) :
    let D := 1 + (|ω| + |a|) / ν
    let M := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν)
    let F := prepareLift (I := I) (Qatlib.Foundations.PureStateMath.Ket j₀)
    BlockEncoding M A F F α ε → ε ≤ 1 / (2 * D) →
    let C := A * TensorGate (1 : Matrix J J ℂ) B
    let S := Finset.univ.filter (fun x : J × I => x.1 = j₀)
    let m := staticLchsWindow α (1 / D)
    0 < m ∧ (m : ℝ) ≤ 2 * α * D + 1 ∧
    (1 / (2 * α * D)) ^ 2 ≤ Qatlib.Foundations.PureStateMath.MeasureProb
      (Run (preparedMark S) (preparedAACircuit C (j₀, i₀) 0) (Qatlib.Foundations.PureStateMath.Ket (j₀, i₀))) S ∧
    (∀ k : ℕ,
      let y := Run (preparedMark S) (preparedAACircuit C (j₀, i₀) k) (Qatlib.Foundations.PureStateMath.Ket (j₀, i₀))
      0 < Qatlib.Foundations.PureStateMath.MeasureProb y S →
      Matrix.traceNorm
        (staticLchsOutputDensity (fun i => y (j₀, i)) -
          staticLchsOutputDensity
            (NormedSpace.exp (t • (-(a : ℂ) • (1 : Matrix I I ℂ) +
              Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω)) *ᵥ (B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀))) ≤ 4 * ε * D) ∧
    (1 / 8 : ℝ) ≤ ∑ j : Fin m, staticLchsIterationWeight m j *
      Qatlib.Foundations.PureStateMath.MeasureProb (Run (preparedMark S) (preparedAACircuit C (j₀, i₀) j.val)
        (Qatlib.Foundations.PureStateMath.Ket (j₀, i₀))) S := by
  dsimp only
  intro henc hεD
  let c := Real.cos (ν * t)
  let s := Real.sin (ν * t) / ν
  let M := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω c s
  let F := prepareLift (I := I) (Qatlib.Foundations.PureStateMath.Ket j₀)
  let K := compress F A F
  let ψ := B *ᵥ Qatlib.Foundations.PureStateMath.Ket i₀
  let x := M *ᵥ ψ
  let v := K *ᵥ ψ
  let y := (α : ℂ) • v
  let D := 1 + (|ω| + |a|) / ν
  let C := A * TensorGate (1 : Matrix J J ℂ) B
  let S := Finset.univ.filter (fun z : J × I => z.1 = j₀)
  have hD : 0 < D := by dsimp [D]; positivity
  have hα : 0 < α := henc.normalization_pos
  have hτ : 0 < 1 / D := by positivity
  have hC : C ∈ unitaryGroup (J × I) ℂ :=
    (unitaryGroup _ ℂ).mul_mem henc.unitary
      (tensorGate_unitary (unitaryGroup J ℂ).one_mem hB)
  have hψ : ‖toEuclidean_fromVec ψ‖ = 1 :=
    (normalized_iff_norm_toEuclidean_fromVec ψ).mp
      (normalized_applyGate hB (normalized_ket i₀))
  have hcs : c ^ 2 + (ω ^ 2 - a ^ 2) * s ^ 2 = 1 := by
    dsimp [c, s]
    rw [← hsq, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hν.ne')]
    nlinarith [Real.sin_sq_add_cos_sq (ν * t)]
  have hmass : coefficientMass (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s) ≤ D :=
    rescaled_time_mass_bound a ω ν t hν
  have hlow := (rescaled_norm_and_inverse_bound P Q a ω c s
    hP hQ hPP hQQ hPQ hcs).2 ψ
  rw [hψ] at hlow
  change 1 ≤ coefficientMass (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledCoefficients a ω c s) *
    ‖toEuclidean_fromVec x‖ at hlow
  have hnorm : 1 / D ≤ ‖toEuclidean_fromVec x‖ := by
    apply (div_le_iff₀ hD).2
    nlinarith [norm_nonneg (toEuclidean_fromVec x)]
  have hop : ‖α • K - M‖ ≤ ε := by
    rw [norm_sub_rev]
    exact henc.error_le
  have hvec : ‖toEuclidean_fromVec (y - x)‖ ≤ ε := by
    have hh := Qatlib.Concepts.BlockEncoding.Postselection.stateVector_mulVec_norm_le (α • K - M) ψ
    change ‖toEuclidean_fromVec ((α • K - M) *ᵥ ψ)‖ ≤
      ‖α • K - M‖ * ‖toEuclidean_fromVec ψ‖ at hh
    rw [hψ, mul_one] at hh
    have hh' := hh.trans hop
    have hαK : α • K = (α : ℂ) • K := by
      ext i j
      simp [Complex.real_smul]
    rw [hαK] at hh'
    simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Complex.real_smul,
      y, v, x] using hh'
  have hεhalf : ε ≤ (1 / D) / 2 := by
    calc
      ε ≤ 1 / (2 * D) := hεD
      _ = (1 / D) / 2 := by ring
  have hraw := (static_lchs_output_density_error_of_vector_error
    x y ε (1 / D) hε hτ hεhalf hnorm hvec).2
  have hαC : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have herr : Matrix.traceNorm (staticLchsOutputDensity v -
      staticLchsOutputDensity x) ≤ 4 * ε * D := by
    change Matrix.traceNorm (staticLchsOutputDensity ((α : ℂ) • v) -
      staticLchsOutputDensity x) ≤ 4 * ε / (1 / D) at hraw
    rw [static_lchs_output_density_smul v (α : ℂ) hαC] at hraw
    have hbudget : 4 * ε / (1 / D) = 4 * ε * D := by field_simp
    simpa only [hbudget] using hraw
  have hnormy : (1 / D) / 2 ≤ ‖toEuclidean_fromVec y‖ := by
    have hh := norm_sub_norm_le (toEuclidean_fromVec x) (toEuclidean_fromVec y)
    have he : ‖toEuclidean_fromVec x - toEuclidean_fromVec y‖ ≤ ε := by
      rw [norm_sub_rev]
      simpa only [toEuclidean_fromVec, WithLp.toLp_sub] using hvec
    have hh' := hh.trans he
    linarith
  have hyscale : ‖toEuclidean_fromVec y‖ = α * ‖toEuclidean_fromVec v‖ := by
    dsimp only [y]
    rw [toEuclidean_fromVec, WithLp.toLp_smul, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg hα.le]
    rfl
  have hv : (1 / D) / (2 * α) ≤ ‖toEuclidean_fromVec v‖ := by
    apply (div_le_iff₀ (mul_pos (by norm_num) hα)).2
    rw [hyscale] at hnormy
    nlinarith
  have hbranch : (fun i => preparedAAState C (j₀, i₀) (j₀, i)) = v :=
    actual_initial_branch A B j₀ i₀
  have hp : Qatlib.Foundations.PureStateMath.MeasureProb (preparedAAState C (j₀, i₀)) S =
      ‖toEuclidean_fromVec v‖ ^ 2 := by
    rw [actual_label_probability, hbranch, norm_toEuclidean_fromVec_sq]
    rfl
  have hroot : (1 / D) / (2 * α) ≤
      Real.sqrt (Qatlib.Foundations.PureStateMath.MeasureProb (preparedAAState C (j₀, i₀)) S) := by
    rw [hp, Real.sqrt_sq (norm_nonneg _)]
    exact hv
  obtain ⟨hm, hmb⟩ := static_lchs_window_bound α (1 / D) hα hτ
  have hratio : 2 * α / (1 / D) = 2 * α * D := by field_simp
  rw [hratio] at hmb
  have hbase : (1 / (2 * α * D)) ^ 2 ≤
      Qatlib.Foundations.PureStateMath.MeasureProb (preparedAAState C (j₀, i₀)) S := by
    rw [hp]
    have hratio' : (1 / D) / (2 * α) = 1 / (2 * α * D) := by ring
    rw [hratio'] at hv
    exact pow_le_pow_left₀ (by positivity) hv 2
  refine ⟨hm, hmb, ?_, ?_,
    actual_prepared_window_success C (j₀, i₀) S α (1 / D) hC hα hτ hroot⟩
  · simpa only [preparedAACircuit, RepeatCircuit, List.append_nil, run_gate,
      run_nil, preparedAAState] using hbase
  · intro k hsuccess
    obtain ⟨z, hz⟩ := actual_prepared_collinear C j₀ i₀ k hC
    have hz0 : z ≠ 0 := by
      intro hzero
      rw [actual_label_probability, hz, hzero, zero_smul] at hsuccess
      simp [Qatlib.Foundations.PureStateMath.MeasureProb, BornProb] at hsuccess
    rw [hz, hbranch, static_lchs_output_density_smul v z hz0]
    have hexp : (Real.exp (-a * t) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.exp_pos (-a * t)).ne'
    rw [physical_evolution_closed_form I P Q a ω ν t hPP hQQ hPQ hν.ne' hsq,
      Matrix.smul_mulVec, static_lchs_output_density_smul _ _ hexp]
    exact herr

end QuantumAlgorithmResearch.LCHSCommutatorScaling
