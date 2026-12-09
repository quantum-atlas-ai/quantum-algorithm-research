module

public import QuantumAlgorithmResearch.TrotterDissipation.DarkStateModel
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Qatlib.Foundations.PureStateMath.MixedState

@[expose] public section

open Qatlib.Foundations.PureStateMath
/-! # Dark eigenvectors obstruct decay of the actual matrix exponential -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation
open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

private theorem exp_apply_of_eigenvector
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (x : E) (z : ℂ) (hx : A x = z • x) :
    exp A x = Complex.exp z • x := by
  have hp (k : ℕ) : (A ^ k) x = z ^ k • x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, hx,
        smul_smul, pow_succ]
  let ev := ContinuousLinearMap.apply ℂ E x
  have hA := (exp_series_hasSum_exp' (𝕂 := ℂ) A).mapL ev
  have hz := (exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const x
  have hA' : HasSum (fun k : ℕ => ((Nat.factorial k : ℂ)⁻¹ * z ^ k) • x) (exp A x) := by
    simpa only [ev, ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply,
      hp, smul_smul] using hA
  have hz' : HasSum (fun k : ℕ => ((Nat.factorial k : ℂ)⁻¹ * z ^ k) • x)
      (Complex.exp z • x) := by
    simpa only [smul_eq_mul, ← Complex.exp_eq_exp_ℂ] using hz
  exact hA'.unique hz'

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A dark vector evolves by the actual unit-modulus phase, including zero vectors. -/
theorem darkState_exp_mulVec (H L : Matrix n n ℂ) (v : n → ℂ) (ω t : ℝ)
    (hH : H *ᵥ v = (ω : ℂ) • v) (hL : L *ᵥ v = 0) :
    exp (t • (Complex.I • H - L)) *ᵥ v =
      Complex.exp (Complex.I * (ω * t : ℝ)) • v := by
  let A := t • (Complex.I • H - L)
  let φ := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
  have hφ : Continuous φ :=
    φ.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have hmap : φ (exp A) = exp (φ A) :=
    map_exp_of_mem_ball (𝕂 := ℂ) φ hφ A (by
      rw [expSeries_radius_eq_top]
      exact edist_lt_top _ _)
  have hAv : A *ᵥ v = (Complex.I * (ω * t : ℝ)) • v := by
    dsimp only [A]
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, hH, hL,
      sub_zero, smul_smul]
    ext i
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
    ring
  have he := exp_apply_of_eigenvector (φ A) (WithLp.toLp 2 v)
    (Complex.I * (ω * t : ℝ)) (by
      change WithLp.toLp 2 (A *ᵥ v) = _
      rw [hAv]
      rfl)
  rw [← hmap] at he
  exact congrArg WithLp.ofLp he

/-- A nonzero dark vector forces a lower bound in the Euclidean operator norm. -/
theorem one_le_norm_dissipativeEvolution_of_darkState
    (H L : Matrix n n ℂ) (h : HasDarkState H L) (t : ℝ) :
    1 ≤ ‖dissipativeEvolution H L t‖ := by
  obtain ⟨v, ω, hv, hH, hL⟩ := h
  let x : EuclideanSpace ℂ n := WithLp.toLp 2 v
  have hx : x ≠ 0 := by
    intro hzero
    exact hv (congrArg WithLp.ofLp hzero)
  have he : dissipativeEvolution H L t x =
      Complex.exp (Complex.I * (ω * t : ℝ)) • x := by
    change WithLp.toLp 2 (exp (t • (Complex.I • H - L)) *ᵥ v) = _
    rw [darkState_exp_mulVec H L v ω t hH hL]
    rfl
  have hn : ‖dissipativeEvolution H L t x‖ = ‖x‖ := by
    rw [he, norm_smul, Complex.norm_exp]
    simp
  have hbound := (dissipativeEvolution H L t).le_opNorm x
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [hn] at hbound
  nlinarith

/-- Necessary direction of G41; the Hermitian/PSD sufficient direction is separate. -/
theorem exponentiallyStable_no_darkState (H L : Matrix n n ℂ)
    (hstable : ExponentiallyStable H L) : ¬ HasDarkState H L := by
  intro hdark
  obtain ⟨C, μ, hC, hμ, hdecay⟩ := hstable
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  have h := (one_le_norm_dissipativeEvolution_of_darkState H L hdark (C / μ)).trans
    (hdecay (C / μ) (div_nonneg hC0 hμ.le))
  have htime : -μ * (C / μ) = -C := by field_simp [hμ.ne']
  rw [htime, Real.exp_neg, ← div_eq_mul_inv] at h
  have hexp : C < Real.exp C := lt_of_lt_of_le (by linarith) (Real.add_one_le_exp C)
  have hlt : C / Real.exp C < 1 := (div_lt_one (Real.exp_pos C)).mpr hexp
  linarith

/-- Direct form for concrete dark-state counterexamples. -/
theorem not_exponentiallyStable_of_darkState (H L : Matrix n n ℂ)
    (h : HasDarkState H L) : ¬ ExponentiallyStable H L :=
  fun hs => exponentiallyStable_no_darkState H L hs h

end QuantumAlgorithmResearch.TrotterDissipation
