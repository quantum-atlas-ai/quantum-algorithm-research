module

public import QuantumAlgorithmResearch.HamTExtension.Gram
public import QuantumAlgorithmResearch.HamTExtension.Markov
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Filter Polynomial
open scoped BigOperators Interval

namespace HamTExtension

@[expose] public noncomputable section

/-- A nonnegative bump of height one formed from the squared normalized profile. -/
def coarseBump (J n : ℕ) (P : ℝ) (s : ℝ) : ℝ := (coarseProfile J n s)^2 / P

/-- Forward differences preserve continuity of the underlying polynomial evaluations. -/
theorem coarse_bump_continuous (J n : ℕ) (P : ℝ) : Continuous (coarseBump J n P) := by
  have h (k : ℕ) : Continuous ((fwdDiff (1 : ℝ))^[k] (gramSeed J n).eval) := by
    induction k with
    | zero => simpa using (gramSeed J n).continuous
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (ih.comp (continuous_id.add continuous_const)).sub ih
  exact ((((h n).comp (continuous_const.mul continuous_id)).div_const _).pow 2).div_const _

/-- The normalized Gram profile is a polynomial on the physical interval. -/
private theorem coarse_bump_polynomial (J n : ℕ) (P : ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ 2*n ∧ ∀ s : ℝ, p.eval s = coarseBump J n P s := by
  let r : ℝ[X] := C (J : ℝ) * X
  let S := √(∑ x ∈ Finset.range J, (gramValue J n x)^2)
  let g : ℝ[X] := C S⁻¹ * (gramPolynomial J n).comp r
  let p := C P⁻¹ * g^2
  have hr : r.natDegree ≤ 1 := (natDegree_C_mul_le (J : ℝ) X).trans (by simp)
  have hg : g.natDegree ≤ n := (natDegree_C_mul_le S⁻¹ _).trans <|
    natDegree_comp_le.trans (by simpa only [mul_one] using Nat.mul_le_mul (gram_polynomial_degree J n) hr)
  refine ⟨p, (natDegree_C_mul_le P⁻¹ _).trans (natDegree_pow_le_of_le 2 hg), ?_⟩
  intro s
  simp only [p, g, r, eval_mul, eval_C, eval_pow, eval_comp, eval_X, gram_polynomial_eval,
    coarseBump, coarseProfile, S]
  ring

/-- The centered Markov constant follows from the Gram polynomial, rather than a witness premise. -/
theorem coarse_bump_lipschitz {J n : ℕ} {P : ℝ} (hP : 0 < P)
    (hpeak : ∀ s ∈ Icc (0 : ℝ) 1, (coarseProfile J n s)^2 ≤ P) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |coarseBump J n P x - coarseBump J n P y| ≤ 2*(2*(n : ℝ))^2*|x-y| := by
  obtain ⟨p, hd, hp⟩ := coarse_bump_polynomial J n P
  have hb (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : p.eval x ∈ Icc (0 : ℝ) 1 := by
    rw [hp]
    exact ⟨div_nonneg (sq_nonneg _) hP.le, (div_le_one hP).mpr (hpeak x hx)⟩
  simpa only [hp, Nat.cast_mul, Nat.cast_ofNat] using unit_polynomial_lipschitz hd hb

/-- Compactness supplies the positive peak used to normalize the Gram bump. -/
theorem coarse_bump_peak {J n : ℕ} (hJ : n < J) :
    ∃ P : ℝ, ∃ m ∈ Icc (0 : ℝ) 1, 0 < P ∧ (coarseProfile J n m)^2 = P ∧
      ∀ x ∈ Icc (0 : ℝ) 1, (coarseProfile J n x)^2 ≤ P := by
  have hf : Continuous (fun x => (coarseProfile J n x)^2) := by
    have he : (fun x => (coarseProfile J n x)^2) = coarseBump J n 1 := by
      funext x
      simp [coarseBump]
    rw [he]
    exact coarse_bump_continuous J n 1
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨1,h₁⟩ hf.continuousOn
  have hmax' := isMaxOn_iff.mp hmax
  have hpos : 0 < (coarseProfile J n 1)^2 := by
    rw [(coarse_profile_witness hJ).2]
    have hJ' : 0 < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
    exact (show 0 < (2*(n : ℝ)+1)/J * Real.exp ((n : ℝ)*(n+1)/J) by positivity)
      |>.trans_le (gridLeverage_exp_lower hJ)
  exact ⟨_, m, hm, hpos.trans_le (hmax' 1 h₁), rfl, hmax'⟩

/-- A continuous nonnegative peak with the Markov Lipschitz bound has the required area. -/
theorem area_of_lipschitz_peak {f : ℝ → ℝ} (hf : Continuous f) {d m : ℝ} (hd : 1 ≤ d)
    (hm : m ∈ Icc (0 : ℝ) 1) (hpeak : f m = 1)
    (hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    (hlip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ 2*d^2*|x-y|) :
    1/(8*d^2) ≤ ∫ x in (0 : ℝ)..1, f x := by
  let r := 1/(4*d^2)
  have hd' : 0 < d := by linarith
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 1/2 := by
    unfold r
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ d+1 by positivity)]
  have hrad : 2*d^2*r = 1/2 := by
    unfold r
    field_simp [hd'.ne']
    ring
  have hnear (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hxm : |x-m| ≤ r) : 1/2 ≤ f x := by
    have h := (hlip x hx m hm).trans (mul_le_mul_of_nonneg_left hxm (by positivity : 0 ≤ 2*d^2))
    rw [hpeak, hrad] at h
    linarith [(abs_le.mp h).1]
  obtain ⟨a,b,ha,hab,hb,hlen,hlocal⟩ :
      ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ b-a = r ∧
        (∀ x ∈ Icc a b, |x-m| ≤ r) := by
    by_cases h : m ≤ 1/2
    · refine ⟨m, m+r, hm.1, by linarith, by linarith, by ring, ?_⟩
      intro x hx
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
      linarith [hx.2]
    · refine ⟨m-r, m, by linarith, by linarith, hm.2, by ring, ?_⟩
      intro x hx
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
      linarith [hx.1]
  have hsub {x : ℝ} (hx : x ∈ Icc a b) : x ∈ Icc (0 : ℝ) 1 :=
    ⟨ha.trans hx.1, hx.2.trans hb⟩
  have hmid := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
    ((continuous_const (y := (1/2 : ℝ))).intervalIntegrable a b)
    (hf.intervalIntegrable a b) (fun x hx => hnear x (hsub hx) (hlocal x hx))
  have hfirst := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) ha
    (fun x hx => hpos x ⟨hx.1, hx.2.trans (hab.trans hb)⟩)
  have hlast := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hb
    (fun x hx => hpos x ⟨ha.trans (hab.trans hx.1), hx.2⟩)
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hf.intervalIntegrable 0 a) (hf.intervalIntegrable a b)
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hf.intervalIntegrable 0 b) (hf.intervalIntegrable b 1)
  rw [intervalIntegral.integral_const, hlen] at hmid
  have he : r*(1/2) = 1/(8*d^2) := by unfold r; ring
  rw [smul_eq_mul, he] at hmid
  linarith

/-- The two ideal phases of the commuting witness differ by at least three error units. -/
theorem commuting_phase_gap {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/4) :
    3 * ε ≤ ‖Complex.exp ((↑(2*ε) : ℂ) * Complex.I) -
      Complex.exp ((↑(-(2*ε)) : ℂ) * Complex.I)‖ := by
  have hsmall : (2*ε)^3 ≤ 2*ε*(1/2)^2 := by
    have h₁ : (2*ε)^2 ≤ (1/2)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*ε by positivity)]
  have hs := Real.sin_ge_sub_cube (show 0 ≤ 2*ε by positivity)
  have hs' : 0 ≤ Real.sin (2*ε) := by linarith
  rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  have he :
      (↑(Real.cos (2*ε)) : ℂ) + ↑(Real.sin (2*ε)) * Complex.I -
        (↑(Real.cos (2*ε)) + ↑(-Real.sin (2*ε)) * Complex.I) =
        (↑(2 * Real.sin (2*ε)) : ℂ) * Complex.I := by push_cast; ring
  rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  linarith

/-- A circuit accurate for both opposite phases has output separation at least (arepsilon). -/
theorem commuting_output_separation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/4) {ψ x y : E} (hψ : ‖ψ‖ = 1)
    (hx : ‖x - Complex.exp (↑(2*ε) * Complex.I) • ψ‖ ≤ ε)
    (hy : ‖y - Complex.exp (↑(-(2*ε)) * Complex.I) • ψ‖ ≤ ε) :
    ε ≤ ‖x-y‖ := by
  let a := Complex.exp (↑(2*ε) * Complex.I) • ψ
  let b := Complex.exp (↑(-(2*ε)) * Complex.I) • ψ
  have hgap : 3*ε ≤ ‖a-b‖ := by
    dsimp [a, b]
    rw [← sub_smul, norm_smul, hψ, mul_one]
    exact commuting_phase_gap hε hε'
  have h₁ : ‖a-b‖ ≤ ‖a-x‖ + ‖x-b‖ := norm_sub_le_norm_sub_add_norm_sub ..
  have h₂ : ‖x-b‖ ≤ ‖x-y‖ + ‖y-b‖ := norm_sub_le_norm_sub_add_norm_sub ..
  rw [norm_sub_rev a x] at h₁
  change ‖x-a‖ ≤ ε at hx
  change ‖y-b‖ ≤ ε at hy
  linarith

/-- The explicit Gram bump has a small sampled block when scaled to an integrated phase of (2arepsilon). -/
theorem coarse_bump_contract {J n : ℕ} {A ε P : ℝ} (hJ : n < J)
    (hA : 0 < A) (hε : 0 < ε) (hP : 0 < P)
    (hI : 0 < ∫ s in (0 : ℝ)..1, coarseBump J n P s) :
    let I_h := ∫ s in (0 : ℝ)..1, coarseBump J n P s
    let scale := 2*ε/(A*I_h)
    A * (scale * I_h) = 2*ε ∧
      ∀ j < J, |scale * coarseBump J n P ((j : ℝ)/J)| ≤ 2*ε/(A*I_h*P) := by
  dsimp only
  set I_h := ∫ s in (0 : ℝ)..1, coarseBump J n P s
  have hscale : 0 < 2*ε/(A*I_h) := by positivity
  constructor
  · field_simp
  · intro j hj
    unfold coarseBump
    rw [abs_of_nonneg (by positivity)]
    have hh := (coarse_profile_witness hJ).1 j hj
    calc
      _ ≤ (2*ε/(A*I_h))*(1/P) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh hP.le) hscale.le
      _ = _ := by field_simp

/-- The coarse-grid query bound from the actual Gram profile, its area and two accurate transcripts.
The per-query premise is the oracle distance bound for the selected two completions. -/
theorem coarse_query_obstruction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {J n q : ℕ} {A ε P m : ℝ} (hn : 0 < n) (hJ : n < J)
    (hA : 0 < A) (hε : 0 < ε) (hε' : ε ≤ 1/4) (hP : 0 < P)
    (hm : m ∈ Icc (0 : ℝ) 1) (hmax : (coarseProfile J n m)^2 = P)
    (hpeak : ∀ s ∈ Icc (0 : ℝ) 1, (coarseProfile J n s)^2 ≤ P)
    (u v : ℕ → E → E) (x y : ℕ → E) (ψ : E) (hψ : ‖ψ‖ = 1)
    (hx : ∀ k, x (k+1) = u k (x k)) (hy : ∀ k, y (k+1) = v k (y k))
    (h0 : x 0 = y 0) (hu : ∀ k, LipschitzWith 1 (u k))
    (hclose : ∀ k, ‖u k (y k) - v k (y k)‖ ≤
      2 * (2*ε/(A*(∫ s in (0 : ℝ)..1, coarseBump J n P s)*P)))
    (hacc₁ : ‖x q - Complex.exp (↑(2*ε) * Complex.I) • ψ‖ ≤ ε)
    (hacc₂ : ‖y q - Complex.exp (↑(-(2*ε)) * Complex.I) • ψ‖ ≤ ε) :
    A * (2 * (n : ℝ) + 1) / (32 * (2 * (n : ℝ)) ^ 2 * J) *
      Real.exp ((n : ℝ) * (n + 1) / J) ≤ q := by
  have hd : 1 ≤ 2*(n : ℝ) := by
    have hh : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm' : coarseBump J n P m = 1 := by simp [coarseBump, hmax, hP.ne']
  have harea := area_of_lipschitz_peak (coarse_bump_continuous J n P) hd hm hm'
    (fun x _ => div_nonneg (sq_nonneg _) hP.le) (coarse_bump_lipschitz hP hpeak)
  have hI := (show 0 < 1/(8*(2*(n : ℝ))^2) by positivity).trans_le harea
  have hlev := hpeak 1 (by norm_num)
  rw [(coarse_profile_witness hJ).2] at hlev
  apply uniform_grid_query_bound hJ hA hε hI hP harea hlev
  exact (commuting_output_separation hε hε' hψ hacc₁ hacc₂).trans
    (query_hybrid u v x y _ hx hy h0 hu hclose q)

end

end HamTExtension
