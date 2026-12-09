module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Cubic Hermite interpolation on two symmetric nodes, including extrapolation.
The fourth derivative in the exact Rolle remainder is evaluated in the convex
hull of the two nodes and the evaluation point. -/
open Set
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

private theorem triple_rolle {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ha : deriv f a = 0) (hb : deriv f b = 0) (hc : deriv f c = 0) (hd : deriv f d = 0) :
    ∃ y ∈ Ioo a d, iteratedDeriv 4 f y = 0 := by
  have hcont (n : ℕ) (hn : n ≤ 4) : Continuous (iteratedDeriv n f) :=
    hf.continuous_iteratedDeriv n (by exact_mod_cast hn)
  have hstep (n : ℕ) (hn : n ≤ 4) {u v : ℝ} (huv : u < v)
      (hu : iteratedDeriv n f u = 0) (hv : iteratedDeriv n f v = 0) :
      ∃ s ∈ Ioo u v, iteratedDeriv (n+1) f s = 0 := by
    rw [iteratedDeriv_succ]
    exact exists_deriv_eq_zero huv (hcont n hn).continuousOn (hu.trans hv.symm)
  obtain ⟨p,⟨hap,hpb⟩,hp⟩ := hstep 1 (by norm_num) hab
    (by simpa only [iteratedDeriv_one] using ha) (by simpa only [iteratedDeriv_one] using hb)
  obtain ⟨q,⟨hbq,hqc⟩,hq⟩ := hstep 1 (by norm_num) hbc
    (by simpa only [iteratedDeriv_one] using hb) (by simpa only [iteratedDeriv_one] using hc)
  obtain ⟨r,⟨hcr,hrd⟩,hr⟩ := hstep 1 (by norm_num) hcd
    (by simpa only [iteratedDeriv_one] using hc) (by simpa only [iteratedDeriv_one] using hd)
  obtain ⟨s,⟨hps,hsq⟩,hs⟩ := hstep 2 (by norm_num) (hpb.trans hbq) hp hq
  obtain ⟨t,⟨hqt,htr⟩,ht⟩ := hstep 2 (by norm_num) (hqc.trans hcr) hq hr
  obtain ⟨y,⟨hsy,hyt⟩,hy⟩ := hstep 3 (by norm_num) (hsq.trans hqt) hs ht
  exact ⟨y,⟨by linarith,by linarith⟩,hy⟩

private theorem doubled_rolle {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {a b u : ℝ}
    (hab : a < b) (hua : u ≠ a) (hub : u ≠ b)
    (ha : f a = 0) (hb : f b = 0) (hu : f u = 0)
    (hda : deriv f a = 0) (hdb : deriv f b = 0) :
    ∃ y ∈ Icc (min a u) (max b u), iteratedDeriv 4 f y = 0 := by
  have step {x y : ℝ} (hxy : x<y) (hx : f x=0) (hy : f y=0) :=
    exists_deriv_eq_zero hxy hf.continuous.continuousOn (hx.trans hy.symm)
  rcases lt_or_gt_of_ne hua with hl | hl
  · obtain ⟨p,⟨hup,hpa⟩,hp⟩ := step hl hu ha
    obtain ⟨q,⟨haq,hqb⟩,hq⟩ := step hab ha hb
    obtain ⟨y,⟨hpy,hyb⟩,hy⟩ := triple_rolle hf hpa haq hqb hp hda hq hdb
    exact ⟨y,⟨(min_le_right _ _).trans (hup.trans hpy).le, hyb.le.trans (le_max_left _ _)⟩,hy⟩
  · rcases lt_or_gt_of_ne hub with hr | hr
    · obtain ⟨p,⟨hap,hpu⟩,hp⟩ := step hl ha hu
      obtain ⟨q,⟨huq,hqb⟩,hq⟩ := step hr hu hb
      obtain ⟨y,⟨hay,hyb⟩,hy⟩ := triple_rolle hf hap (hpu.trans huq) hqb hda hp hq hdb
      exact ⟨y,⟨(min_le_left _ _).trans hay.le,hyb.le.trans (le_max_left _ _)⟩,hy⟩
    · obtain ⟨p,⟨hap,hpb⟩,hp⟩ := step hab ha hb
      obtain ⟨q,⟨hbq,hqu⟩,hq⟩ := step hr hb hu
      obtain ⟨y,⟨hay,hyq⟩,hy⟩ := triple_rolle hf hap hpb hbq hda hp hdb hq
      exact ⟨y,⟨(min_le_left _ _).trans hay.le,(hyq.trans hqu).le.trans (le_max_right _ _)⟩,hy⟩

/-- Scalar cubic, in the coefficient order used by the variance clock moments. -/
def clockCubic (a b c d x : ℝ) := a+b*x+c*x^2+d*x^3

private theorem dquartic (a b c d e x : ℝ) :
    deriv (fun s : ℝ => a+b*s+c*s^2+d*s^3+e*s^4) x =
      b+2*c*x+3*d*x^2+4*e*x^3 := by
  simp (disch := fun_prop) [deriv_fun_add,deriv_fun_pow]
  ring

private theorem d4quartic (a b c d e x : ℝ) :
    iteratedDeriv 4 (fun s : ℝ => a+b*s+c*s^2+d*s^3+e*s^4) x = 24*e := by
  have hb : iteratedDeriv 4 (HMul.hMul b) x = 0 := by
    change iteratedDeriv 4 (fun s : ℝ => b * id s) x = 0
    rw [iteratedDeriv_const_mul_field,iteratedDeriv_id]; norm_num
  simp (disch := fun_prop) only [iteratedDeriv_fun_add,iteratedDeriv_const_mul_field,
    hb,iteratedDeriv_const,iteratedDeriv_pow]
  norm_num [Nat.descFactorial]
  ring

/-- Coefficients determined by the two values and two first derivatives. -/
noncomputable def hermiteClockCoeffs (f : ℝ → ℝ) (r : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let v := (f r+f (-r))/2
  let o := (f r-f (-r))/(2*r)
  let c := (deriv f r-deriv f (-r))/(4*r)
  let d := ((deriv f r+deriv f (-r))/2-o)/(2*r^2)
  (v-c*r^2,o-d*r^2,c,d)

noncomputable def hermiteClockCubic (f : ℝ → ℝ) (r : ℝ) : ℝ → ℝ :=
  let p := hermiteClockCoeffs f r
  clockCubic p.1 p.2.1 p.2.2.1 p.2.2.2

theorem hermiteClockCubic_spec (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    hermiteClockCubic f r r = f r ∧ hermiteClockCubic f r (-r) = f (-r) ∧
    deriv (hermiteClockCubic f r) r = deriv f r ∧ deriv (hermiteClockCubic f r) (-r) = deriv f (-r) := by
  have dc (a b c d x : ℝ) : deriv (clockCubic a b c d) x = b+2*c*x+3*d*x^2 := by
    change deriv (fun s => a+b*s+c*s^2+d*s^3) x = _
    simpa only [mul_zero,zero_mul,add_zero] using dquartic a b c d 0 x
  simp only [hermiteClockCubic, dc, hermiteClockCoeffs, clockCubic]
  constructor
  · field_simp; ring
  constructor
  · field_simp; ring
  constructor <;> field_simp <;> ring


/-- Exact order-four error for the cubic matching values and slopes at ±r,
also for u outside the interpolation interval. -/
theorem hermiteClockCubic_remainder {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    {r : ℝ} (hr : 0 < r) (u : ℝ) :
    ∃ y ∈ Icc (min (-r) u) (max r u),
      f u - hermiteClockCubic f r u = iteratedDeriv 4 f y / 24 * (u^2-r^2)^2 := by
  obtain ⟨hp,hm,hdp,hdm⟩ := hermiteClockCubic_spec f hr
  have hrin : r ∈ Icc (min (-r) u) (max r u) := ⟨(min_le_left _ _).trans (by linarith),le_max_left _ _⟩
  by_cases hua : u = -r
  · refine ⟨r,hrin,?_⟩
    rw [hua,hm,neg_sq]; ring
  by_cases hub : u = r
  · refine ⟨r,hrin,?_⟩
    rw [hub,hp]; ring
  let p := hermiteClockCoeffs f r
  let a := p.1
  let b := p.2.1
  let c := p.2.2.1
  let d := p.2.2.2
  let l := (f u - hermiteClockCubic f r u)/(u^2-r^2)^2
  let q := fun s => (a+l*r^4)+b*s+(c-2*l*r^2)*s^2+d*s^3+l*s^4
  let h := fun s => f s - q s
  have hne : (u^2-r^2)^2 ≠ 0 := by
    rw [sq_sub_sq]
    exact pow_ne_zero _ (mul_ne_zero (by intro h; apply hua; linarith) (sub_ne_zero.mpr hub))
  have hl : l*(u^2-r^2)^2 = f u-hermiteClockCubic f r u := div_mul_cancel₀ _ hne
  have hq (s) : q s = hermiteClockCubic f r s + l*(s^2-r^2)^2 := by
    change _ = clockCubic a b c d s + _
    dsimp [q,clockCubic]; ring
  have qcont : ContDiff ℝ 4 q := by dsimp only [q]; fun_prop
  have hh : ContDiff ℝ 4 h := hf.sub qcont
  have hzeroP : h r = 0 := by dsimp only [h]; rw [hq,hp]; ring
  have hzeroM : h (-r) = 0 := by dsimp only [h]; rw [hq,hm,neg_sq]; ring
  have hzeroU : h u = 0 := by dsimp only [h]; rw [hq,hl]; ring
  have hpd (s) : deriv (hermiteClockCubic f r) s = b+2*c*s+3*d*s^2 := by
    change deriv (fun v => a+b*v+c*v^2+d*v^3) s = _
    simpa only [zero_mul,mul_zero,add_zero] using dquartic a b c d 0 s
  have hder (s) : deriv h s = deriv f s -
      (deriv (hermiteClockCubic f r) s + 4*l*s*(s^2-r^2)) := by
    rw [hpd]
    dsimp only [h]
    rw [deriv_fun_sub (hf.differentiable (by norm_num) s) (qcont.differentiable (by norm_num) s)]
    rw [show deriv q s = _ from dquartic (a+l*r^4) b (c-2*l*r^2) d l s]
    ring
  have hdM : deriv h (-r) = 0 := by rw [hder,hdm,neg_sq]; ring
  have hdP : deriv h r = 0 := by rw [hder,hdp]; ring
  obtain ⟨y,hy,hy4⟩ := doubled_rolle hh (by linarith : -r<r) hua hub hzeroM hzeroP hzeroU hdM hdP
  have qfour : iteratedDeriv 4 q y = 24*l := d4quartic _ _ _ _ _ _
  change iteratedDeriv 4 (fun s => f s - q s) y = 0 at hy4
  rw [iteratedDeriv_fun_sub hf.contDiffAt qcont.contDiffAt,qfour] at hy4
  refine ⟨y,hy,?_⟩
  rw [← hl]
  linear_combination -(u^2-r^2)^2/24*hy4

/-- Pointwise form with only a local bound along the convex hull. -/
theorem hermiteClockCubic_error_le {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {r : ℝ}
    (hr : 0 < r) (u C : ℝ) (hC : ∀ y ∈ Icc (min (-r) u) (max r u),
      |iteratedDeriv 4 f y| ≤ C) :
    |f u - hermiteClockCubic f r u| ≤ C/24 * (u^2-r^2)^2 := by
  obtain ⟨y,hy,he⟩ := hermiteClockCubic_remainder hf hr u
  rw [he,abs_mul,abs_div,abs_of_nonneg (sq_nonneg (u^2-r^2)),abs_of_pos (by norm_num : (0:ℝ)<24)]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hC y hy) (by norm_num)) (sq_nonneg _)


/-- No other cubic has all four prescribed values and slopes. -/
theorem hermiteClockCubic_unique (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (a b c d : ℝ)
    (hp : clockCubic a b c d r = f r) (hm : clockCubic a b c d (-r) = f (-r))
    (hdp : deriv (clockCubic a b c d) r = deriv f r)
    (hdm : deriv (clockCubic a b c d) (-r) = deriv f (-r)) :
    hermiteClockCoeffs f r = (a,b,c,d) := by
  have dc (x : ℝ) : deriv (clockCubic a b c d) x = b+2*c*x+3*d*x^2 := by
    change deriv (fun s => a+b*s+c*s^2+d*s^3) x = _
    simpa only [mul_zero,zero_mul,add_zero] using dquartic a b c d 0 x
  simp only [hermiteClockCoeffs,← hp,← hm,← hdp,← hdm,dc,clockCubic,Prod.mk.injEq]
  constructor
  · field_simp; ring
  constructor
  · field_simp; ring
  constructor <;> field_simp <;> ring

#print axioms hermiteClockCubic_remainder
end QuantumAlgorithmResearch.GibbsParentHamiltonian
