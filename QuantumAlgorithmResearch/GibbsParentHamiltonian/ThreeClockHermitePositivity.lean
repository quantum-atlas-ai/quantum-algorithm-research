import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeNodeGaussClock
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Push

/-! Signed Peano comparison for the three-node physical rule. The Hermite
quintic uses two values and slopes at ±r and the remaining value and slope at
zero. The extra evaluation point may lie outside the three nodes. -/

open Set Polynomial MeasureTheory
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

private theorem repeatedRolle {F : ℝ → ℝ} (hF : ContDiff ℝ 6 F)
    {a b c d e f : ℝ} (hab : a<b) (hbc : b<c) (hcd : c<d) (hde : d<e) (hef : e<f)
    (za : deriv F a=0) (zb : deriv F b=0) (zc : deriv F c=0)
    (zd : deriv F d=0) (ze : deriv F e=0) (zf : deriv F f=0) :
    ∃ y, iteratedDeriv 6 F y=0 := by
  have step (j : ℕ) (hj : j≤6) {x z : ℝ} (hxz : x<z)
      (hx : iteratedDeriv j F x=0) (hz : iteratedDeriv j F z=0) :
      ∃ y ∈ Ioo x z, iteratedDeriv (j+1) F y=0 := by
    rw [iteratedDeriv_succ]
    exact exists_deriv_eq_zero hxz (hF.continuous_iteratedDeriv j (by exact_mod_cast hj)).continuousOn
      (hx.trans hz.symm)
  rw [← iteratedDeriv_one] at za zb zc zd ze zf
  obtain ⟨p,⟨hap,hpb⟩,zp⟩ := step 1 (by norm_num) (by linarith : a < b) za zb
  obtain ⟨q,⟨hbq,hqc⟩,zq⟩ := step 1 (by norm_num) (by linarith : b < c) zb zc
  obtain ⟨r,⟨hcr,hrd⟩,zr⟩ := step 1 (by norm_num) (by linarith : c < d) zc zd
  obtain ⟨s,⟨hds,hse⟩,zs⟩ := step 1 (by norm_num) (by linarith : d < e) zd ze
  obtain ⟨t,⟨het,htf⟩,zt⟩ := step 1 (by norm_num) (by linarith : e < f) ze zf
  obtain ⟨u,⟨hpu,huq⟩,zu⟩ := step 2 (by norm_num) (by linarith : p < q) zp zq
  obtain ⟨v,⟨hqv,hvr⟩,zv⟩ := step 2 (by norm_num) (by linarith : q < r) zq zr
  obtain ⟨w,⟨hrw,hws⟩,zw⟩ := step 2 (by norm_num) (by linarith : r < s) zr zs
  obtain ⟨x,⟨hsx,hxt⟩,zx⟩ := step 2 (by norm_num) (by linarith : s < t) zs zt
  obtain ⟨j,⟨huj,hjv⟩,zj⟩ := step 3 (by norm_num) (by linarith : u < v) zu zv
  obtain ⟨k,⟨hvk,hkw⟩,zk⟩ := step 3 (by norm_num) (by linarith : v < w) zv zw
  obtain ⟨l,⟨hwl,hlx⟩,zl⟩ := step 3 (by norm_num) (by linarith : w < x) zw zx
  obtain ⟨m,⟨hjm,hmk⟩,zm⟩ := step 4 (by norm_num) (by linarith : j < k) zj zk
  obtain ⟨o,⟨hko,hol⟩,zo⟩ := step 4 (by norm_num) (by linarith : k < l) zk zl
  obtain ⟨y,⟨hmy,hyo⟩,zy⟩ := step 5 (by norm_num) (by linarith : m < o) zm zo
  exact ⟨y,zy⟩

private theorem threeDoubleRolle {F : ℝ → ℝ} (hF : ContDiff ℝ 6 F) {r u : ℝ}
    (hr : 0<r) (hm : u ≠ -r) (hz : u ≠ 0) (hp : u ≠ r)
    (zm : F (-r)=0) (z₀ : F 0=0) (zp : F r=0) (zu : F u=0)
    (dm : deriv F (-r)=0) (d₀ : deriv F 0=0) (dp : deriv F r=0) :
    ∃ y, iteratedDeriv 6 F y=0 := by
  have step {a b : ℝ} (h : a<b) (ha : F a=0) (hb : F b=0) :=
    exists_deriv_eq_zero h hF.continuous.continuousOn (ha.trans hb.symm)
  have hn := neg_lt_zero.mpr hr
  rcases lt_or_gt_of_ne hm with hl | hl
  · obtain ⟨p,⟨_,hpm⟩,z1⟩ := step hl zu zm
    obtain ⟨q,⟨hmq,hqz⟩,z2⟩ := step hn zm z₀
    obtain ⟨s,⟨hzs,hsr⟩,z3⟩ := step hr z₀ zp
    exact repeatedRolle hF hpm hmq hqz hzs hsr z1 dm z2 d₀ z3 dp
  rcases lt_or_gt_of_ne hz with hu | hu
  · obtain ⟨p,⟨hmp,hpu⟩,z1⟩ := step hl zm zu
    obtain ⟨q,⟨huq,hqz⟩,z2⟩ := step hu zu z₀
    obtain ⟨s,⟨hzs,hsr⟩,z3⟩ := step hr z₀ zp
    exact repeatedRolle hF hmp (hpu.trans huq) hqz hzs hsr dm z1 z2 d₀ z3 dp
  rcases lt_or_gt_of_ne hp with hu' | hu'
  · obtain ⟨p,⟨hmp,hpz⟩,z1⟩ := step hn zm z₀
    obtain ⟨q,⟨hzq,hqu⟩,z2⟩ := step hu z₀ zu
    obtain ⟨s,⟨hus,hsr⟩,z3⟩ := step hu' zu zp
    exact repeatedRolle hF hmp hpz hzq (hqu.trans hus) hsr dm z1 d₀ z2 z3 dp
  · obtain ⟨p,⟨hmp,hpz⟩,z1⟩ := step hn zm z₀
    obtain ⟨q,⟨hzq,hqr⟩,z2⟩ := step hr z₀ zp
    obtain ⟨s,⟨hrs,_⟩,z3⟩ := step hu' zp zu
    exact repeatedRolle hF hmp hpz hzq hqr hrs dm z1 d₀ z2 dp z3

private theorem polynomialJet (p : ℝ[X]) (k : ℕ) :
    iteratedDeriv k p.eval = (derivative^[k] p).eval := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply']
    funext x
    exact Polynomial.deriv _

/-- Quintic Hermite interpolant on the symmetric three-node stencil. -/
private theorem hermiteQuintic (f : ℝ → ℝ) {r : ℝ} (hr : 0<r) :
    ∃ p : ℝ[X], p.natDegree≤5 ∧ ∀ t : ℝ, t= -r ∨ t=0 ∨ t=r →
      p.eval t = f t ∧ deriv p.eval t = deriv f t := by
  let v := hermiteClockCoeffs f r
  let B : ℝ[X] := C v.1 + C v.2.1 * X + C v.2.2.1 * X^2 + C v.2.2.2 * X^3
  have hB : B.eval = hermiteClockCubic f r := by
    funext t; simp [B,v,hermiteClockCubic,clockCubic]
  let a := (f 0 - B.eval 0)/r^4
  let b := (deriv f 0 - deriv B.eval 0)/r^4
  let V : ℝ[X] := (X^2-C (r^2))^2 * (C a+C b*X)
  have hv (t : ℝ) : V.eval t = (t^2-r^2)^2 * (a+b*t) := by simp [V]
  have hd (t : ℝ) : deriv V.eval t = 4*t*(t^2-r^2)*(a+b*t)+(t^2-r^2)^2*b := by
    rw [show V.eval = _ from funext hv]
    simp (disch := fun_prop) [deriv_fun_mul,deriv_fun_add,deriv_fun_pow]; ring_nf; simp
  refine ⟨B+V,?_,?_⟩
  · dsimp only [B,V]; compute_degree
  · obtain ⟨hp,hm,hdp,hdm⟩ := hermiteClockCubic_spec f hr
    intro t ht
    have hsum : (B+V).eval = B.eval + V.eval := by funext x; simp
    rw [hsum,eval_add,deriv_add B.differentiableAt V.differentiableAt,hd,hv]
    rcases ht with rfl|rfl|rfl
    · simp [hB,hdm]
      exact (congrFun hB _).trans hm
    · dsimp only [a,b]; constructor <;> field_simp <;> ring
    · simp [hB,hdp]
      exact (congrFun hB _).trans hp

private theorem polySixth_zero {p : ℝ[X]} (hp : p.natDegree≤5) (y : ℝ) :
    iteratedDeriv 6 p.eval y = 0 := by
  rw [polynomialJet p,iterate_derivative_eq_zero (show p.natDegree < 6 by omega)]
  simp

private theorem Wsixth (r y : ℝ) :
    iteratedDeriv 6 (fun t : ℝ => t^2*(t^2-r^2)^2) y = 720 := by
  let p : ℝ[X] := C (r^4)*X^2 - C (2*r^2)*X^4
  have hp : p.natDegree≤5 := by dsimp only [p]; compute_degree; norm_num
  have he : (fun t : ℝ => t^2*(t^2-r^2)^2) = fun t => p.eval t+t^6 := by
    funext t; simp [p]; ring
  rw [he,iteratedDeriv_fun_add (show ContDiff ℝ 6 p.eval from (p.contDiff_aeval (𝕜:=ℝ) 6)).contDiffAt (by fun_prop),polySixth_zero hp,iteratedDeriv_pow]
  norm_num [Nat.descFactorial]

private theorem hermiteQuintic_le {f : ℝ → ℝ} (hf : ContDiff ℝ 6 f) {r : ℝ} (hr : 0<r)
    {p : ℝ[X]} (hd : p.natDegree≤5)
    (hm : ∀ t : ℝ, t = -r ∨ t=0 ∨ t=r → p.eval t = f t ∧ deriv p.eval t = deriv f t)
    (h6 : ∀ t, 0 ≤ iteratedDeriv 6 f t) (u : ℝ) : p.eval u ≤ f u := by
  by_cases hmu : u= -r ∨ u=0 ∨ u=r
  · exact (hm _ hmu).1.le
  push Not at hmu
  let W := fun t : ℝ => t^2*(t^2-r^2)^2
  have hw : 0<W u := by
    dsimp only [W]; rw [sq_sub_sq]
    exact mul_pos (sq_pos_of_ne_zero hmu.2.1) (sq_pos_of_ne_zero
      (mul_ne_zero (by intro h; apply hmu.1; linarith) (sub_ne_zero.mpr hmu.2.2)))
  let l := (f u-p.eval u)/W u
  let F := fun t => (f t-p.eval t)-l*W t
  have hc : ContDiff ℝ 6 p.eval := p.contDiff_aeval (𝕜:=ℝ) 6
  have hwc : ContDiff ℝ 6 W := by dsimp only [W]; fun_prop
  have hFc : ContDiff ℝ 6 F := (hf.sub hc).sub (contDiff_const.mul hwc)
  have hdW (x : ℝ) : deriv W x = 2*x*(x^2-r^2)^2 + x^2*(4*x*(x^2-r^2)) := by
    dsimp only [W]; simp (disch := fun_prop) [deriv_fun_mul,deriv_fun_pow]; ring_nf; simp
  have hnodes (t) (ht : t= -r ∨ t=0 ∨ t=r) : F t=0 ∧ deriv F t=0 := by
    obtain ⟨hv,hdt⟩ := hm t ht
    have hz : W t=0 ∧ deriv W t=0 := by
      rw [hdW]; dsimp only [W]; rcases ht with rfl|rfl|rfl <;> constructor <;> ring
    dsimp only [F]
    rw [deriv_fun_sub ((hf.sub hc).differentiable (by norm_num) t)
      ((contDiff_const.mul hwc).differentiable (by norm_num) t),
      deriv_fun_sub (hf.differentiable (by norm_num) t) p.differentiableAt,
      deriv_const_mul l (hwc.differentiable (by norm_num) t),hdt,hv,hz.1,hz.2]; simp
  have ha := hnodes (-r) (Or.inl rfl)
  have hb := hnodes 0 (Or.inr (Or.inl rfl))
  have hc' := hnodes r (Or.inr (Or.inr rfl))
  have hu : F u=0 := by dsimp only [F,l]; rw [div_mul_cancel₀ _ hw.ne',sub_self]
  obtain ⟨y,hy⟩ := threeDoubleRolle hFc hr hmu.1 hmu.2.1 hmu.2.2 ha.1 hb.1 hc'.1 hu ha.2 hb.2 hc'.2
  dsimp only [F] at hy
  rw [iteratedDeriv_fun_sub (hf.sub hc).contDiffAt (contDiff_const.mul hwc).contDiffAt,
    iteratedDeriv_fun_sub hf.contDiffAt hc.contDiffAt,iteratedDeriv_const_mul_field,
    polySixth_zero hd,show iteratedDeriv 6 W y = 720 from Wsixth r y] at hy
  have hl : 0 ≤ l := by linarith [h6 y]
  have hm' := mul_nonneg hl hw.le
  change 0 ≤ (f u - p.eval u)/W u * W u at hm'
  rwa [div_mul_cancel₀ _ hw.ne',sub_nonneg] at hm'

noncomputable def threeGaussDefect (f : ℝ → ℝ) : ℝ :=
  (∫ u,f u ∂physicalConvolvedTimeLaw 1) - threeGaussRule f

/-- Positivity of the signed sixth-order quadrature error, without compact support. -/
theorem threeGaussDefect_nonnegative {f : ℝ → ℝ} (hf : ContDiff ℝ 6 f)
    (hfi : Integrable f (physicalConvolvedTimeLaw 1)) (h6 : ∀ u, 0 ≤ iteratedDeriv 6 f u) :
    0 ≤ threeGaussDefect f := by
  obtain ⟨p,hd,hm⟩ := hermiteQuintic f threeGaussRadius_pos
  have hi : Integrable p.eval (physicalConvolvedTimeLaw 1) := by
    have hrep : p.eval = fun u => ∑ i ∈ Finset.range 6,p.coeff i*u^i := by
      funext u; conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (n:=6) (by omega)]
      simp [eval_finsetSum]
    rw [hrep]
    exact integrable_finsetSum _ fun i _ => (varianceClock_unit_pow_integrable i).const_mul _
  have hQ : threeGaussRule f=threeGaussRule p.eval := by
    dsimp only [threeGaussRule]
    rw [(hm _ (Or.inl rfl)).1,(hm _ (Or.inr (Or.inl rfl))).1,(hm _ (Or.inr (Or.inr rfl))).1]
  unfold threeGaussDefect
  rw [hQ,threeGaussRule_polynomial p hd]
  exact sub_nonneg.mpr (integral_mono hi hfi (hermiteQuintic_le hf threeGaussRadius_pos hd hm h6))


/-- Domination of sixth derivatives transfers to the signed quadrature defect. -/
theorem threeGaussDefect_abs_le_majorant {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 6 f) (hg : ContDiff ℝ 6 g)
    (hfi : Integrable f (physicalConvolvedTimeLaw 1)) (hgi : Integrable g (physicalConvolvedTimeLaw 1))
    (h6 : ∀ u, |iteratedDeriv 6 f u| ≤ iteratedDeriv 6 g u) :
    |threeGaussDefect f| ≤ threeGaussDefect g := by
  have hp : 0 ≤ threeGaussDefect (fun u => g u+f u) := by
    apply threeGaussDefect_nonnegative (hg.add hf) (hgi.add hfi)
    intro u; rw [iteratedDeriv_fun_add hg.contDiffAt hf.contDiffAt]
    linarith [(abs_le.mp (h6 u)).1]
  have hm : 0 ≤ threeGaussDefect (fun u => g u-f u) := by
    apply threeGaussDefect_nonnegative (hg.sub hf) (hgi.sub hfi)
    intro u; rw [iteratedDeriv_fun_sub hg.contDiffAt hf.contDiffAt]
    linarith [(abs_le.mp (h6 u)).2]
  rw [abs_le]
  simp only [threeGaussDefect,threeGaussRule,integral_add hgi hfi,integral_sub hgi hfi] at hp hm ⊢
  constructor <;> linarith

#print axioms threeGaussDefect_abs_le_majorant
end QuantumAlgorithmResearch.GibbsParentHamiltonian
