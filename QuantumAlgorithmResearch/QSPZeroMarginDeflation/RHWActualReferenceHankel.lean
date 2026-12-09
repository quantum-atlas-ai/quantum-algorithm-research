import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWActualReferenceConvolution
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWHankelRealification
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Metric
open scoped ComplexConjugate BigOperators Matrix
theorem rhw_actual_ratio_weighted_continuous (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ)
    (hR : strictRatioOuterSpec β R) (n : ℤ) :
    ContinuousOn (fun z => z^n*strictRatioLaurentFunction d β R z) (Metric.sphere (0:ℂ) 1) := by
  let Q := rhwSuffixReferenceFactor β R
  let P := generalFloorInput β
  let g := fun z : ℂ => z^n*(z^(-(d:ℤ))*P.eval z/conj (Q.eval z))
  have hc : ContinuousOn g (Metric.sphere (0:ℂ) 1) := by
    intro z hz
    have hz1 : ‖z‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
    have hz0 : z≠0 := norm_ne_zero_iff.mp (by rw [hz1]; norm_num)
    have hqn : Q.eval z≠0 := rhw_reference_original_reference_disk_nonzero β R hR z hz1.le
    have hqcn : conj (Q.eval z)≠0 := by
      intro he
      apply hqn
      have hh := congrArg (starRingEnd ℂ) he
      simpa only [Complex.conj_conj,map_zero] using hh
    apply ContinuousAt.continuousWithinAt
    exact (continuousAt_zpow₀ z n (Or.inl hz0)).mul
      (((continuousAt_zpow₀ z (-(d:ℤ)) (Or.inl hz0)).mul P.continuous.continuousAt).div
        (Complex.continuous_conj.continuousAt.comp Q.continuous.continuousAt) hqcn)
  have hf : ContinuousOn (fun z => z^n*strictRatioLaurentFunction d β R z) (Metric.sphere (0:ℂ) 1) := by
    apply hc.congr
    intro z hz
    have hz1 : ‖z‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
    have hh := congrArg (starRingEnd ℂ) (rhw_reference_actual_laurent_ratio_conjugate d β R z hz1)
    have he : strictRatioLaurentFunction d β R z=z^(-(d:ℤ))*P.eval z/conj (Q.eval z) := by
      simpa only [Complex.conj_conj,map_div₀,map_mul,map_pow,←Complex.inv_eq_conj hz1,
        inv_pow,zpow_neg,zpow_natCast] using hh
    change z^n*strictRatioLaurentFunction d β R z=z^n*(z^(-(d:ℤ))*P.eval z/conj (Q.eval z))
    rw [he]
  exact hf


theorem rhw_actual_circle_zpow_continuous (n : ℤ) :
    ContinuousOn (fun z : ℂ => z^n) (Metric.sphere (0:ℂ) 1) := by
  intro z hz
  have hz1 : ‖z‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
  have hz0 : z≠0 := norm_ne_zero_iff.mp (by rw [hz1]; norm_num)
  exact (continuousAt_zpow₀ z n (Or.inl hz0)).continuousWithinAt

theorem rhw_actual_poly_conjugate_mean (A : Polynomial ℂ) (N m : ℕ) (hA : A.natDegree≤N) (hm : m≤N) :
    Real.circleAverage (fun z => z^m*conj (A.eval z)) 0 1=conj (A.coeff m) := by
  have hh := congrArg (starRingEnd ℂ) (rhw_reference_actual_polynomial_coefficient_circle_mean A N m hA hm)
  rw [←rhw_gauge_average_conj] at hh
  calc
    _ = Real.circleAverage (fun z => conj (z^(-(m:ℤ))*A.eval z)) 0 1 := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      have hz1 : ‖z‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right,abs_one] using hz
      change z^m*conj (A.eval z)=conj (z^(-(m:ℤ))*A.eval z)
      rw [map_mul,zpow_neg,zpow_natCast,map_inv₀,map_pow,←Complex.inv_eq_conj hz1,inv_pow,inv_inv]
    _ = _ := hh

theorem rhw_actual_circle_mean_const_mul (a : ℂ) (g : ℂ → ℂ) :
    Real.circleAverage (fun z => a*g z) 0 1=a*Real.circleAverage g 0 1 := by
  simpa only [smul_eq_mul] using (Real.circleAverage_fun_smul (a:=a) (f:=g) (c:=0) (R:=1))

theorem rhw_actual_first_complex_row (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ)
    (hp : ∀ j : Fin (2*d+1), (β j).re=0)
    (hs : ∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖<1)
    (hR : strictRatioOuterSpec β R) (k : ℕ) (hk : k≤d) (i : ℕ) (hi : i≤d-k) :
    let S := rhwSuffixReferenceTail d k β R
    let α := rhwSuffixReferenceScale d k β R
    (α:ℂ)*conj (S.1.coeff i)+∑ j∈Finset.range (d-k+1),
      ((α:ℂ)*S.2.coeff j)*conj (strictRatioLaurentFourier d β R ((i+k+j:ℕ):ℤ))=
      if i=0 then 1 else 0 := by
  let S := rhwSuffixReferenceTail d k β R
  let α := rhwSuffixReferenceScale d k β R
  let f := strictRatioLaurentFunction d β R
  let F := fun z : ℂ => (α:ℂ)*(z^i*conj (S.1.eval z))
  let G := fun z : ℂ => (α:ℂ)*(z^(i+k)*conj (f z)*S.2.eval z)
  have hd := rhw_actual_suffix_support_certificate d β R hp hs hR k hk
  have hA : S.1.natDegree≤d-k := hd.2.1
  have hB : S.2.natDegree≤d-k := hd.2.2.1
  have hfc : ContinuousOn f (Metric.sphere (0:ℂ) 1) := by
    simpa only [zpow_zero,one_mul] using rhw_actual_ratio_weighted_continuous d β R hR 0
  have hF : CircleIntegrable F 0 1 := by
    have hc : ContinuousOn F (Metric.sphere (0:ℂ) 1) :=
      continuousOn_const.mul ((continuous_id.pow i).continuousOn.mul
        (Complex.continuous_conj.comp_continuousOn S.1.continuous.continuousOn))
    exact hc.circleIntegrable (by norm_num)
  have hG : CircleIntegrable G 0 1 := by
    have hc : ContinuousOn G (Metric.sphere (0:ℂ) 1) :=
      continuousOn_const.mul (((continuous_id.pow (i+k)).continuousOn.mul
        (Complex.continuous_conj.comp_continuousOn hfc)).mul S.2.continuous.continuousOn)
    exact hc.circleIntegrable (by norm_num)
  have hconv : Real.circleAverage (fun z => z^(i+k)*conj (f z)*S.2.eval z) 0 1=
      ∑ j∈Finset.range (d-k+1), S.2.coeff j*conj (strictRatioLaurentFourier d β R ((i+k+j:ℕ):ℤ)) := by
    have h := rhw_reference_actual_true_ratio_star_polynomial_convolution
      d β R hR S.2 (d-k) hB ((i+k:ℕ):ℤ)
    simp only [zpow_natCast] at h
    simpa only [f,Nat.cast_add] using h
  have he : Real.circleAverage (fun z => z^i*((α:ℂ)*conj (S.1.eval z)+conj (f z)*
        ((α:ℂ)*z^k*S.2.eval z))) 0 1=
      (α:ℂ)*conj (S.1.coeff i)+∑ j∈Finset.range (d-k+1),
        ((α:ℂ)*S.2.coeff j)*conj (strictRatioLaurentFourier d β R ((i+k+j:ℕ):ℤ)) := by
    calc
      _ = Real.circleAverage (fun z => F z+G z) 0 1 := by
        apply Real.circleAverage_congr_sphere
        intro z _
        change z^i*((α:ℂ)*conj (S.1.eval z)+conj (f z)*((α:ℂ)*z^k*S.2.eval z))=F z+G z
        simp only [F,G,pow_add]
        ring
      _ = Real.circleAverage F 0 1+Real.circleAverage G 0 1 := Real.circleAverage_fun_add hF hG
      _ = (α:ℂ)*Real.circleAverage (fun z => z^i*conj (S.1.eval z)) 0 1+
          (α:ℂ)*Real.circleAverage (fun z => z^(i+k)*conj (f z)*S.2.eval z) 0 1 := by
        change Real.circleAverage (fun z => (α:ℂ)*(z^i*conj (S.1.eval z))) 0 1+
          Real.circleAverage (fun z => (α:ℂ)*(z^(i+k)*conj (f z)*S.2.eval z)) 0 1=_
        rw [rhw_actual_circle_mean_const_mul,rhw_actual_circle_mean_const_mul]
      _ = _ := by
        rw [rhw_actual_poly_conjugate_mean S.1 (d-k) i hA hi,hconv,Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        ring
  exact he.symm.trans (rhw_reference_actual_first_projection_mean d β R hR k hk i)

theorem rhw_actual_second_complex_row (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ)
    (hp : ∀ j : Fin (2*d+1), (β j).re=0)
    (hs : ∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖<1)
    (hR : strictRatioOuterSpec β R) (k : ℕ) (hk : k≤d) (i : ℕ) (hi : i≤d-k) :
    let S := rhwSuffixReferenceTail d k β R
    let α := rhwSuffixReferenceScale d k β R
    (∑ j∈Finset.range (d-k+1), ((α:ℂ)*conj (S.1.coeff j))*
      strictRatioLaurentFourier d β R ((k+i+j:ℕ):ℤ))-(α:ℂ)*S.2.coeff i=0 := by
  let S := rhwSuffixReferenceTail d k β R
  let α := rhwSuffixReferenceScale d k β R
  let f := strictRatioLaurentFunction d β R
  let F := fun z : ℂ => (α:ℂ)*(z^(-((k+i:ℕ):ℤ))*f z*conj (S.1.eval z))
  let G := fun z : ℂ => (α:ℂ)*(z^(-(i:ℤ))*S.2.eval z)
  have hd := rhw_actual_suffix_support_certificate d β R hp hs hR k hk
  have hA : S.1.natDegree≤d-k := hd.2.1
  have hB : S.2.natDegree≤d-k := hd.2.2.1
  have hF : CircleIntegrable F 0 1 := by
    have hc : ContinuousOn F (Metric.sphere (0:ℂ) 1) :=
      continuousOn_const.mul ((rhw_actual_ratio_weighted_continuous d β R hR (-((k+i:ℕ):ℤ))).mul
        (Complex.continuous_conj.comp_continuousOn S.1.continuous.continuousOn))
    exact hc.circleIntegrable (by norm_num)
  have hG : CircleIntegrable G 0 1 := by
    have hc : ContinuousOn G (Metric.sphere (0:ℂ) 1) :=
      continuousOn_const.mul ((rhw_actual_circle_zpow_continuous (-(i:ℤ))).mul S.2.continuous.continuousOn)
    exact hc.circleIntegrable (by norm_num)
  have hconv : Real.circleAverage (fun z => z^(-((k+i:ℕ):ℤ))*f z*conj (S.1.eval z)) 0 1=
      ∑ j∈Finset.range (d-k+1), conj (S.1.coeff j)*strictRatioLaurentFourier d β R ((k+i+j:ℕ):ℤ) := by
    simpa only [Nat.cast_add] using
      rhw_reference_actual_true_ratio_conjugate_polynomial_convolution d β R hR S.1 (d-k) hA ((k+i:ℕ):ℤ)
  have he : Real.circleAverage (fun z => z^(-((k+i:ℕ):ℤ))*(f z*
        ((α:ℂ)*conj (S.1.eval z))-(α:ℂ)*z^k*S.2.eval z)) 0 1=
      (∑ j∈Finset.range (d-k+1), ((α:ℂ)*conj (S.1.coeff j))*
        strictRatioLaurentFourier d β R ((k+i+j:ℕ):ℤ))-(α:ℂ)*S.2.coeff i := by
    calc
      _ = Real.circleAverage (fun z => F z-G z) 0 1 := by
        apply Real.circleAverage_congr_sphere
        intro z hz
        have hz1 : ‖z‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right,abs_one] using hz
        have hz0 : z≠0 := norm_ne_zero_iff.mp (by rw [hz1]; norm_num)
        have hc : z^(-((k+i:ℕ):ℤ))*z^k=z^(-(i:ℤ)) := by
          change z^(-((k+i:ℕ):ℤ))*z^(k:ℤ)=z^(-(i:ℤ))
          rw [←zpow_add₀ hz0]
          congr 1
          push_cast
          ring
        change z^(-((k+i:ℕ):ℤ))*(f z*((α:ℂ)*conj (S.1.eval z))-(α:ℂ)*z^k*S.2.eval z)=F z-G z
        calc
          _ = F z-(α:ℂ)*((z^(-((k+i:ℕ):ℤ))*z^k)*S.2.eval z) := by dsimp only [F]; ring
          _ = _ := by rw [hc]
      _ = Real.circleAverage F 0 1-Real.circleAverage G 0 1 := Real.circleAverage_fun_sub hF hG
      _ = (α:ℂ)*Real.circleAverage (fun z => z^(-((k+i:ℕ):ℤ))*f z*conj (S.1.eval z)) 0 1-
          (α:ℂ)*Real.circleAverage (fun z => z^(-(i:ℤ))*S.2.eval z) 0 1 := by
        change Real.circleAverage (fun z => (α:ℂ)*(z^(-((k+i:ℕ):ℤ))*f z*conj (S.1.eval z))) 0 1-
          Real.circleAverage (fun z => (α:ℂ)*(z^(-(i:ℤ))*S.2.eval z)) 0 1=_
        rw [rhw_actual_circle_mean_const_mul,rhw_actual_circle_mean_const_mul]
      _ = _ := by
        rw [hconv,rhw_reference_actual_polynomial_coefficient_circle_mean S.2 (d-k) i hB hi,Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        ring
  exact he.symm.trans (rhw_reference_actual_second_projection_mean d β R hR k hk (k+i) (by omega))

theorem rhw_actual_true_hankel_entry (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ)
    (hp : ∀ j : Fin (2*d+1), (β j).re=0)
    (hs : ∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖<1)
    (hR : strictRatioOuterSpec β R) (k : ℕ) (i j : Fin (d-k+1)) :
    strictRatioLaurentFourier d β R ((i.val+k+j.val:ℕ):ℤ)=
      Complex.I*(rhwHankelMatrix d k (rhwCanonicalGaugeCoefficients d β R) i j:ℂ) := by
  have he : i.val+k+j.val=i.val+j.val+k := by omega
  rw [he]
  by_cases hn : i.val+j.val+k≤d
  · simpa only [rhwHankelMatrix,dif_pos hn] using
      (rhw_true_laurent_reference_certificate d β R hp hs hR).1 ⟨i.val+j.val+k,by omega⟩ |>.2
  · rw [rhw_actual_reference_support_certificate d β R hR (i.val+j.val+k) (by omega)]
    simp only [rhwHankelMatrix,dif_neg hn,Complex.ofReal_zero,mul_zero]

theorem rhw_actual_real_hankel_rows (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ)
    (hp : ∀ j : Fin (2*d+1), (β j).re=0)
    (hs : ∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖<1)
    (hR : strictRatioOuterSpec β R) (k : ℕ) (hk : k≤d) (i : Fin (d-k+1)) :
    let a := rhwSuffixReferenceA d k β R
    let b := rhwSuffixReferenceB d k β R
    let H := rhwHankelMatrix d k (rhwCanonicalGaugeCoefficients d β R)
    a i+(H *ᵥ b) i=(if i.val=0 then 1 else 0) ∧ b i-(H *ᵥ a) i=0 := by
  let a := rhwSuffixReferenceA d k β R
  let b := rhwSuffixReferenceB d k β R
  let H := rhwHankelMatrix d k (rhwCanonicalGaugeCoefficients d β R)
  let S := rhwSuffixReferenceTail d k β R
  let α := rhwSuffixReferenceScale d k β R
  have hn := rhw_actual_suffix_normalization_certificate d β R hp hs hR k hk
  have hcoords : ∀ j : Fin (d-k+1), (α:ℂ)*conj (S.1.coeff j.val)=(a j:ℂ) ∧
      (α:ℂ)*S.2.coeff j.val=Complex.I*(b j:ℂ) := hn.2.2.2.2.2.2.2
  have hr1 := rhw_actual_first_complex_row d β R hp hs hR k hk i.val (by have := i.isLt; omega)
  have hr2 := rhw_actual_second_complex_row d β R hp hs hR k hk i.val (by have := i.isLt; omega)
  change (α:ℂ)*conj (S.1.coeff i.val)+(∑ j∈Finset.range (d-k+1), ((α:ℂ)*S.2.coeff j)*
    conj (strictRatioLaurentFourier d β R ((i.val+k+j:ℕ):ℤ)))=_ at hr1
  change (∑ j∈Finset.range (d-k+1), ((α:ℂ)*conj (S.1.coeff j))*
    strictRatioLaurentFourier d β R ((k+i.val+j:ℕ):ℤ))-(α:ℂ)*S.2.coeff i.val=0 at hr2
  rw [←Fin.sum_univ_eq_sum_range] at hr1 hr2
  change (α:ℂ)*conj (S.1.coeff i.val)+(∑ j : Fin (d-k+1), ((α:ℂ)*S.2.coeff j.val)*
    conj (strictRatioLaurentFourier d β R ((i.val+k+j.val:ℕ):ℤ)))=_ at hr1
  change (∑ j : Fin (d-k+1), ((α:ℂ)*conj (S.1.coeff j.val))*
    strictRatioLaurentFourier d β R ((k+i.val+j.val:ℕ):ℤ))-(α:ℂ)*S.2.coeff i.val=0 at hr2
  have ht1 (j : Fin (d-k+1)) : ((α:ℂ)*S.2.coeff j.val)*
      conj (strictRatioLaurentFourier d β R ((i.val+k+j.val:ℕ):ℤ))=((H i j*b j:ℝ):ℂ) := by
    rw [(hcoords j).2,rhw_actual_true_hankel_entry d β R hp hs hR k i j]
    simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
    calc
      _ = -(Complex.I*Complex.I)*((H i j:ℂ)*(b j:ℂ)) := by ring
      _ = _ := by simp
  have ht2 (j : Fin (d-k+1)) : ((α:ℂ)*conj (S.1.coeff j.val))*
      strictRatioLaurentFourier d β R ((k+i.val+j.val:ℕ):ℤ)=Complex.I*((H i j*a j:ℝ):ℂ) := by
    have he : k+i.val+j.val=i.val+k+j.val := by omega
    rw [he,(hcoords j).1,rhw_actual_true_hankel_entry d β R hp hs hR k i j]
    push_cast
    ring
  simp_rw [ht1] at hr1
  simp_rw [ht2] at hr2
  rw [(hcoords i).1] at hr1
  rw [(hcoords i).2] at hr2
  constructor
  · have he : ((a i+(H *ᵥ b) i:ℝ):ℂ)=(if i.val=0 then 1 else 0) := by
      simp only [Matrix.mulVec,dotProduct]
      push_cast at hr1 ⊢
      exact hr1
    have hh := congrArg Complex.re he
    simpa only [Complex.ofReal_re,apply_ite,Complex.one_re,Complex.zero_re] using hh
  · have he : Complex.I*(((H *ᵥ a) i-b i:ℝ):ℂ)=0 := by
      simp only [Matrix.mulVec,dotProduct]
      push_cast at hr2 ⊢
      rw [mul_sub,Finset.mul_sum]
      exact hr2
    have hh := congrArg Complex.im he
    have hz : (H *ᵥ a) i-b i=0 := by
      simpa only [Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,one_mul,zero_add,Complex.zero_im] using hh
    linarith

/-- G587: the actual normalized suffix is the original same-derived H solve. -/
theorem rhw_actual_reference_hankel_certificate : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  (∀ i : Fin (2*d+1), (β i).re=0) →
  (∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖<1) →
  strictRatioOuterSpec β R → ∀ k : ℕ, k≤d →
  let c := rhwCanonicalGaugeCoefficients d β R
  let v := rhwActualReferenceVector d k β R
  rhwHankelSystem d k c v=rhwHankelUnit d k ∧
  v=rhwHankelSolution d k c ∧
  rhwHankelA d k c=rhwSuffixReferenceA d k β R 0 ∧
  rhwHankelB d k c=rhwSuffixReferenceB d k β R 0 ∧
  rhwHankelA d k c=(rhwSuffixReferenceScale d k β R)^2 ∧ 0<rhwHankelA d k c := by
  intro d β R hp hs hR k hk
  let c := rhwCanonicalGaugeCoefficients d β R
  let a := rhwSuffixReferenceA d k β R
  let b := rhwSuffixReferenceB d k β R
  let v := rhwActualReferenceVector d k β R
  have hsys : rhwHankelSystem d k c v=rhwHankelUnit d k := by
    ext q
    change Sum.elim a b q+((rhwHankelBlock d k c) *ᵥ Sum.elim a b) q=(rhwHankelUnit d k) q
    rw [rhwHankelBlock,Matrix.fromBlocks_mulVec]
    rcases q with i|i
    · have hr := (rhw_actual_real_hankel_rows d β R hp hs hR k hk i).1
      simp only [Sum.elim_inl,Function.comp_def,Matrix.zero_mulVec,zero_add,
        rhwHankelUnit,PiLp.single_apply,Sum.inl.injEq]
      simpa only [a,b,c,Sum.elim_inr,Fin.ext_iff,Fin.val_zero] using hr
    · have hr := (rhw_actual_real_hankel_rows d β R hp hs hR k hk i).2
      simp only [Sum.elim_inr,Function.comp_def,Matrix.zero_mulVec,add_zero,
        Matrix.neg_mulVec,Pi.neg_apply,rhwHankelUnit,PiLp.single_apply,Sum.inr_ne_inl,if_false]
      simpa only [a,b,c,Sum.elim_inl,sub_eq_add_neg] using hr
  have hsolve : v=rhwHankelSolution d k c :=
    ((rhw_hankel_solve_certificate d k c).2.2.2 (rhwHankelUnit d k)).2.1 v hsys
  have hA : rhwHankelA d k c=a 0 := by
    change rhwHankelSolution d k c (Sum.inl 0)=a 0
    rw [←hsolve]
    rfl
  have hB : rhwHankelB d k c=b 0 := by
    change rhwHankelSolution d k c (Sum.inr 0)=b 0
    rw [←hsolve]
    rfl
  have hn := rhw_actual_suffix_normalization_certificate d β R hp hs hR k hk
  refine ⟨hsys,hsolve,hA,hB,?_,?_⟩
  · exact hA.trans hn.2.2.2.2.1
  · rw [hA]
    exact hn.2.2.2.2.2.1

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
