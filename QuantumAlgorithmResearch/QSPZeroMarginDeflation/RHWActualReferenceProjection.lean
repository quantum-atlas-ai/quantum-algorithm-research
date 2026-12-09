import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWActualReferenceCauchy
import Qatlib.Concepts.NativeNumerics.NlfftPipeline.NonlinearFourierSU2
open Qatlib.Concepts.NativeNumerics.NlfftPipeline
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Metric
open scoped ComplexConjugate BigOperators
theorem rhw_reference_actual_split_circle (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ)
    (hR : strictRatioOuterSpec β R) (k : ℕ) (hk : k≤d) (z : ℂ) (hz : ‖z‖=1) :
    let j := d+k
    let L := rhwSuffixReferencePrefix d k β R
    let S := rhwSuffixReferenceTail d k β R
    (rhwSuffixReferenceFactor β R).eval z=
      L.1.eval z*S.1.eval z-z^j*conj (L.2.eval z)*S.2.eval z ∧
    (generalFloorInput β).eval z=
      z^j*conj (L.1.eval z)*S.2.eval z+L.2.eval z*S.1.eval z := by
  let j := d+k
  let gs := rhwSuffixReferenceGammas d β R
  let L := rhwSuffixReferencePrefix d k β R
  let S := rhwSuffixReferenceTail d k β R
  let Q := rhwSuffixReferenceFactor β R
  let P := generalFloorInput β
  have hd := rhw_actual_suffix_decomposition_certificate d β R hR k hk
  change Q.eval z=L.1.eval z*S.1.eval z-z^j*conj (L.2.eval z)*S.2.eval z ∧
    P.eval z=z^j*conj (L.1.eval z)*S.2.eval z+L.2.eval z*S.1.eval z
  by_cases hj : j=0
  · have hl : L=(1,0) := (hd.1 hj).1
    have hs : S=(Q,P) := (hd.1 hj).2
    simp [hl,hs,hj]
  · have hjp : 0<j := Nat.pos_of_ne_zero hj
    have hlen : (gs.take j).length=j := by
      rw [List.length_take,rhw_suffix_gamma_length]
      dsimp only [j]
      omega
    have hA : L.1.natDegree≤j-1 := by
      change (nlftSU2 (gs.take j)).1.natDegree≤j-1
      simpa only [hlen] using nlftSU2_fst_natDegree_le (gs.take j)
    have hB : L.2.natDegree≤j-1 := by
      change (nlftSU2 (gs.take j)).2.natDegree≤j-1
      simpa only [hlen] using nlftSU2_snd_natDegree_le (gs.take j)
    have he : (Q,P)=(L.1*S.1-X*conjRevN (j-1) L.2*S.2,
      X*conjRevN (j-1) L.1*S.2+L.2*S.1) := hd.2.1 hjp
    have ha := congrArg (fun q : Polynomial ℂ × Polynomial ℂ => q.1.eval z) he
    have hb := congrArg (fun q : Polynomial ℂ × Polynomial ℂ => q.2.eval z) he
    change Q.eval z=(L.1*S.1-X*conjRevN (j-1) L.2*S.2).eval z at ha
    change P.eval z=(X*conjRevN (j-1) L.1*S.2+L.2*S.1).eval z at hb
    simp only [eval_sub,eval_mul,eval_X,conjRevN_eval_circle (j-1) L.2 hB z hz] at ha
    simp only [eval_add,eval_mul,eval_X,conjRevN_eval_circle (j-1) L.1 hA z hz] at hb
    have hp : z^j=z*z^(j-1) := by rw [←pow_succ',Nat.sub_add_cancel hjp]
    constructor
    · rw [hp]
      convert ha using 1; ring
    · rw [hp]
      convert hb using 1; ring
theorem rhw_reference_actual_normalized_suffix_rational_identities (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ)
    (hR : strictRatioOuterSpec β R) (k : ℕ) (hk : k≤d) (z : ℂ) (hz : ‖z‖=1) :
    let L := rhwSuffixReferencePrefix d k β R
    let S := rhwSuffixReferenceTail d k β R
    let α := rhwSuffixReferenceScale d k β R
    let Q := rhwSuffixReferenceFactor β R
    (α:ℂ)*conj (S.1.eval z)+conj (strictRatioLaurentFunction d β R z)*((α:ℂ)*z^k*S.2.eval z)=
      (α:ℂ)*L.1.eval z/Q.eval z ∧
    strictRatioLaurentFunction d β R z*((α:ℂ)*conj (S.1.eval z))-(α:ℂ)*z^k*S.2.eval z=
      (α:ℂ)*z^(-(d:ℤ))*L.2.eval z/conj (Q.eval z) := by
  let L := rhwSuffixReferencePrefix d k β R
  let S := rhwSuffixReferenceTail d k β R
  let α := rhwSuffixReferenceScale d k β R
  let q := (rhwSuffixReferenceFactor β R).eval z
  let p := (generalFloorInput β).eval z
  let a := L.1.eval z
  let b := L.2.eval z
  let s := S.1.eval z
  let t := S.2.eval z
  let w := z^(d+k)
  have hs := rhw_reference_actual_split_circle d β R hR k hk z hz
  have hq : q=a*s-w*conj b*t := hs.1
  have hp : p=w*conj a*t+b*s := hs.2
  have hu : s*conj s+t*conj t=1 := by
    rw [Complex.mul_conj',Complex.mul_conj']
    have hc := nlftSU2_circle_norm ((rhwSuffixReferenceGammas d β R).drop (d+k)) z hz
    simp only [Complex.normSq_eq_norm_sq] at hc
    exact_mod_cast hc
  have hw : w*conj w=1 := by
    rw [Complex.mul_conj']
    simp [w,norm_pow,hz]
  have hpc := congrArg (starRingEnd ℂ) hp
  simp only [map_add,map_mul,Complex.conj_conj] at hpc
  have hqc := congrArg (starRingEnd ℂ) hq
  simp only [map_sub,map_mul,Complex.conj_conj] at hqc
  have hfirst : q*conj s+w*conj p*t=a := by
    calc
      _ = a*(s*conj s)+(w*conj w)*a*(t*conj t) := by rw [hq,hpc]; ring
      _ = a*(s*conj s+t*conj t) := by rw [hw]; ring
      _ = a := by rw [hu,mul_one]
  have hsecond : p*conj s-w*t*conj q=b := by
    calc
      _ = b*(s*conj s)+(w*conj w)*b*(t*conj t) := by rw [hp,hqc]; ring
      _ = b*(s*conj s+t*conj t) := by rw [hw]; ring
      _ = b := by rw [hu,mul_one]
  have hqn : q≠0 := rhw_reference_original_reference_disk_nonzero β R hR z hz.le
  have hqcn : conj q≠0 := by
    intro he
    apply hqn
    have hh := congrArg (starRingEnd ℂ) he
    simpa only [Complex.conj_conj,map_zero] using hh
  have hfc : conj (strictRatioLaurentFunction d β R z)=z^d*conj p/q :=
    rhw_reference_actual_laurent_ratio_conjugate d β R z hz
  have hf : strictRatioLaurentFunction d β R z=z^(-(d:ℤ))*p/conj q := by
    have he := congrArg (starRingEnd ℂ) hfc
    simpa only [Complex.conj_conj,map_div₀,map_mul,map_pow,←Complex.inv_eq_conj hz,
      inv_pow,zpow_neg,zpow_natCast] using he
  have hz0 : z≠0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hzw : z^(-(d:ℤ))*w=z^k := by
    dsimp only [w]
    rw [zpow_neg,zpow_natCast,pow_add,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero d hz0),one_mul]
  constructor
  · change (α:ℂ)*conj s+conj (strictRatioLaurentFunction d β R z)*((α:ℂ)*z^k*t)=(α:ℂ)*a/q
    rw [hfc]
    field_simp [hqn]
    have he := congrArg (fun x : ℂ => (α:ℂ)*x) hfirst
    dsimp only [w] at he
    rw [pow_add] at he
    convert he using 1; ring
  · change strictRatioLaurentFunction d β R z*((α:ℂ)*conj s)-(α:ℂ)*z^k*t=(α:ℂ)*z^(-(d:ℤ))*b/conj q
    rw [hf]
    field_simp [hqcn]
    calc
      _ = (α:ℂ)*z^(-(d:ℤ))*(p*conj s-w*t*conj q) := by rw [←hzw]; ring
      _ = _ := by rw [hsecond]; ring
theorem rhw_reference_actual_first_projection_mean (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ)
    (hR : strictRatioOuterSpec β R) (k : ℕ) (hk : k≤d) (m : ℕ) :
    let S := rhwSuffixReferenceTail d k β R
    let α := rhwSuffixReferenceScale d k β R
    Real.circleAverage (fun z => z^m*((α:ℂ)*conj (S.1.eval z)+
      conj (strictRatioLaurentFunction d β R z)*((α:ℂ)*z^k*S.2.eval z))) 0 1=
      if m=0 then (1:ℂ) else 0 := by
  let S := rhwSuffixReferenceTail d k β R
  let L := rhwSuffixReferencePrefix d k β R
  let α := rhwSuffixReferenceScale d k β R
  let Q := rhwSuffixReferenceFactor β R
  have ho := rhw_suffix_nlft_origin_positive ((rhwSuffixReferenceGammas d β R).drop (d+k))
  have hS0 : S.1.coeff 0=(α:ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [S,rhwSuffixReferenceTail,Complex.ofReal_im] using ho.1
  have hc : Q.coeff 0=L.1.coeff 0*S.1.coeff 0 :=
    (rhw_actual_suffix_decomposition_certificate d β R hR k hk).2.2
  rw [hS0,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero] at hc
  have hq0 : Q.eval 0≠0 := rhw_reference_original_reference_disk_nonzero β R hR 0 (by simp)
  have hc' : (α:ℂ)*L.1.eval 0=Q.eval 0 := by rw [hc]; ring
  calc
    _ = Real.circleAverage (fun z => (α:ℂ)*(z^m*L.1.eval z/Q.eval z)) 0 1 := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      have hz1 : ‖z‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right,abs_one] using hz
      change z^m*((α:ℂ)*conj (S.1.eval z)+conj (strictRatioLaurentFunction d β R z)*
        ((α:ℂ)*z^k*S.2.eval z))=(α:ℂ)*(z^m*L.1.eval z/Q.eval z)
      rw [(rhw_reference_actual_normalized_suffix_rational_identities d β R hR k hk z hz1).1]
      ring
    _ = (α:ℂ)*Real.circleAverage (fun z => z^m*L.1.eval z/Q.eval z) 0 1 := by
      simpa only [smul_eq_mul] using (Real.circleAverage_fun_smul
        (a:=(α:ℂ)) (f:=fun z => z^m*L.1.eval z/Q.eval z) (c:=0) (R:=1))
    _ = (α:ℂ)*(if m=0 then L.1.eval 0/Q.eval 0 else 0) := by
      rw [rhw_reference_actual_same_reference_weighted_mean β R hR L.1 m]
    _ = _ := by
      by_cases hm : m=0
      · rw [if_pos hm,←mul_div_assoc,hc',div_self hq0,if_pos hm]
      · simp only [if_neg hm,mul_zero]
theorem rhw_reference_actual_second_projection_mean (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ)
    (hR : strictRatioOuterSpec β R) (k : ℕ) (hk : k≤d) (m : ℕ) (hm : k≤m) :
    let S := rhwSuffixReferenceTail d k β R
    let α := rhwSuffixReferenceScale d k β R
    Real.circleAverage (fun z => z^(-(m:ℤ))*(strictRatioLaurentFunction d β R z*
      ((α:ℂ)*conj (S.1.eval z))-(α:ℂ)*z^k*S.2.eval z)) 0 1=0 := by
  let S := rhwSuffixReferenceTail d k β R
  let L := rhwSuffixReferencePrefix d k β R
  let α := rhwSuffixReferenceScale d k β R
  let Q := rhwSuffixReferenceFactor β R
  let j := d+k
  let H := fun z : ℂ => z^(-(m:ℤ))*(strictRatioLaurentFunction d β R z*
    ((α:ℂ)*conj (S.1.eval z))-(α:ℂ)*z^k*S.2.eval z)
  change Real.circleAverage H 0 1=0
  by_cases hj : j=0
  · have hl : L=(1,0) := (rhw_actual_suffix_decomposition_certificate d β R hR k hk).1 hj |>.1
    calc
      _ = Real.circleAverage (fun _ : ℂ => (0:ℂ)) 0 1 := by
        apply Real.circleAverage_congr_sphere
        intro z hz
        have hz1 : ‖z‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right,abs_one] using hz
        change z^(-(m:ℤ))*(strictRatioLaurentFunction d β R z*((α:ℂ)*conj (S.1.eval z))-
          (α:ℂ)*z^k*S.2.eval z)=0
        have he := (rhw_reference_actual_normalized_suffix_rational_identities d β R hR k hk z hz1).2
        change strictRatioLaurentFunction d β R z*((α:ℂ)*conj (S.1.eval z))-
          (α:ℂ)*z^k*S.2.eval z=(α:ℂ)*z^(-(d:ℤ))*L.2.eval z/conj (Q.eval z) at he
        rw [he,hl]
        simp
      _ = 0 := Real.circleAverage_const 0 0 1
  · have hlen : ((rhwSuffixReferenceGammas d β R).take j).length=j := by
      rw [List.length_take,rhw_suffix_gamma_length]
      dsimp only [j]
      omega
    have hLB : L.2.natDegree≤j-1 := by
      change (nlftSU2 ((rhwSuffixReferenceGammas d β R).take j)).2.natDegree≤j-1
      simpa only [hlen] using nlftSU2_snd_natDegree_le ((rhwSuffixReferenceGammas d β R).take j)
    let U := conjRevN (j-1) L.2
    have he : conj (Real.circleAverage H 0 1)=0 := by
      rw [←rhw_gauge_average_conj]
      calc
        _ = Real.circleAverage (fun z => (α:ℂ)*(z^(m-k+1)*U.eval z/Q.eval z)) 0 1 := by
          apply Real.circleAverage_congr_sphere
          intro z hz
          have hz1 : ‖z‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right,abs_one] using hz
          change conj (z^(-(m:ℤ))*(strictRatioLaurentFunction d β R z*((α:ℂ)*conj (S.1.eval z))-
            (α:ℂ)*z^k*S.2.eval z))=(α:ℂ)*(z^(m-k+1)*U.eval z/Q.eval z)
          have hh := (rhw_reference_actual_normalized_suffix_rational_identities d β R hR k hk z hz1).2
          change strictRatioLaurentFunction d β R z*((α:ℂ)*conj (S.1.eval z))-
            (α:ℂ)*z^k*S.2.eval z=(α:ℂ)*z^(-(d:ℤ))*L.2.eval z/conj (Q.eval z) at hh
          rw [hh]
          simp only [map_mul,map_div₀,Complex.conj_ofReal,Complex.conj_conj]
          have hp (a : ℕ) : conj (z^(-(a:ℤ)))=z^a := by
            rw [zpow_neg,zpow_natCast,map_inv₀,map_pow,←Complex.inv_eq_conj hz1,inv_pow,inv_inv]
          rw [hp m,hp d]
          dsimp only [U]
          rw [conjRevN_eval_circle (j-1) L.2 hLB z hz1]
          have hn : (m-k+1)+(j-1)=m+d := by dsimp only [j]; omega
          calc
            _ = (α:ℂ)*(z^(m+d)*conj (L.2.eval z)/Q.eval z) := by rw [pow_add]; ring
            _ = _ := by rw [←hn,pow_add]; ring
        _ = (α:ℂ)*Real.circleAverage (fun z => z^(m-k+1)*U.eval z/Q.eval z) 0 1 := by
          simpa only [smul_eq_mul] using (Real.circleAverage_fun_smul
            (a:=(α:ℂ)) (f:=fun z => z^(m-k+1)*U.eval z/Q.eval z) (c:=0) (R:=1))
        _ = 0 := by
          rw [rhw_reference_actual_same_reference_weighted_mean β R hR U (m-k+1)]
          simp
    have hc := congrArg (starRingEnd ℂ) he
    simpa only [Complex.conj_conj,map_zero] using hc

theorem rhw_actual_mapstar_eval_inv_circle (P : Polynomial ℂ) (z : ℂ) (hz : ‖z‖=1) :
    (P.map (starRingEnd ℂ)).eval z⁻¹=conj (P.eval z) := by
  rw [Complex.inv_eq_conj hz,eval_map,eval₂_at_apply]

theorem rhw_actual_suffix_a_function_circle (d k : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ)
    (z : ℂ) (hz : ‖z‖=1) : rhwActualSuffixAFunction d k β R z=
      (rhwSuffixReferenceScale d k β R:ℂ)*conj ((rhwSuffixReferenceTail d k β R).1.eval z) := by
  rw [rhwActualSuffixAFunction,rhw_actual_mapstar_eval_inv_circle _ z hz]

/-- Complete original frozen G584. -/
theorem rhw_actual_suffix_rational_certificate : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  strictRatioOuterSpec β R → ∀ k : ℕ, k≤d → ∀ z : ℂ, ‖z‖=1 →
  let L := rhwSuffixReferencePrefix d k β R
  let S := rhwSuffixReferenceTail d k β R
  let α := rhwSuffixReferenceScale d k β R
  let Q := rhwSuffixReferenceFactor β R
  Q.eval z=L.1.eval z*S.1.eval z-z^(d+k)*conj (L.2.eval z)*S.2.eval z ∧
  (generalFloorInput β).eval z=z^(d+k)*conj (L.1.eval z)*S.2.eval z+L.2.eval z*S.1.eval z ∧
  rhwActualSuffixAFunction d k β R z+conj (strictRatioLaurentFunction d β R z)*rhwActualSuffixBFunction d k β R z=
    (α:ℂ)*L.1.eval z/Q.eval z ∧
  strictRatioLaurentFunction d β R z*rhwActualSuffixAFunction d k β R z-rhwActualSuffixBFunction d k β R z=
    (α:ℂ)*z^(-(d:ℤ))*L.2.eval z/conj (Q.eval z) := by
  intro d β R hR k hk z hz
  have hs := rhw_reference_actual_split_circle d β R hR k hk z hz
  have hr := rhw_reference_actual_normalized_suffix_rational_identities d β R hR k hk z hz
  refine ⟨hs.1,hs.2,?_,?_⟩
  · rw [rhw_actual_suffix_a_function_circle d k β R z hz,rhwActualSuffixBFunction]
    exact hr.1
  · rw [rhw_actual_suffix_a_function_circle d k β R z hz,rhwActualSuffixBFunction]
    exact hr.2

/-- Complete original frozen G585. -/
theorem rhw_actual_suffix_projection_certificate : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  strictRatioOuterSpec β R → ∀ k : ℕ, k≤d →
  (∀ m : ℕ, Real.circleAverage (fun z => z^m*(rhwActualSuffixAFunction d k β R z+
    conj (strictRatioLaurentFunction d β R z)*rhwActualSuffixBFunction d k β R z)) 0 1=
      if m=0 then (1:ℂ) else 0) ∧
  (∀ m : ℕ, k≤m → Real.circleAverage (fun z => z^(-(m:ℤ))*(strictRatioLaurentFunction d β R z*
    rhwActualSuffixAFunction d k β R z-rhwActualSuffixBFunction d k β R z)) 0 1=0) := by
  intro d β R hR k hk
  constructor
  · intro m
    calc
      _ = Real.circleAverage (fun z => z^m*((rhwSuffixReferenceScale d k β R:ℂ)*
          conj ((rhwSuffixReferenceTail d k β R).1.eval z)+conj (strictRatioLaurentFunction d β R z)*
          ((rhwSuffixReferenceScale d k β R:ℂ)*z^k*(rhwSuffixReferenceTail d k β R).2.eval z))) 0 1 := by
        apply Real.circleAverage_congr_sphere
        intro z hz
        have hz1 : ‖z‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right,abs_one] using hz
        change z^m*(rhwActualSuffixAFunction d k β R z+conj (strictRatioLaurentFunction d β R z)*
          rhwActualSuffixBFunction d k β R z)=_
        rw [rhw_actual_suffix_a_function_circle d k β R z hz1,rhwActualSuffixBFunction]
      _ = _ := rhw_reference_actual_first_projection_mean d β R hR k hk m
  · intro m hm
    calc
      _ = Real.circleAverage (fun z => z^(-(m:ℤ))*(strictRatioLaurentFunction d β R z*
          ((rhwSuffixReferenceScale d k β R:ℂ)*conj ((rhwSuffixReferenceTail d k β R).1.eval z))-
          (rhwSuffixReferenceScale d k β R:ℂ)*z^k*(rhwSuffixReferenceTail d k β R).2.eval z)) 0 1 := by
        apply Real.circleAverage_congr_sphere
        intro z hz
        have hz1 : ‖z‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right,abs_one] using hz
        change z^(-(m:ℤ))*(strictRatioLaurentFunction d β R z*rhwActualSuffixAFunction d k β R z-
          rhwActualSuffixBFunction d k β R z)=_
        rw [rhw_actual_suffix_a_function_circle d k β R z hz1,rhwActualSuffixBFunction]
      _ = _ := rhw_reference_actual_second_projection_mean d β R hR k hk m hm

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
