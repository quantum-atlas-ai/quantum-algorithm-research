import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWActualReferenceProjection
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Metric
open scoped ComplexConjugate BigOperators
theorem rhw_reference_actual_conjugate_polynomial_weighted_expansion (A : Polynomial ℂ) (N : ℕ)
    (hA : A.natDegree≤N) (f : ℂ → ℂ) (n : ℤ) (z : ℂ) (hz : ‖z‖=1) :
    z^(-n)*f z*conj (A.eval z)=
      ∑ j∈Finset.range (N+1), conj (A.coeff j)*(z^(-(n+(j:ℤ)))*f z) := by
  rw [eval_eq_sum_range' (lt_of_le_of_lt hA (Nat.lt_succ_self N)) z,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,map_pow,←Complex.inv_eq_conj hz,inv_pow]
  have hz0 : z≠0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  calc
    _ = conj (A.coeff j)*((z^(-n)*z^(-(j:ℤ)))*f z) := by simp only [zpow_neg,zpow_natCast]; ring
    _ = _ := by rw [←zpow_add₀ hz0,←neg_add]

theorem rhw_reference_actual_true_ratio_conjugate_polynomial_convolution (d : ℕ) (β : Fin (2*d+1) → ℂ)
    (R : Polynomial ℂ) (hR : strictRatioOuterSpec β R) (A : Polynomial ℂ) (N : ℕ)
    (hA : A.natDegree≤N) (n : ℤ) :
    Real.circleAverage (fun z => z^(-n)*strictRatioLaurentFunction d β R z*conj (A.eval z)) 0 1=
      ∑ j∈Finset.range (N+1), conj (A.coeff j)*strictRatioLaurentFourier d β R (n+(j:ℤ)) := by
  have hi (j : ℕ) : CircleIntegrable
      (fun z => conj (A.coeff j)*(z^(-(n+(j:ℤ)))*strictRatioLaurentFunction d β R z)) 0 1 := by
    simpa only [smul_eq_mul] using (CircleIntegrable.const_fun_smul (a:=conj (A.coeff j))
      (rhw_reference_actual_laurent_weighted_circle_integrable d β R hR (-(n+(j:ℤ)))))
  calc
    _ = Real.circleAverage (fun z => ∑ j∈Finset.range (N+1),
        conj (A.coeff j)*(z^(-(n+(j:ℤ)))*strictRatioLaurentFunction d β R z)) 0 1 := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      have hz1 : ‖z‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right,abs_one] using hz
      change z^(-n)*strictRatioLaurentFunction d β R z*conj (A.eval z)=_
      exact rhw_reference_actual_conjugate_polynomial_weighted_expansion A N hA _ n z hz1
    _ = ∑ j∈Finset.range (N+1), Real.circleAverage (fun z =>
        conj (A.coeff j)*(z^(-(n+(j:ℤ)))*strictRatioLaurentFunction d β R z)) 0 1 :=
      Real.circleAverage_fun_sum (fun j _ => hi j)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = conj (A.coeff j)*Real.circleAverage (fun z => z^(-(n+(j:ℤ)))*strictRatioLaurentFunction d β R z) 0 1 := by
          simpa only [smul_eq_mul] using (Real.circleAverage_fun_smul (a:=conj (A.coeff j))
            (f:=fun z => z^(-(n+(j:ℤ)))*strictRatioLaurentFunction d β R z) (c:=0) (R:=1))
        _ = _ := by rw [strictRatioLaurentFourier,rhw_reference_actual_integer_fourier_circle_mean]
theorem rhw_reference_actual_circle_average_zpow (n : ℤ) :
    Real.circleAverage (fun z : ℂ => z^n) 0 1=if n=0 then (1:ℂ) else 0 := by
  cases n with
  | ofNat m =>
    have h := rhw_reference_actual_rational_weighted_mean (1:Polynomial ℂ) 1 (by intro z _; simp) m
    simpa using h
  | negSucc m =>
    change Real.circleAverage (fun z : ℂ => z^(-((m+1:ℕ):ℤ))) 0 1=0
    calc
      _ = Real.circleAverage (fun z : ℂ => z^(m+1)) 0 1 := by
        simpa only [inv_pow,zpow_neg,zpow_natCast] using
          (Real.circleAverage_zero_one_congr_inv (f:=fun z : ℂ => z^(m+1)))
      _ = 0 := by
        simpa using rhw_reference_actual_rational_weighted_mean (1:Polynomial ℂ) 1 (by intro z _; simp) (m+1)
theorem rhw_reference_actual_polynomial_coefficient_circle_mean (A : Polynomial ℂ) (N m : ℕ)
    (hA : A.natDegree≤N) (hm : m≤N) :
    Real.circleAverage (fun z => z^(-(m:ℤ))*A.eval z) 0 1=A.coeff m := by
  have hi (q : ℤ) : CircleIntegrable (fun z : ℂ => z^q) 0 1 := by
    apply ContinuousOn.circleIntegrable (by norm_num)
    intro z hz
    have hz1 : ‖z‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
    have hz0 : z≠0 := norm_ne_zero_iff.mp (by rw [hz1]; norm_num)
    exact (continuousAt_zpow₀ z q (Or.inl hz0)).continuousWithinAt
  have ht (j : ℕ) : CircleIntegrable (fun z : ℂ => A.coeff j*z^((j:ℤ)-(m:ℤ))) 0 1 := by
    simpa only [smul_eq_mul] using (CircleIntegrable.const_fun_smul (a:=A.coeff j) (hi ((j:ℤ)-(m:ℤ))))
  calc
    _ = Real.circleAverage (fun z => ∑ j∈Finset.range (N+1), A.coeff j*z^((j:ℤ)-(m:ℤ))) 0 1 := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      have hz1 : ‖z‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right,abs_one] using hz
      have hz0 : z≠0 := norm_ne_zero_iff.mp (by rw [hz1]; norm_num)
      change z^(-(m:ℤ))*A.eval z=_
      rw [eval_eq_sum_range' (lt_of_le_of_lt hA (Nat.lt_succ_self N)) z,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = A.coeff j*(z^(-(m:ℤ))*z^(j:ℤ)) := by rw [zpow_natCast]; ring
        _ = _ := by rw [←zpow_add₀ hz0]; congr 1; ring
    _ = ∑ j∈Finset.range (N+1), Real.circleAverage (fun z => A.coeff j*z^((j:ℤ)-(m:ℤ))) 0 1 :=
      Real.circleAverage_fun_sum (fun j _ => ht j)
    _ = ∑ j∈Finset.range (N+1), A.coeff j*(if (j:ℤ)-(m:ℤ)=0 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [←rhw_reference_actual_circle_average_zpow]
      simpa only [smul_eq_mul] using (Real.circleAverage_fun_smul (a:=A.coeff j)
        (f:=fun z : ℂ => z^((j:ℤ)-(m:ℤ))) (c:=0) (R:=1))
    _ = _ := by
      have hr : m∈Finset.range (N+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
      simp [sub_eq_zero,hr]
theorem rhw_reference_actual_true_ratio_star_polynomial_convolution (d : ℕ) (β : Fin (2*d+1) → ℂ)
    (R : Polynomial ℂ) (hR : strictRatioOuterSpec β R) (A : Polynomial ℂ) (N : ℕ)
    (hA : A.natDegree≤N) (n : ℤ) :
    Real.circleAverage (fun z => z^n*conj (strictRatioLaurentFunction d β R z)*A.eval z) 0 1=
      ∑ j∈Finset.range (N+1), A.coeff j*conj (strictRatioLaurentFourier d β R (n+(j:ℤ))) := by
  have hh := congrArg (starRingEnd ℂ) (rhw_reference_actual_true_ratio_conjugate_polynomial_convolution d β R hR A N hA n)
  rw [←rhw_gauge_average_conj] at hh
  simp only [map_sum,map_mul,Complex.conj_conj] at hh
  calc
    _ = Real.circleAverage (fun z => conj (z^(-n)*strictRatioLaurentFunction d β R z*conj (A.eval z))) 0 1 := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      have hz1 : ‖z‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right,abs_one] using hz
      change z^n*conj (strictRatioLaurentFunction d β R z)*A.eval z=
        conj (z^(-n)*strictRatioLaurentFunction d β R z*conj (A.eval z))
      rw [map_mul,map_mul,map_zpow₀,Complex.conj_conj,←Complex.inv_eq_conj hz1]
      simp only [inv_zpow,zpow_neg,inv_inv]
    _ = _ := by simpa only [map_mul,Complex.conj_conj] using hh

/-- Complete original frozen G586. -/
theorem rhw_actual_reference_convolution_certificate : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  strictRatioOuterSpec β R → ∀ (A : Polynomial ℂ) (N : ℕ), A.natDegree≤N →
  (∀ n : ℤ, Real.circleAverage (fun z => z^(-n)*strictRatioLaurentFunction d β R z*conj (A.eval z)) 0 1=
    ∑ j∈Finset.range (N+1), conj (A.coeff j)*strictRatioLaurentFourier d β R (n+(j:ℤ))) ∧
  (∀ n : ℤ, Real.circleAverage (fun z => z^n*conj (strictRatioLaurentFunction d β R z)*A.eval z) 0 1=
    ∑ j∈Finset.range (N+1), A.coeff j*conj (strictRatioLaurentFourier d β R (n+(j:ℤ)))) ∧
  (∀ m : ℕ, m≤N → Real.circleAverage (fun z => z^(-(m:ℤ))*A.eval z) 0 1=A.coeff m) ∧
  (∀ n : ℤ, Real.circleAverage (fun z : ℂ => z^n) 0 1=if n=0 then (1:ℂ) else 0) := by
  intro d β R hR A N hA
  exact ⟨rhw_reference_actual_true_ratio_conjugate_polynomial_convolution d β R hR A N hA,
    rhw_reference_actual_true_ratio_star_polynomial_convolution d β R hR A N hA,
    fun m hm => rhw_reference_actual_polynomial_coefficient_circle_mean A N m hA hm,
    rhw_reference_actual_circle_average_zpow⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
