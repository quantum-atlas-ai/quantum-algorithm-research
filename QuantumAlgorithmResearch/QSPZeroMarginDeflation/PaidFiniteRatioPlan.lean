import QuantumAlgorithmResearch.QSPZeroMarginDeflation.PaidFiniteRatioPlanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicParameterScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictGramDyadicGrid
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem ratio_plan_grid_formula (d u t : ℕ) :
    strictFiniteRatioGrid d u t =
      18+(d+1).size+(u+2)/2+(3*(d+1).size+2*u+t+15).size := by
  unfold strictFiniteRatioGrid strictGramDyadicGrid
  congr 1
  congr 1
  omega

private theorem ratio_plan_three_mul (n : ℕ) : 3*n=n+n+n := by omega

theorem paid_finite_ratio_plan_value (d u t : ℕ) :
    (paidFiniteRatioPlan d u t).value = paidFiniteRatioPlanReference d u t := by
  simp only [paidFiniteRatioPlan,paidFiniteRatioPlanTrace,gaussianScanNatAdd,
    gaussianScanNatSize,gaussian_scan_nat_half_value,paidFiniteRatioPlanReference,
    ratio_plan_grid_formula,gaussianOptimizedPrecisions,gaussianFFTPrecision,
    Nat.two_mul,ratio_plan_three_mul,show (2:ℕ).size=2 by decide,Nat.add_assoc,Nat.reduceAdd]

private theorem ratio_plan_small_steps (d u t : ℕ) :
    ∀ r ∈ (paidFiniteRatioPlanTrace d u t).steps.drop 1,
      r.value ≤ (paidFiniteRatioPlanTrace d u t).value.exponent := by
  letI : Inhabited (GaussianScanResult ℕ) := ⟨⟨0,0⟩⟩
  simp only [paidFiniteRatioPlanTrace,gaussianScanNatAdd,gaussianScanNatSize,
    gaussianScanNatHalf,List.drop_succ_cons,List.drop_zero,List.forall_mem_cons,
    List.mem_nil_iff,false_implies,forall_const,and_true]
  repeat' apply And.intro
  all_goals omega

private theorem ratio_plan_add_cost (x y : ℕ) :
    (gaussianScanNatAdd x y).charge ≤ 8*((gaussianScanNatAdd x y).value+1) := by
  have hx : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self
  have hy : y.size ≤ y := Nat.size_le.mpr Nat.lt_two_pow_self
  dsimp [gaussianScanNatAdd]
  omega

private theorem ratio_plan_size_cost (x : ℕ) :
    (gaussianScanNatSize x).charge ≤ 8*((gaussianScanNatSize x).value+1) := by
  dsimp [gaussianScanNatSize]
  omega

private theorem ratio_plan_half_cost (x : ℕ) :
    (gaussianScanNatHalf x).charge ≤ 8*((gaussianScanNatHalf x).value+1) := by
  have hx : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self
  rw [gaussian_scan_nat_half_value]
  dsimp only [gaussianScanNatHalf]
  omega

private theorem ratio_plan_step_costs (d u t : ℕ) :
    ∀ r ∈ (paidFiniteRatioPlanTrace d u t).steps.drop 1,
      r.charge ≤ 8*(r.value+1) := by
  letI : Inhabited (GaussianScanResult ℕ) := ⟨⟨0,0⟩⟩
  simp only [paidFiniteRatioPlanTrace,List.drop_succ_cons,List.drop_zero,
    List.forall_mem_cons,List.mem_nil_iff,false_implies,forall_const,and_true]
  repeat' apply And.intro
  all_goals first
    | exact ratio_plan_add_cost _ _
    | exact ratio_plan_size_cost _
    | exact ratio_plan_half_cost _

private theorem ratio_plan_list_sum (xs : List (GaussianScanResult ℕ)) (B : ℕ)
    (h : ∀ r ∈ xs, r.charge ≤ B) :
    (xs.map GaussianScanResult.charge).sum ≤ xs.length*B := by
  induction xs with
  | nil => simp
  | cons r xs ih =>
      have hr := h r (by simp)
      have ht := ih (fun a ha => h a (by simp [ha]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

private theorem ratio_plan_parameter_bounds (d u t : ℕ) :
    let A := paidFiniteRatioA d u t
    let p := (paidFiniteRatioPlan d u t).value
    p.k≤A ∧ p.s≤A ∧ p.v≤A ∧ p.first≤32*A ∧ p.log≤32*A ∧ p.half≤32*A ∧
      p.last≤32*A ∧ p.first+p.last≤32*A ∧ p.exponent≤32*A := by
  dsimp only
  rw [paid_finite_ratio_plan_value]
  let k := strictFiniteRatioGrid d u t
  let w := (t+2)+2*(u+1)+4
  let S := k+u+w+16
  have hp := gaussian_optimized_precision_envelope k u w
  have hS : S≤3*(k+u+t+18) := by dsimp [S,w]; omega
  have hk : k≤k+u+t+18 := by omega
  change (gaussianOptimizedPrecisions k u w).first≤32*S ∧
    (gaussianOptimizedPrecisions k u w).log≤32*S ∧
    (gaussianOptimizedPrecisions k u w).half≤32*S ∧
    (gaussianOptimizedPrecisions k u w).last≤32*S at hp
  dsimp only [paidFiniteRatioPlanReference,paidFiniteRatioA]
  change k≤8*(k+u+t+18) ∧ u≤8*(k+u+t+18) ∧ w≤8*(k+u+t+18) ∧
    (gaussianOptimizedPrecisions k u w).first≤32*(8*(k+u+t+18)) ∧
    (gaussianOptimizedPrecisions k u w).log≤32*(8*(k+u+t+18)) ∧
    (gaussianOptimizedPrecisions k u w).half≤32*(8*(k+u+t+18)) ∧
    (gaussianOptimizedPrecisions k u w).last≤32*(8*(k+u+t+18)) ∧
    (gaussianOptimizedPrecisions k u w).first+(gaussianOptimizedPrecisions k u w).last≤32*(8*(k+u+t+18)) ∧
    (gaussianOptimizedPrecisions k u w).first+(gaussianOptimizedPrecisions k u w).last+k≤32*(8*(k+u+t+18))
  dsimp only [w] at *
  omega

private theorem ratio_plan_first_bound (d u t : ℕ) :
    (paidFiniteRatioPlanTrace d u t).value.exponent ≤ 32*paidFiniteRatioA d u t :=
  (ratio_plan_parameter_bounds d u t).2.2.2.2.2.2.2.2

private theorem ratio_plan_return_bounds (d u t : ℕ) :
    let A := paidFiniteRatioA d u t
    let p := (paidFiniteRatioPlan d u t).value
    p.s≤32*A ∧ p.k≤32*A ∧ p.v≤32*A ∧ p.first≤32*A ∧ p.log≤32*A ∧
      p.half≤32*A ∧ p.last≤32*A ∧ p.exponent≤32*A := by
  have h := ratio_plan_parameter_bounds d u t
  dsimp only at h ⊢
  omega

private theorem ratio_plan_copy_bound (d u t : ℕ) :
    gaussianParameterCopyCharge (paidFiniteRatioPlan d u t).value ≤
      2048*paidFiniteRatioA d u t+64 := by
  let p := (paidFiniteRatioPlan d u t).value
  have hb := ratio_plan_return_bounds d u t
  have hsz : ∀ n : ℕ, n.size ≤ n := fun _ => Nat.size_le.mpr Nat.lt_two_pow_self
  have h1 := hsz p.s
  have h2 := hsz p.k
  have h3 := hsz p.v
  have h4 := hsz p.first
  have h5 := hsz p.log
  have h6 := hsz p.half
  have h7 := hsz p.last
  have h8 := hsz p.exponent
  change gaussianParameterCopyCharge p ≤ _
  dsimp only [gaussianParameterCopyCharge]
  change p.s ≤ _ ∧ p.k ≤ _ ∧ p.v ≤ _ ∧ p.first ≤ _ ∧ p.log ≤ _ ∧ p.half ≤ _ ∧ p.last ≤ _ ∧ p.exponent ≤ _ at hb
  omega

private theorem ratio_plan_plan_charge (d u t : ℕ) :
    (paidFiniteRatioPlan d u t).charge ≤ 65536*(paidFiniteRatioA d u t)^2 := by
  let A := paidFiniteRatioA d u t
  let tr := paidFiniteRatioPlanTrace d u t
  have hA : 16 ≤ A := by dsimp [A,paidFiniteRatioA]; omega
  have hs := ratio_plan_small_steps d u t
  have hf := ratio_plan_first_bound d u t
  have hc := ratio_plan_step_costs d u t
  have ht : ∀ r ∈ tr.steps.drop 1, r.charge ≤ 8*(32*A+1) := by
    intro r hr
    exact (hc r hr).trans (by have hh := (hs r hr).trans hf; omega)
  have hsum := ratio_plan_list_sum (tr.steps.drop 1) (8*(32*A+1)) ht
  have hlen : (tr.steps.drop 1).length=46 := by rfl
  rw [hlen] at hsum
  have hm : (d+1).size ≤ A := by
    have h := ratio_plan_grid_formula d u t
    dsimp [A,paidFiniteRatioA]
    omega
  have hd := (Nat.size_le_size (Nat.le_succ d)).trans hm
  have hhead : (gaussianScanNatAdd d 1).charge ≤ 4*A+12 := by
    simp only [gaussianScanNatAdd,show (1:ℕ).size=1 by decide]
    omega
  have hcopy := ratio_plan_copy_bound d u t
  have hsplit : (tr.steps.map GaussianScanResult.charge).sum =
      (gaussianScanNatAdd d 1).charge+((tr.steps.drop 1).map GaussianScanResult.charge).sum := by rfl
  have hlin : (paidFiniteRatioPlan d u t).charge ≤ 32768*A := by
    change (tr.steps.map GaussianScanResult.charge).sum+4*tr.steps.length+32+
      gaussianParameterCopyCharge (paidFiniteRatioPlan d u t).value ≤ _
    rw [hsplit,show tr.steps.length=47 from rfl]
    omega
  exact hlin.trans (by nlinarith)

/-- G530: this producer's actual forty-seven charged natural operations. -/
theorem paid_finite_ratio_plan_certificate : ∀ (d u t : ℕ),
  let p := (paidFiniteRatioPlan d u t).value
  let k := strictFiniteRatioGrid d u t
  let A := paidFiniteRatioA d u t
  p=paidFiniteRatioPlanReference d u t ∧
  (paidFiniteRatioPlanTrace d u t).steps.length=47 ∧ 1≤k ∧ 2*d<2^k ∧
  p.k≤A ∧ p.s≤A ∧ p.v≤A ∧
  p.first≤32*A ∧ p.log≤32*A ∧ p.half≤32*A ∧ p.last≤32*A ∧
  p.first+p.last≤32*A ∧ p.exponent≤32*A ∧
  (paidFiniteRatioPlan d u t).charge≤(2:ℕ)^18*A^2 := by
  intro d u t
  have hg := strict_gram_dyadic_grid_size d u (t+u+10)
  have hp := ratio_plan_parameter_bounds d u t
  have hc := ratio_plan_plan_charge d u t
  refine ⟨paid_finite_ratio_plan_value d u t,rfl,hg.1,hg.2.1,?_⟩
  dsimp only at hp ⊢
  norm_num only [Nat.reducePow]
  exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2,hc.trans (by omega)⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
