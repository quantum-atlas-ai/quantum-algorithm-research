import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteRetainedPlanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicParameterScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictGramUniformGrid
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem retained_grid_formula (d u t : ℕ) :
    strictGramUniformGrid d u (t+2) =
      18+(d+1).size+(u+2)/2+(4*(d+1).size+u+t+9).size := by
  unfold strictGramUniformGrid strictGramDyadicGrid
  congr 1
  congr 1
  omega

private theorem retained_four_mul (n : ℕ) : 4*n=n+n+n+n := by omega

theorem strict_finite_retained_plan_value (d u t : ℕ) :
    (strictFiniteRetainedPlan d u t).value = strictFiniteRetainedPlanReference d u t := by
  simp only [strictFiniteRetainedPlan,strictFiniteRetainedPlanTrace,gaussianScanNatAdd,
    gaussianScanNatSize,gaussian_scan_nat_half_value,strictFiniteRetainedPlanReference,
    retained_grid_formula,gaussianOptimizedPrecisions,gaussianFFTPrecision,
    Nat.two_mul,retained_four_mul,show (2:ℕ).size=2 by decide,Nat.add_assoc,Nat.reduceAdd]

private theorem retained_small_steps (d u t : ℕ) :
    ∀ r ∈ (strictFiniteRetainedPlanTrace d u t).steps.drop 1,
      r.value ≤ (strictFiniteRetainedPlanTrace d u t).value.first := by
  letI : Inhabited (GaussianScanResult ℕ) := ⟨⟨0,0⟩⟩
  simp only [strictFiniteRetainedPlanTrace,gaussianScanNatAdd,gaussianScanNatSize,
    gaussianScanNatHalf,List.drop_succ_cons,List.drop_zero,List.forall_mem_cons,
    List.mem_nil_iff,false_implies,forall_const,and_true]
  repeat' apply And.intro
  all_goals omega

private theorem retained_add_cost (x y : ℕ) :
    (gaussianScanNatAdd x y).charge ≤ 8*((gaussianScanNatAdd x y).value+1) := by
  have hx : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self
  have hy : y.size ≤ y := Nat.size_le.mpr Nat.lt_two_pow_self
  dsimp [gaussianScanNatAdd]
  omega

private theorem retained_size_cost (x : ℕ) :
    (gaussianScanNatSize x).charge ≤ 8*((gaussianScanNatSize x).value+1) := by
  dsimp [gaussianScanNatSize]
  omega

private theorem retained_half_cost (x : ℕ) :
    (gaussianScanNatHalf x).charge ≤ 8*((gaussianScanNatHalf x).value+1) := by
  have hx : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self
  rw [gaussian_scan_nat_half_value]
  dsimp only [gaussianScanNatHalf]
  omega

private theorem retained_step_costs (d u t : ℕ) :
    ∀ r ∈ (strictFiniteRetainedPlanTrace d u t).steps.drop 1,
      r.charge ≤ 8*(r.value+1) := by
  letI : Inhabited (GaussianScanResult ℕ) := ⟨⟨0,0⟩⟩
  simp only [strictFiniteRetainedPlanTrace,List.drop_succ_cons,List.drop_zero,
    List.forall_mem_cons,List.mem_nil_iff,false_implies,forall_const,and_true]
  repeat' apply And.intro
  all_goals first
    | exact retained_add_cost _ _
    | exact retained_size_cost _
    | exact retained_half_cost _

private theorem retained_list_sum (xs : List (GaussianScanResult ℕ)) (B : ℕ)
    (h : ∀ r ∈ xs, r.charge ≤ B) :
    (xs.map GaussianScanResult.charge).sum ≤ xs.length*B := by
  induction xs with
  | nil => simp
  | cons r xs ih =>
      have hr := h r (by simp)
      have ht := ih (fun a ha => h a (by simp [ha]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

private theorem retained_first_bound (d u t : ℕ) :
    (strictFiniteRetainedPlanTrace d u t).value.first ≤ 32*strictFiniteRetainedA d u t := by
  change (strictFiniteRetainedPlan d u t).value.first ≤ _
  rw [strict_finite_retained_plan_value]
  exact (gaussian_optimized_precision_envelope _ _ _).1

private theorem retained_return_bounds (d u t : ℕ) :
    let A := strictFiniteRetainedA d u t
    let p := (strictFiniteRetainedPlan d u t).value
    p.s ≤ 32*A ∧ p.k ≤ 32*A ∧ p.v ≤ 32*A ∧ p.first ≤ 32*A ∧ p.log ≤ 32*A ∧
      p.half ≤ 32*A ∧ p.last ≤ 32*A ∧ p.exponent ≤ 32*A := by
  dsimp only
  rw [strict_finite_retained_plan_value]
  have hp := gaussian_optimized_precision_envelope (strictGramUniformGrid d u (t+2)) u (t+(d+1).size+4)
  refine ⟨?_,?_,?_,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,?_⟩
  all_goals dsimp only [strictFiniteRetainedPlanReference,strictFiniteRetainedA,gaussianOptimizedPrecisions]
  all_goals have hk : (strictGramUniformGrid d u (t+2)+1).size ≤ strictGramUniformGrid d u (t+2)+1 :=
    Nat.size_le.mpr Nat.lt_two_pow_self
  all_goals omega

private theorem retained_copy_bound (d u t : ℕ) :
    gaussianParameterCopyCharge (strictFiniteRetainedPlan d u t).value ≤
      2048*strictFiniteRetainedA d u t+64 := by
  let p := (strictFiniteRetainedPlan d u t).value
  have hb := retained_return_bounds d u t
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

private theorem retained_plan_charge (d u t : ℕ) :
    (strictFiniteRetainedPlan d u t).charge ≤ 65536*(strictFiniteRetainedA d u t)^2 := by
  let A := strictFiniteRetainedA d u t
  let tr := strictFiniteRetainedPlanTrace d u t
  have hA : 16 ≤ A := by dsimp [A,strictFiniteRetainedA]; omega
  have hs := retained_small_steps d u t
  have hf := retained_first_bound d u t
  have hc := retained_step_costs d u t
  have ht : ∀ r ∈ tr.steps.drop 1, r.charge ≤ 8*(32*A+1) := by
    intro r hr
    exact (hc r hr).trans (by have hh := (hs r hr).trans hf; omega)
  have hsum := retained_list_sum (tr.steps.drop 1) (8*(32*A+1)) ht
  have hlen : (tr.steps.drop 1).length=43 := by rfl
  rw [hlen] at hsum
  have hm : (d+1).size ≤ A := by
    have h := retained_grid_formula d u t
    dsimp [A,strictFiniteRetainedA]
    omega
  have hd := (Nat.size_le_size (Nat.le_succ d)).trans hm
  have hhead : (gaussianScanNatAdd d 1).charge ≤ 4*A+12 := by
    simp only [gaussianScanNatAdd,show (1:ℕ).size=1 by decide]
    omega
  have hcopy := retained_copy_bound d u t
  have hsplit : (tr.steps.map GaussianScanResult.charge).sum =
      (gaussianScanNatAdd d 1).charge+((tr.steps.drop 1).map GaussianScanResult.charge).sum := by rfl
  have hlin : (strictFiniteRetainedPlan d u t).charge ≤ 32768*A := by
    change (tr.steps.map GaussianScanResult.charge).sum+4*tr.steps.length+32+
      gaussianParameterCopyCharge (strictFiniteRetainedPlan d u t).value ≤ _
    rw [hsplit,show tr.steps.length=44 from rfl]
    omega
  exact hlin.trans (by nlinarith)

/-- G505: the same actual 44 calls supply the strict grid and every precision. -/
theorem strict_finite_retained_plan_certificate : ∀ (d u t : ℕ),
  let A := strictFiniteRetainedA d u t
  let r := strictFiniteRetainedPlan d u t
  r.value = strictFiniteRetainedPlanReference d u t ∧
  (strictFiniteRetainedPlanTrace d u t).steps.length = 44 ∧
  1 ≤ r.value.k ∧ 2*d < 2^r.value.k ∧
  r.value.first ≤ 32*A ∧ r.value.log ≤ 32*A ∧ r.value.half ≤ 32*A ∧
  r.value.last ≤ 32*A ∧ r.value.exponent ≤ 32*A ∧
  r.charge ≤ 65536*A^2 := by
  intro d u t
  refine ⟨strict_finite_retained_plan_value d u t,rfl,?_⟩
  rw [strict_finite_retained_plan_value]
  have hg := strict_gram_uniform_grid_size d u (t+2)
  have hp := gaussian_optimized_precision_envelope (strictGramUniformGrid d u (t+2)) u (t+(d+1).size+4)
  refine ⟨hg.1,hg.2.1,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,?_,retained_plan_charge d u t⟩
  have hk : (strictGramUniformGrid d u (t+2)+1).size ≤ strictGramUniformGrid d u (t+2)+1 :=
    Nat.size_le.mpr Nat.lt_two_pow_self
  dsimp only [strictFiniteRetainedPlanReference,gaussianOptimizedPrecisions,strictFiniteRetainedA]
  omega

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
