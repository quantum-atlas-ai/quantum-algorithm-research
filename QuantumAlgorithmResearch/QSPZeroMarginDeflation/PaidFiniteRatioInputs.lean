import QuantumAlgorithmResearch.QSPZeroMarginDeflation.PaidFiniteRatioCorrectness
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteRetainedComponents
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

private def paidRatioPrefixBudget (d k u A : ℕ) (r : StrictFiniteRatioRun d k) : Prop :=
  ∀ j : Fin (2^k), GaussianScalarBits r.half.logRun.values[j.val] (r.half.logPrecision+u+3) ∧
    GaussianScalarBits r.half.third.values[j.val] (128*A) ∧
    |(gaussianScalarDecode r.half.precision r.half.third.values[j.val]).re|≤((u+2:ℕ):ℝ)

private theorem paid_ratio_reference_prefix_budget (d k u v : ℕ) (input : GaussianDyadicArray d)
    (hfit : d+1≤2^k)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) :
    paidRatioPrefixBudget d k u (8*(k+u+v+16)) (strictFiniteRatioRun d k u v (gaussianArrayInput input)) := by
  let A := 8*(k+u+v+16)
  let b := strictFiniteRatioExpPrecision k u v
  let w := b+2*(u+1)+3
  let q := gaussianFFTPrecision k (u+1) (gaussianFFTPrecision k (u+1) w)
  let c := q+k+1
  let logs := (strictFiniteLogRun d k u q (gaussianArrayInput input)).values
  let second := gaussianDyadicFFT q k (gaussianDirectTwiddles q k) (fun j => logs[j.val])
  let bins := gaussianHalfBins k second.values
  have hE := (strict_finite_ratio_precision d k u v (gaussianArrayInput input)).1
  have hq : q≤32*A := by
    dsimp only [strictFiniteRatioRun,strictFiniteHalfRun,strictFiniteLogRun,gaussianFFTPrecision] at hE
    dsimp only [q,A,gaussianFFTPrecision]
    omega
  have hc : c≤32*A := by
    dsimp only [strictFiniteRatioRun,strictFiniteHalfRun,strictFiniteLogRun,gaussianFFTPrecision] at hE
    dsimp only [c,q,A,gaussianFFTPrecision]
    omega
  have hA : 16≤A := by dsimp [A]; omega
  have hk : k≤A := by dsimp [A]; omega
  have hu : u≤A := by dsimp [A]; omega
  have hlogCert := strict_finite_log_run_certificate d k u q (gaussianArrayInput input) hfit hP
  have hlog (j : Fin (2^k)) : GaussianScalarBits logs[j.val] (q+u+3) := by
    have he := (hlogCert.2 j).2.2.2.2
    have hn := strict_finite_log_reference_norm d k u (gaussianDyadicDecode (gaussianArrayInput input)) hP j
    have hs : 2/(2:ℝ)^q≤2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [one_le_pow₀ (by norm_num : 1≤(2:ℝ)) (n:=q)]
    push_cast at hn
    have ht := norm_le_norm_add_norm_sub (strictFiniteLogReference k (gaussianDyadicDecode (gaussianArrayInput input)) j)
      (gaussianScalarDecode q logs[j.val])
    rw [norm_sub_rev] at ht
    have hnorm : ‖gaussianScalarDecode q logs[j.val]‖≤((u+3:ℕ):ℝ) := by
      change ‖gaussianScalarDecode q logs[j.val]-strictFiniteLogReference k (gaussianDyadicDecode (gaussianArrayInput input)) j‖≤2/(2:ℝ)^q at he
      push_cast
      linarith only [ht,hn,he,hs]
    have hb := gaussian_scalar_numerator_bound q (u+3) logs[j.val] hnorm
    have hp : (2:ℕ)^q*(u+3)<2^(q+u+3) := by
      calc
        _ < 2^q*2^(u+3) := Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by positivity)
        _ = _ := by simp only [← pow_add,Nat.add_assoc]
    exact ⟨Nat.size_le.mpr (hb.1.trans_lt hp),Nat.size_le.mpr (hb.2.trans_lt hp)⟩
  have hs := (strict_retained_dyadic_fft_bits q k (q+u+3) logs hlog).2
  have hb := strict_retained_half_bins_bits k (q+2*k+(q+u+3)+3) second.values hs
  have ht := (strict_retained_dyadic_fft_bits c k (q+2*k+(q+u+3)+3+1) bins hb).1
  have hbound : c+2*k+(q+2*k+(q+u+3)+3+1)+3≤128*A := by omega
  intro j
  refine ⟨hlog j,?_,?_⟩
  · exact ⟨(ht j).1.trans hbound,(ht j).2.trans hbound⟩
  · have he := strict_finite_half_error d k u w (gaussianArrayInput input) hfit hP j
    have hsmall : 1/(2:ℝ)^w≤1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
    have hr := gaussian_real_abs_transfer _ _ ((u:ℝ)+1) 1
      (strict_finite_half_real_bound d k u (gaussianDyadicDecode (gaussianArrayInput input)) hP j) (he.trans hsmall)
    exact hr.trans (by push_cast; linarith)

private theorem paid_ratio_budget_transport (d k l u A : ℕ) (r : StrictFiniteRatioRun d k) (s : StrictFiniteRatioRun d l)
    (hk : k=l) (h : HEq r s) (hs : paidRatioPrefixBudget d l u A s) : paidRatioPrefixBudget d k u A r := by
  subst l
  simpa only [eq_of_heq h] using hs

/-- These are the actual log and half words; no caller work certificate is used. -/
theorem paid_finite_ratio_actual_prefix_budget (d u t : ℕ) (input : GaussianDyadicArray d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) :
    let r := paidFiniteRatioRun d u t input
    let A := paidFiniteRatioA d u t
    ∀ j : Fin (2^(paidFiniteRatioPlan d u t).value.k),
      GaussianScalarBits r.previous.half.logRun.values[j.val] (r.previous.half.logPrecision+u+3) ∧
      GaussianScalarBits r.previous.half.third.values[j.val] (128*A) ∧
      |(gaussianScalarDecode r.previous.half.precision r.previous.half.third.values[j.val]).re|≤((u+2:ℕ):ℝ) := by
  let k := strictFiniteRatioGrid d u t
  have hg := strict_finite_ratio_grid_size d u t
  have hfit : d+1≤2^k := by
    have hf : 2*d<2^k := hg.2.1
    omega
  have hs := paid_ratio_reference_prefix_budget d k u (t+2) input hfit hP
  have hk : (paidFiniteRatioPlan d u t).value.k=k := congrArg GaussianParameterValues.k (paid_finite_ratio_plan_value d u t)
  have he : 8*(k+u+(t+2)+16)=paidFiniteRatioA d u t := by dsimp [paidFiniteRatioA,k]; omega
  rw [he] at hs
  exact paid_ratio_budget_transport d _ k u _ _ _ hk (paid_finite_ratio_core_erasure d u t input) hs

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
