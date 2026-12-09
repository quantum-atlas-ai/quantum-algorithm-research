import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HermitianNativeSplitSource
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ConvexModel
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis

/-! # A legitimate exact-word gap family for the actual locator schedule

This connects the known small-profile-gap risk to the current native scanner,
not to an oracle-query or all-algorithm lower bound. Counts are candidate-list
and Horner coefficient visits. No candidate scan is executed by these proofs.
The same exact words also pass the existing convex-source route.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped BigOperators

/-- The single finite input packet used by both semantics and execution. -/
def noisyLocatorGapWords (b : ℚ) : List GaussianRat :=
  [((1-b)/2,0),(b,0),((1-b)/2,0)]

def noisyLocatorGapKappa (b : ℚ) : ℚ := b*(1-b)

def noisyLocatorGapRealInput (b : ℚ) : Fin 3 → ℚ :=
  fun i => ((noisyLocatorGapWords b).getD i.val gzero).1

/-- A compact actual binary-word encoding for b=2^-q; all imaginary words vanish. -/
def noisyLocatorGapArray (q : ℕ) : GaussianDyadicArray 2 :=
  ⟨q+1,Vector.ofFn (fun i : Fin 3 =>
    if i.val=1 then (2,0) else (((2^q-1:ℕ):ℤ),0))⟩

theorem noisy_locator_gap_array_payload (q : ℕ) (hq : 1≤q) :
    gaussianArrayPayload (noisyLocatorGapArray q)≤3*q+9+(q+1).size := by
  have hw : (2^q-1:ℕ).size≤q+1 := by
    simpa only [Nat.size_pow] using Nat.size_le_size (Nat.sub_le ((2:ℕ)^q) 1)
  have hcast : ((2^q-1:ℕ):ℤ)=(2:ℤ)^q-1 := by
    rw [Nat.cast_sub (one_le_pow₀ (by norm_num : (1:ℕ)≤2))]
    norm_num
  have hwI : ((2:ℤ)^q-1).natAbs.size≤q+1 := by
    rw [←hcast,Int.natAbs_natCast]
    exact hw
  norm_num [noisyLocatorGapArray,gaussianArrayPayload,Fin.sum_univ_succ,Int.natAbs_natCast]
  have htwo : (2:ℕ).size=2 := by decide
  omega

/-- Exact QQ word decoding, including the Nat-subtraction cast condition.
This is the SAME input packet, not a source with equivalent norms alone. -/
theorem noisy_locator_gap_array_words (q : ℕ) (i : Fin 3) :
    ((((noisyLocatorGapArray q).coefficients[i.val].1:ℚ)/(2:ℚ)^(q+1)),
      (((noisyLocatorGapArray q).coefficients[i.val].2:ℚ)/(2:ℚ)^(q+1)))=
      (noisyLocatorGapWords (1/(2:ℚ)^q)).getD i.val gzero := by
  have hnat : 1≤(2:ℕ)^q := one_le_pow₀ (by norm_num)
  have hc : ((2^q-1:ℕ):ℚ)=(2:ℚ)^q-1 := by
    rw [Nat.cast_sub hnat]
    norm_num
  have hcI : (((2^q-1:ℕ):ℤ):ℚ)=(2:ℚ)^q-1 := by
    simpa only [Int.cast_natCast] using hc
  have hp : (2:ℚ)^q≠0 := by positivity
  have he : (((2^q-1:ℕ):ℤ):ℚ)/(2:ℚ)^(q+1)=(1-1/(2:ℚ)^q)/2 := by
    rw [hcI,pow_succ]
    field_simp [hp]
  have hm : (2:ℚ)/(2:ℚ)^(q+1)=1/(2:ℚ)^q := by
    rw [pow_succ]
    field_simp [hp]
  fin_cases i
  · change ((((2^q-1:ℕ):ℤ):ℚ)/(2:ℚ)^(q+1),(0:ℚ)/(2:ℚ)^(q+1))=((1-1/(2:ℚ)^q)/2,0)
    exact Prod.ext he (by simp)
  · change ((2:ℚ)/(2:ℚ)^(q+1),(0:ℚ)/(2:ℚ)^(q+1))=(1/(2:ℚ)^q,0)
    exact Prod.ext hm (by simp)
  · change ((((2^q-1:ℕ):ℤ):ℚ)/(2:ℚ)^(q+1),(0:ℚ)/(2:ℚ)^(q+1))=((1-1/(2:ℚ)^q)/2,0)
    exact Prod.ext he (by simp)

noncomputable section

def noisyLocatorGapHalf (b : ℚ) : Fin 2 → ℂ :=
  ![(((1-(b:ℝ)^2)/2:ℝ):ℂ),(((1-(b:ℝ))^2/4:ℝ):ℂ)]

private theorem family_eval (b : ℚ) (z : ℂ) :
    (dataPolynomial (noisyLocatorGapWords b)).eval z=
      ((1-(b:ℂ))/2)+z*((b:ℂ)+z*((1-(b:ℂ))/2)) := by
  simp [noisyLocatorGapWords,dataPolynomial_cons,gaussianRatComplex]
  left;ring

private theorem family_circle_eval (b : ℚ) (z : ℂ) (hz : ‖z‖=1) :
    (dataPolynomial (noisyLocatorGapWords b)).eval z=
      z*(((b:ℝ)+(1-(b:ℝ))*z.re:ℝ):ℂ) := by
  have hxy : z.re^2+z.im^2=1 := by
    have hh := Complex.sq_norm z
    rw [hz] at hh
    simp only [Complex.normSq_apply,one_pow] at hh
    nlinarith
  rw [family_eval]
  apply Complex.ext <;>
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.sub_re,Complex.sub_im,
      Complex.ratCast_re,Complex.ratCast_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.one_re,Complex.one_im,mul_zero,sub_zero,zero_add]
  · linear_combination (-(1-(b:ℝ))/2)*hxy
  · ring

private theorem family_profile (b : ℚ) (z : ℂ) (hz : ‖z‖=1) :
    (complexLaurentEval (noisyLocatorGapHalf b) z).re=
      (1-(b:ℝ))/2*(1+(b:ℝ)+(1-(b:ℝ))*z.re) := by
  rw [complex_laurent_pair_eval,Fin.sum_univ_two]
  norm_num only [Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one,
    one_ne_zero,ite_true,ite_false,zpow_one,zpow_neg_one]
  have hi : z⁻¹=star z := Complex.inv_eq_conj hz
  rw [hi]
  change (((((1-(b:ℝ)^2)/2:ℝ):ℂ)+
    ((((1-(b:ℝ))^2/4:ℝ):ℂ)*z+star (((1-(b:ℝ))^2/4:ℝ):ℂ)*star z))).re=_
  have hs : star (((1-(b:ℝ))^2/4:ℝ):ℂ)=(((1-(b:ℝ))^2/4:ℝ):ℂ) := by
    simp only [Complex.star_def,Complex.conj_ofReal]
  rw [hs]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.star_def,Complex.conj_re]
  ring

/-- Original finite source class, not merely a polynomial with norm at most one.
The original polynomial is the SAME packet's dataPolynomial. -/
theorem noisy_locator_gap_family (b : ℚ) (hb : 0<b) (hbhalf : b≤1/2) :
    let xs := noisyLocatorGapWords b
    let P := dataPolynomial xs
    let h := noisyLocatorGapHalf b
    let κ := noisyLocatorGapKappa b
    xs.length=3 ∧ P.natDegree≤2 ∧ 0<κ ∧ κ≤1 ∧ (h 0).im=0 ∧
    (∑ i : Fin 3, ‖P.coeff i.val-gaussianRatComplex (xs.getD i.val gzero)‖)=0 ∧
    noisyPacketMass 2 xs=1 ∧
    (∀ z : ℂ, ‖z‖=1 →
      ‖P.eval z‖^2+‖z-1‖^2*(complexLaurentEval h z).re=1 ∧
      (κ:ℝ)≤(complexLaurentEval h z).re ∧ (complexLaurentEval h z).re≤1) ∧
    (complexLaurentEval h (-1)).re=(κ:ℝ) ∧ (complexLaurentEval h 1).re=1-(b:ℝ) := by
  dsimp only
  have hbR : (0:ℝ)<b := by exact_mod_cast hb
  have hpos : 0<noisyLocatorGapKappa b := by
    exact mul_pos hb (by linarith)
  have hupper : noisyLocatorGapKappa b≤1 := by dsimp [noisyLocatorGapKappa];nlinarith
  have hdeg : (dataPolynomial (noisyLocatorGapWords b)).natDegree≤2 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [dataPolynomial_coeff,List.getD_eq_default _ gzero (by simp only [noisyLocatorGapWords,List.length_cons,List.length_nil];omega),complex_gzero]
  have ha : 0≤(1-b)/2 := by linarith
  have hmass : noisyPacketMass 2 (noisyLocatorGapWords b)=1 := by
    norm_num [noisyPacketMass,Fin.sum_univ_succ,noisyLocatorGapWords,abs_of_nonneg ha,abs_of_nonneg hb.le]
    ring
  refine ⟨rfl,hdeg,hpos,hupper,?_,?_,hmass,?_,?_,?_⟩
  · change ((((1-(b:ℝ)^2)/2:ℝ):ℂ)).im=0
    rfl
  · simp only [dataPolynomial_coeff,sub_self,norm_zero,Finset.sum_const_zero]
  · intro z hz
    have hxy : z.re^2+z.im^2=1 := by
      have hh := Complex.sq_norm z
      rw [hz] at hh
      simp only [Complex.normSq_apply,one_pow] at hh
      nlinarith
    have hx : -1≤z.re ∧ z.re≤1 := by
      apply abs_le.mp
      simpa only [hz] using Complex.abs_re_le_norm z
    have hn : ‖(dataPolynomial (noisyLocatorGapWords b)).eval z‖^2=
        ((b:ℝ)+(1-(b:ℝ))*z.re)^2 := by
      rw [family_circle_eval b z hz,norm_mul,hz,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have hd : ‖z-1‖^2=2-2*z.re := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero]
      linear_combination hxy
    rw [family_profile b z hz]
    refine ⟨?_,?_,?_⟩
    · rw [hn,hd];ring
    · dsimp [noisyLocatorGapKappa];push_cast
      nlinarith [mul_nonneg (sq_nonneg (1-(b:ℝ))) (show 0≤1+z.re by linarith)]
    · have h : (1-(b:ℝ))/2*(1+(b:ℝ)+(1-(b:ℝ))*z.re)≤1-(b:ℝ) := by
        nlinarith [mul_nonneg (sq_nonneg (1-(b:ℝ))) (show 0≤1-z.re by linarith)]
      linarith
  · rw [family_profile b (-1) (by norm_num)]
    norm_num [noisyLocatorGapKappa]
    ring
  · rw [family_profile b 1 (by norm_num)]
    norm_num

/-- Actual executable source-noise control for this family. -/
theorem noisy_locator_gap_gamma (b ρ : ℚ) (hb : 0<b) (hbhalf : b≤1/2) :
    noisyProfileNativeGamma (noisyLocatorGapWords b) 2 1 ρ 0=36*ρ := by
  have hm := (noisy_locator_gap_family b hb hbhalf).2.2.2.2.2.2.1
  norm_num [noisyProfileNativeGamma,hm,Nat.choose];ring

/-- The exact same words pass the EXISTING convex-source program. This is not
an optimization of the noisy scanner and is not valid for arbitrary true noisy P. -/
theorem noisy_locator_gap_convex (b : ℚ) (hb : 0<b) (hbhalf : b≤1/2) :
    convexInput (noisyLocatorGapRealInput b)=dataPolynomial (noisyLocatorGapWords b) ∧
    convexAccept (noisyLocatorGapRealInput b)=true ∧
    convexRootLocator (noisyLocatorGapRealInput b)=some 1 := by
  have ha : 0<(1-b)/2 := by linarith
  have hclass : (∀ i : Fin 3, 0≤noisyLocatorGapRealInput b i) ∧
      (∑ i : Fin 3, noisyLocatorGapRealInput b i)=1 ∧
      0<noisyLocatorGapRealInput b 0 ∧ 0<noisyLocatorGapRealInput b 1 := by
    refine ⟨?_,?_,?_,?_⟩
    · intro i;fin_cases i <;> norm_num [noisyLocatorGapRealInput,noisyLocatorGapWords] <;> linarith
    · norm_num [noisyLocatorGapRealInput,noisyLocatorGapWords,Fin.sum_univ_succ];ring
    · exact ha
    · exact hb
  refine ⟨?_,?_,?_⟩
  · simp [convexInput,noisyLocatorGapRealInput,noisyLocatorGapWords,Fin.sum_univ_succ,dataPolynomial_cons,gaussianRatComplex]
    ring
  · simp only [convexAccept,decide_eq_true_eq];exact hclass
  · simp [convexRootLocator,convexAccept,hclass]

/-- Even before Gamma admissibility, the same native source grid retains a
true-gap dependence whenever the original locator control satisfies rho<=1. -/
theorem noisy_locator_gap_raw_grid (b ρ : ℚ) (hb : 0<b) (hbhalf : b≤1/2)
    (hρ : 0<ρ) (hρ1 : ρ≤1) (k s v : ℕ) :
    let κ := noisyLocatorGapKappa b
    let out := noisyProfileNativeSplitCompletion (noisyLocatorGapWords b) 2 1 κ 1 ρ 0 k s v
    Nat.ceil (2/κ)≤out.run.previous.source.locator.gridSize := by
  dsimp only
  let κ := noisyLocatorGapKappa b
  have hκ := (noisy_locator_gap_family b hb hbhalf).2.2.1
  have hden : κ*ρ≤κ := by nlinarith
  have hratio : (2:ℚ)/κ≤2/(κ*ρ) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos hκ hρ) hden
  change Nat.ceil ((2:ℚ)/κ)≤Nat.ceil (2*1/(κ*ρ))
  simpa only [mul_one] using Nat.ceil_mono hratio

/-- Schedule lower bound of the SAME source prefix used by the new counted
completion. No success of the later tail, distinct-point, host-time or oracle
query interpretation is asserted. The valid original family is proved above. -/
theorem noisy_locator_gap_source_counts (b ρ : ℚ) (hb : 0<b) (hbhalf : b≤1/2) (hρ : 0<ρ)
    (hΓ : noisyProfileNativeGamma (noisyLocatorGapWords b) 2 1 ρ 0≤noisyLocatorGapKappa b/2)
    (k s v : ℕ) :
    let κ := noisyLocatorGapKappa b
    let out := noisyProfileNativeSplitCompletion (noisyLocatorGapWords b) 2 1 κ 1 ρ 0 k s v
    let loc := out.run.previous.source.locator
    let G := noisyCircleGridSize κ 1 ρ
    let L := Nat.ceil (144/κ^2)
    loc=countedNoisyContactLocator (noisyLocatorGapWords b) κ 1 ρ ∧
    loc.gridSize=G ∧ L≤loc.gridSize ∧ loc.sampleVisits=4*G+2 ∧
    loc.hornerCoefficientVisits=3*(4*G+2) ∧
    4*L+2≤loc.sampleVisits ∧ 3*(4*L+2)≤loc.hornerCoefficientVisits ∧
    ‖gaussianRatComplex loc.selected‖=1 ∧ ‖gaussianRatComplex loc.selected-1‖<(ρ:ℝ) := by
  dsimp only
  let κ := noisyLocatorGapKappa b
  obtain ⟨hlen,hdeg,hκ,hκB,hzero,hnoise,hmass,hcircle,hsharp0,hsharp1⟩ := noisy_locator_gap_family b hb hbhalf
  have hbound : ρ≤κ/72 := by rw [noisy_locator_gap_gamma b ρ hb hbhalf] at hΓ;dsimp [κ];linarith
  have hρ1 : ρ≤1 := by dsimp [κ] at hbound;linarith
  have hratio : (144:ℚ)/κ^2≤2/(κ*ρ) := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hκ) (mul_pos hκ hρ)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hbound hκ.le]
  have hgrid : Nat.ceil ((144:ℚ)/κ^2)≤noisyCircleGridSize κ 1 ρ := by
    simpa only [noisyCircleGridSize,mul_one] using Nat.ceil_mono hratio
  have hc := counted_noisy_contact_locator_polynomial_correct 2 1 (noisyLocatorGapWords b) κ 1 ρ 0
    (dataPolynomial (noisyLocatorGapWords b)) 1 (fun z => (complexLaurentEval (noisyLocatorGapHalf b) z).re)
    hlen (by decide) (by decide) hκ hκB hρ hρ1 (by norm_num) hdeg (by norm_num)
    (by rw [hnoise];norm_num) (fun z hz => by simpa only [show 2*1=2 by decide] using (hcircle z hz).1)
    (by intro z hz;simpa only [Rat.cast_one] using (hcircle z hz).2) (by simp;positivity)
  obtain ⟨hG,hvisits,hhorner,hunit,hnear⟩ := hc
  refine ⟨rfl,hG,hgrid,hvisits,hhorner,?_,?_,hunit,hnear⟩
  · change 4*Nat.ceil ((144:ℚ)/κ^2)+2≤(countedNoisyContactLocator (noisyLocatorGapWords b) κ 1 ρ).sampleVisits
    rw [hvisits];omega
  · change 3*(4*Nat.ceil ((144:ℚ)/κ^2)+2)≤(countedNoisyContactLocator (noisyLocatorGapWords b) κ 1 ρ).hornerCoefficientVisits
    rw [hhorner];omega

/-- The actual source-prefix schedule on compact q-bit dyadic coefficient
words. The bound concerns visits, not all integer bit/heap or oracle costs. -/
theorem noisy_locator_gap_dyadic_counts (q : ℕ) (hq : 1≤q) (ρ : ℚ) (hρ : 0<ρ)
    (hΓ : noisyProfileNativeGamma (noisyLocatorGapWords (1/(2:ℚ)^q)) 2 1 ρ 0≤
      noisyLocatorGapKappa (1/(2:ℚ)^q)/2) (k s v : ℕ) :
    let b : ℚ := 1/2^q
    let out := noisyProfileNativeSplitCompletion (noisyLocatorGapWords b) 2 1
      (noisyLocatorGapKappa b) 1 ρ 0 k s v
    144*4^q≤out.run.previous.source.locator.gridSize ∧
    576*4^q+2≤out.run.previous.source.locator.sampleVisits ∧
    1728*4^q+6≤out.run.previous.source.locator.hornerCoefficientVisits := by
  dsimp only
  let b : ℚ := 1/2^q
  let κ := noisyLocatorGapKappa b
  have hb : 0<b := by dsimp [b];positivity
  have htwo : (2:ℚ)≤2^q := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hq
  have hbhalf : b≤1/2 := by
    dsimp [b]
    exact one_div_le_one_div_of_le (by norm_num) htwo
  have hκ := (noisy_locator_gap_family b hb hbhalf).2.2.1
  have hκb : κ≤b := by dsimp [κ,noisyLocatorGapKappa];nlinarith
  have hsq : κ^2≤b^2 := pow_le_pow_left₀ hκ.le hκb 2
  have hb2 : b^2=1/(4:ℚ)^q := by
    dsimp [b]
    rw [div_pow,one_pow,←pow_mul,mul_comm q 2,pow_mul]
    norm_num
  have hratio : ((144*4^q:ℕ):ℚ)≤144/κ^2 := by
    have he : ((144*4^q:ℕ):ℚ)=144/b^2 := by
      rw [hb2]
      push_cast
      field_simp
    rw [he]
    exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hκ) hsq
  have hceil : 144*4^q≤Nat.ceil ((144:ℚ)/κ^2) := by
    calc
      _ = Nat.ceil (((144*4^q:ℕ):ℚ)) := (Nat.ceil_natCast _).symm
      _ ≤ _ := Nat.ceil_mono hratio
  obtain ⟨hid,hG,hL,hS,hH,hSL,hHL,hunit,hnear⟩ :=
    noisy_locator_gap_source_counts b ρ hb hbhalf hρ hΓ k s v
  refine ⟨hceil.trans hL,?_,?_⟩
  · nlinarith [hSL]
  · nlinarith [hHL]

/-- Nonvacuous fully specified source controls: rho=kappa/72 is positive and
has exactly Gamma=kappa/2. The compact coefficient encoding and actual prefix
counts are asserted together, without claiming full input/host/phase costs. -/
theorem noisy_locator_gap_dyadic_admissible (q : ℕ) (hq : 1≤q) (k s v : ℕ) :
    let b : ℚ := 1/2^q
    let κ := noisyLocatorGapKappa b
    let ρ := κ/72
    let out := noisyProfileNativeSplitCompletion (noisyLocatorGapWords b) 2 1 κ 1 ρ 0 k s v
    gaussianArrayPayload (noisyLocatorGapArray q)≤3*q+9+(q+1).size ∧
    0<ρ ∧ noisyProfileNativeGamma (noisyLocatorGapWords b) 2 1 ρ 0=κ/2 ∧
    144*4^q≤out.run.previous.source.locator.gridSize ∧
    576*4^q+2≤out.run.previous.source.locator.sampleVisits ∧
    1728*4^q+6≤out.run.previous.source.locator.hornerCoefficientVisits := by
  dsimp only
  let b : ℚ := 1/2^q
  let κ := noisyLocatorGapKappa b
  have hb : 0<b := by dsimp [b];positivity
  have hbhalf : b≤1/2 := by
    exact one_div_le_one_div_of_le (by norm_num)
      (by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hq)
  have hκ := (noisy_locator_gap_family b hb hbhalf).2.2.1
  have hρ : 0<κ/72 := by positivity
  have hΓ : noisyProfileNativeGamma (noisyLocatorGapWords b) 2 1 (κ/72) 0=κ/2 := by
    rw [noisy_locator_gap_gamma b (κ/72) hb hbhalf]
    ring
  have hc := noisy_locator_gap_dyadic_counts q hq (κ/72) hρ hΓ.le k s v
  exact ⟨noisy_locator_gap_array_payload q hq,hρ,hΓ,hc⟩

end
end QuantumAlgorithmResearch.QSPZeroMarginDeflation
