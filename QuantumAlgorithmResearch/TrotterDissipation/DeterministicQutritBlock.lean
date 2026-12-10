module

public import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutritBasic
public import Qatlib.Concepts.MbqcFlow.FlowDecision.QuadraticTraceDistance
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MbqcFlow.FlowDecision

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutrit
open Matrix
open scoped ComplexOrder

def errorBlock (X R : ℝ) (Z : ℂ) : Operator 3 :=
  !![(X:ℂ), Z, 0; star Z, (-X-R:ℂ), 0; 0, 0, (R:ℂ)]

private theorem arrow_posSemidef (a b c : ℝ) (z : ℂ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : ‖z‖^2 ≤ a*b) :
    (!![(a:ℂ),z,0;star z,(b:ℂ),0;0,0,(c:ℂ)] : Operator 3).PosSemidef := by
  by_cases ha0 : a = 0
  · have hz : z = 0 := by
      have hn : ‖z‖=0 := by nlinarith [norm_nonneg z]
      exact norm_eq_zero.mp hn
    subst a
    subst z
    convert Matrix.PosSemidef.diagonal (d := ![(0:ℂ),(b:ℂ),(c:ℂ)]) ?_ using 1
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
    · intro i
      fin_cases i
      · norm_num
      · change (0:ℂ) ≤ (b:ℂ)
        exact_mod_cast hb
      · change (0:ℂ) ≤ (c:ℂ)
        exact_mod_cast hc
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hs : (Real.sqrt a)^2 = a := Real.sq_sqrt ha
  have hsn : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hap)
  have hsnc : (Real.sqrt a : ℂ) ≠ 0 := by exact_mod_cast hsn
  have htail : 0 ≤ b-‖z‖^2/a := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ hap).mpr (by nlinarith)
  let v : Qatlib.Foundations.PureStateMath.QState (Fin 3) := ![(Real.sqrt a:ℂ),star z/(Real.sqrt a:ℂ),0]
  have hd : (Matrix.diagonal ![(0:ℂ),((b-‖z‖^2/a:ℝ):ℂ),(c:ℂ)]).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i
    · norm_num
    · change (0:ℂ) ≤ ((b-‖z‖^2/a:ℝ):ℂ)
      exact_mod_cast htail
    · change (0:ℂ) ≤ (c:ℂ)
      exact_mod_cast hc
  have hsC : (Real.sqrt a:ℂ)^2 = (a:ℂ) := by exact_mod_cast hs
  have hzC : star z*z = ((‖z‖^2 : ℝ):ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hp := (outerProduct_posSemidef v).add hd
  convert hp using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [v, outerProduct_apply, Matrix.diagonal, hsnc]
  · simpa only [pow_two] using hsC.symm
  · field_simp
  · rw [div_mul_div_comm]
    change (b:ℂ) = star z*z/((Real.sqrt a:ℂ)*(Real.sqrt a:ℂ))+
      ((b:ℂ)-((‖z‖:ℝ):ℂ)^2/(a:ℂ))
    rw [hzC, ← pow_two, hsC]
    push_cast
    ring

private theorem eigen_bounds_of_shift_psd (A : Operator 3) (hA : A.IsHermitian)
    (δ : ℝ) (hp : (((δ:ℂ) • (1:Operator 3))+A).PosSemidef)
    (hn : (((δ:ℂ) • (1:Operator 3))-A).PosSemidef) :
    ∀ i, -δ ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ δ := by
  intro i
  let v : Fin 3 → ℂ := ⇑(hA.eigenvectorBasis i)
  have hnorm : star v ⬝ᵥ v = (1:ℂ) := by
    have hi : inner ℂ (hA.eigenvectorBasis i) (hA.eigenvectorBasis i) = (1:ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, hA.eigenvectorBasis.norm_eq_one]
      norm_num
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hi
    exact hi
  have hval : (star v ⬝ᵥ A*ᵥv).re = hA.eigenvalues i := (hA.eigenvalues_eq i).symm
  have hpv := hp.re_dotProduct_nonneg v
  have hnv := hn.re_dotProduct_nonneg v
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, hnorm, mul_one] at hpv hnv
  change 0 ≤ ((δ:ℂ)+(star v ⬝ᵥ A*ᵥv)).re at hpv
  change 0 ≤ ((δ:ℂ)-(star v ⬝ᵥ A*ᵥv)).re at hnv
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, hval] at hpv hnv
  constructor <;> linarith

private theorem three_abs_le (x y z δ : ℝ) (hs : x+y+z=0)
    (hx : -δ ≤ x ∧ x ≤ δ) (hy : -δ ≤ y ∧ y ≤ δ) (hz : -δ ≤ z ∧ z ≤ δ) :
    (1/2:ℝ)*(|x|+|y|+|z|) ≤ δ := by
  rcases le_total 0 x with h0 | h0 <;>
    rcases le_total 0 y with h1 | h1 <;>
    rcases le_total 0 z with h2 | h2
  all_goals first | rw [abs_of_nonneg h0] | rw [abs_of_nonpos h0]
  all_goals first | rw [abs_of_nonneg h1] | rw [abs_of_nonpos h1]
  all_goals first | rw [abs_of_nonneg h2] | rw [abs_of_nonpos h2]
  all_goals linarith [hx.1,hx.2,hy.1,hy.2,hz.1,hz.2]

private theorem half_traceNorm_le_of_shift_psd (A : Operator 3) (hA : A.IsHermitian)
    (ht : A.trace = 0) (δ : ℝ) (hp : (((δ:ℂ) • (1:Operator 3))+A).PosSemidef)
    (hn : (((δ:ℂ) • (1:Operator 3))-A).PosSemidef) :
    (1/2:ℝ)*A.traceNorm ≤ δ := by
  have hb := eigen_bounds_of_shift_psd A hA δ hp hn
  have hs : hA.eigenvalues 0+hA.eigenvalues 1+hA.eigenvalues 2 = 0 := by
    have he := hA.trace_eq_sum_eigenvalues
    rw [ht] at he
    have hr := congrArg Complex.re he
    simpa [Fin.sum_univ_succ, add_assoc] using hr.symm
  rw [Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues hA]
  rw [Fin.sum_univ_three]
  exact three_abs_le _ _ _ δ hs (hb 0) (hb 1) (hb 2)

private theorem errorBlock_hermitian (X R : ℝ) (Z : ℂ) : (errorBlock X R Z).IsHermitian := by
  change (errorBlock X R Z)ᴴ = errorBlock X R Z
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [errorBlock, Matrix.conjTranspose_apply]

private theorem errorBlock_trace (X R : ℝ) (Z : ℂ) : (errorBlock X R Z).trace = 0 := by
  simp [errorBlock, Matrix.trace, Fin.sum_univ_three]
  ring

private theorem nonneg_pair_of_sum_mul (a b : ℝ) (hs : 0 ≤ a+b) (hp : 0 ≤ a*b) :
    0 ≤ a ∧ 0 ≤ b := by
  constructor
  · by_contra h
    have ha : a < 0 := lt_of_not_ge h
    have hb : 0 < b := by linarith
    exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos ha hb)
  · by_contra h
    have hb : b < 0 := lt_of_not_ge h
    have ha : 0 < a := by linarith
    exact (not_lt_of_ge hp) (mul_neg_of_pos_of_neg ha hb)

theorem block_half_traceNorm_le (X R δ : ℝ) (Z : ℂ) (hR : 0 ≤ R) (hRδ : R ≤ δ)
    (hres : 0 ≤ δ^2-δ*R-X^2-R*X-‖Z‖^2) :
    (1/2:ℝ)*(errorBlock X R Z).traceNorm ≤ δ := by
  have hδ : 0 ≤ δ := hR.trans hRδ
  have hprod : ‖Z‖^2 ≤ (δ+X)*(δ-X-R) := by nlinarith
  have hd := nonneg_pair_of_sum_mul (δ+X) (δ-X-R)
    (by linarith) ((sq_nonneg ‖Z‖).trans hprod)
  have hp : (((δ:ℂ) • (1:Operator 3))+errorBlock X R Z).PosSemidef := by
    have h := arrow_posSemidef (δ+X) (δ-X-R) (δ+R) Z hd.1 hd.2 (by linarith) hprod
    convert h using 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [errorBlock, Matrix.one_apply, Matrix.smul_apply]
    all_goals ring
  have hn : (((δ:ℂ) • (1:Operator 3))-errorBlock X R Z).PosSemidef := by
    have hprod' : ‖-Z‖^2 ≤ (δ-X)*(δ+X+R) := by
      rw [norm_neg]
      nlinarith [mul_nonneg hδ hR]
    have h := arrow_posSemidef (δ-X) (δ+X+R) (δ-R) (-Z)
      (by linarith [hd.2]) (by linarith [hd.1]) (by linarith) hprod'
    convert h using 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [errorBlock, Matrix.one_apply, Matrix.smul_apply]
    all_goals ring
  exact half_traceNorm_le_of_shift_psd (errorBlock X R Z) (errorBlock_hermitian X R Z)
    (errorBlock_trace X R Z) δ hp hn

private theorem star_dotProduct_mass (v : Qatlib.Foundations.PureStateMath.QState (Fin 3)) :
    star v ⬝ᵥ v = ((∑ i : Fin 3, ‖v i‖^2 : ℝ):ℂ) := by
  rw [dotProduct, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  change star (v i)*v i = ((‖v i‖^2 : ℝ):ℂ)
  have h : ((Complex.normSq (v i):ℝ):ℂ) = star (v i)*v i := Complex.normSq_eq_conj_mul_self
  simpa only [Complex.normSq_eq_norm_sq] using h.symm

private theorem half_traceNorm_ge_of_eigenvector (A : Operator 3) (ht : A.trace = 0)
    (δ : ℝ) (hδ : 0 ≤ δ) (v : Qatlib.Foundations.PureStateMath.QState (Fin 3)) (hm : 0 < ∑ i : Fin 3, ‖v i‖^2)
    (hv : A*ᵥv = ((-δ:ℝ):ℂ) • v) : δ ≤ (1/2:ℝ)*A.traceNorm := by
  have hb := abs_quadratic_re_le_mass_half_traceNorm A ht v
  rw [hv, dotProduct_smul, star_dotProduct_mass] at hb
  have hh : δ*(∑ i : Fin 3, ‖v i‖^2) ≤
      (∑ i : Fin 3, ‖v i‖^2)*((1/2:ℝ)*A.traceNorm) := by
    simpa only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero, abs_mul, abs_neg, abs_of_nonneg hδ, abs_of_pos hm] using hb
  exact le_of_mul_le_mul_left (by simpa only [mul_comm] using hh) hm

theorem block_half_traceNorm_eq (X R δ : ℝ) (Z : ℂ) (hR : 0 ≤ R) (hRδ : R < δ)
    (hres : δ^2-δ*R-X^2-R*X-‖Z‖^2 = 0) :
    (1/2:ℝ)*(errorBlock X R Z).traceNorm = δ := by
  apply le_antisymm (block_half_traceNorm_le X R δ Z hR hRδ.le (by linarith))
  have hδ : 0 < δ := hR.trans_lt hRδ
  have hprod : ‖Z‖^2 = (δ+X)*(δ-X-R) := by nlinarith
  have hd := nonneg_pair_of_sum_mul (δ+X) (δ-X-R)
    (by linarith) (by rw [← hprod]; exact sq_nonneg _)
  by_cases hs0 : δ+X = 0
  · have hX : X = -δ := by linarith
    have hZ : Z = 0 := by
      apply norm_eq_zero.mp
      nlinarith [norm_nonneg Z]
    subst Z
    apply half_traceNorm_ge_of_eigenvector (errorBlock X R 0) (errorBlock_trace X R 0)
      δ hδ.le (![1,0,0] : Qatlib.Foundations.PureStateMath.QState (Fin 3))
    · norm_num [Fin.sum_univ_three, Matrix.cons_val]
    · ext i
      fin_cases i <;>
        simp [errorBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hX]
  · have hs : 0 < δ+X := lt_of_le_of_ne hd.1 (Ne.symm hs0)
    let v : Qatlib.Foundations.PureStateMath.QState (Fin 3) := ![-Z,((δ+X:ℝ):ℂ),0]
    have hm : 0 < ∑ i : Fin 3, ‖v i‖^2 := by
      simp only [v, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        norm_neg, norm_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        add_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_pos_of_pos hs, sq_nonneg ‖Z‖]
    have hzC : (starRingEnd ℂ) Z*Z = ((‖Z‖^2 : ℝ):ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hprodC : ((‖Z‖^2 : ℝ):ℂ) = ((δ+X:ℝ):ℂ)*((δ-X-R:ℝ):ℂ) := by
      exact_mod_cast hprod
    have hv : errorBlock X R Z*ᵥv = ((-δ:ℝ):ℂ) • v := by
      ext i
      fin_cases i
      · norm_num [errorBlock, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val,
          Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
        ring
      · norm_num [errorBlock, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val]
        rw [hzC,hprodC]
        push_cast
        ring
      · simp [errorBlock, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    exact half_traceNorm_ge_of_eigenvector (errorBlock X R Z) (errorBlock_trace X R Z)
      δ hδ.le v hm hv


end QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutrit
