import Qatlib.Concepts.GramQueryCore.GammaDuality.FilteredGamma2Optimization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FrequencyGuard
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectRitzData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectEntryData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectRitz
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FrequencyRitzThreshold
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1CosWord
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SignedThreshold
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGSignedExpression
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGSignedLowWord
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSplice
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GramQueryCore.GammaDuality
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Actual raw-frequency integer and threshold access to the original Ritz entries. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1CosWordProgram q1FrequencyRitzPrefix q1FrequencyRitzPrefix0

private theorem eg_cos_square_gap (N : ℕ) [NeZero N] (k : Fin N) (hk : k ≠ 0) :
    4/(N:ℝ)^2 ≤ 1-(q1AliasCos N k)^2 := by
  have hs := q1_frequency_sin_lower N k hk
  have hN : (0:ℝ)<N := by exact_mod_cast NeZero.pos N
  have hs0 : 0 ≤ Real.sin (Real.pi*(k.val:ℝ)/(N:ℝ)) :=
    (by positivity : (0:ℝ) ≤ 2/(N:ℝ)).trans hs
  have hs2 := mul_le_mul hs hs (by positivity : (0:ℝ)≤2/(N:ℝ)) hs0
  have htr := Real.sin_sq_add_cos_sq (Real.pi*(k.val:ℝ)/(N:ℝ))
  change _ + (q1AliasCos N k)^2 = 1 at htr
  have he : (2/(N:ℝ))*(2/(N:ℝ)) = 4/(N:ℝ)^2 := by ring
  rw [he] at hs2
  nlinarith

private theorem eg_signed_bounds (c : ℝ) (e : Fin 2) (hc : -1≤c ∧ c≤1) :
    -1≤q1NodalSignedCos c e ∧ q1NodalSignedCos c e≤1 := by
  unfold q1NodalSignedCos
  split_ifs <;> constructor <;> linarith

private theorem eg_signed_square (c : ℝ) (e : Fin 2) :
    (q1NodalSignedCos c e)^2 = c^2 := by
  unfold q1NodalSignedCos
  split_ifs <;> ring

private theorem eg_mu_gap_generic (x y t : ℝ) (ht : 0≤t)
    (hx : -1≤x ∧ x≤1) (hy : -1≤y ∧ y≤1)
    (hgap : 4*t≤1-x^2 ∨ 4*t≤1-y^2) :
    t ≤ (2/3:ℝ)*(4-x-y-2*x*y) := by
  rcases hgap with hg | hg
  · have hm1 := mul_nonneg (sub_nonneg.mpr hx.2) (by linarith : 0≤1+y)
    have hm2 := mul_nonneg (sub_nonneg.mpr hy.2) (by linarith : 0≤2+x)
    nlinarith [sq_nonneg (1-x)]
  · have hm1 := mul_nonneg (sub_nonneg.mpr hy.2) (by linarith : 0≤1+x)
    have hm2 := mul_nonneg (sub_nonneg.mpr hx.2) (by linarith : 0≤2+y)
    nlinarith [sq_nonneg (1-y)]

private theorem eg_g_gap_generic (A B t : ℝ)
    (hA : 0≤A ∧ A≤1) (hB : 0≤B ∧ B≤1)
    (hgap : 4*t≤A ∨ 4*t≤B) :
    t ≤ A+B-(4/3:ℝ)*A*B := by
  have hp1 := mul_nonneg hA.1 (sub_nonneg.mpr hB.2)
  have hp2 := mul_nonneg hB.1 (sub_nonneg.mpr hA.2)
  rcases hgap with hg | hg <;> nlinarith

private theorem eg_actual_gaps (N : ℕ) [NeZero N] (j l : Fin N)
    (hne : (j,l) ≠ (0,0)) :
    (∀ e : Fin 2 × Fin 2,
      1/(N:ℝ)^2 ≤ q1NodalAliasMu (q1AliasCos N j) (q1AliasCos N l) e) ∧
    1/(N:ℝ)^2 ≤ q1NodalAliasG (q1AliasCos N j) (q1AliasCos N l) := by
  have hj : -1≤q1AliasCos N j ∧ q1AliasCos N j≤1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hl : -1≤q1AliasCos N l ∧ q1AliasCos N l≤1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hnon : j ≠ 0 ∨ l ≠ 0 := by
    by_cases h : j=0
    · right
      intro hh
      exact hne (Prod.ext h hh)
    · exact Or.inl h
  have hg : 4*(1/(N:ℝ)^2)≤1-(q1AliasCos N j)^2 ∨
      4*(1/(N:ℝ)^2)≤1-(q1AliasCos N l)^2 := by
    rcases hnon with h | h
    · exact Or.inl (by simpa only [mul_one_div] using eg_cos_square_gap N j h)
    · exact Or.inr (by simpa only [mul_one_div] using eg_cos_square_gap N l h)
  constructor
  · intro e
    exact eg_mu_gap_generic _ _ _ (by positivity)
      (eg_signed_bounds _ e.1 hj) (eg_signed_bounds _ e.2 hl)
      (by simpa only [eg_signed_square] using hg)
  · have hA : 0≤1-(q1AliasCos N j)^2 ∧ 1-(q1AliasCos N j)^2≤1 := by
      constructor <;> nlinarith [sq_nonneg (q1AliasCos N j)]
    have hB : 0≤1-(q1AliasCos N l)^2 ∧ 1-(q1AliasCos N l)^2≤1 := by
      constructor <;> nlinarith [sq_nonneg (q1AliasCos N l)]
    exact eg_g_gap_generic _ _ _ hA hB hg


private theorem es_mul_error (x₁ x₂ y₁ y₂ M₁ M₂ e₁ e₂ : ℝ)
    (hx₁ : |x₁| ≤ M₁) (hy₂ : |y₂| ≤ M₂)
    (hx : |x₁-x₂|≤e₁) (hy : |y₁-y₂|≤e₂)
    (hM₁ : 0≤M₁) (he₁ : 0≤e₁) :
    |x₁*y₁-x₂*y₂|≤M₁*e₂+M₂*e₁ := by
  have hid : x₁*y₁-x₂*y₂=x₁*(y₁-y₂)+(x₁-x₂)*y₂ := by ring
  rw [hid]
  have h1 : |x₁*(y₁-y₂)|≤M₁*e₂ := by
    rw [abs_mul]
    exact mul_le_mul hx₁ hy (abs_nonneg _) hM₁
  have h2 : |(x₁-x₂)*y₂|≤e₁*M₂ := by
    rw [abs_mul]
    exact mul_le_mul hx hy₂ (abs_nonneg _) he₁
  linarith [abs_add_le (x₁*(y₁-y₂)) ((x₁-x₂)*y₂)]

private theorem es_signed_bounds (c : ℝ) (e : Fin 2) (hc : -1≤c ∧ c≤1) :
    -1≤q1NodalSignedCos c e ∧ q1NodalSignedCos c e≤1 := by
  unfold q1NodalSignedCos
  split_ifs <;> constructor <;> linarith

private theorem es_signed_error (c c' η : ℝ) (e : Fin 2) (hc : |c'-c|≤η) :
    |q1NodalSignedCos c' e-q1NodalSignedCos c e|≤η := by
  unfold q1NodalSignedCos
  split_ifs
  · exact hc
  · simpa only [neg_sub_neg,abs_sub_comm] using hc

private theorem es_mu_v_lipschitz (c d c' d' η : ℝ)
    (hc : -1≤c ∧ c≤1) (hd : -1≤d ∧ d≤1)
    (hc' : -1≤c' ∧ c'≤1) (hd' : -1≤d' ∧ d'≤1)
    (hη : 0≤η) (hec : |c'-c|≤η) (hed : |d'-d|≤η) (e : Fin 2 × Fin 2) :
    |q1NodalAliasMu c' d' e-q1NodalAliasMu c d e|≤4*η ∧
    |q1NodalAliasV c' d' e-q1NodalAliasV c d e|≤η := by
  have hx := es_signed_bounds c e.1 hc
  have hy := es_signed_bounds d e.2 hd
  have hx' := es_signed_bounds c' e.1 hc'
  have hy' := es_signed_bounds d' e.2 hd'
  have hex := es_signed_error c c' η e.1 hec
  have hey := es_signed_error d d' η e.2 hed
  have hp := es_mul_error _ _ _ _ 1 1 η η (abs_le.mpr hx') (abs_le.mpr hy)
    hex hey (by norm_num) hη
  have hxerr := abs_le.mp hex
  have hyerr := abs_le.mp hey
  have hperr := abs_le.mp hp
  constructor
  · unfold q1NodalAliasMu
    dsimp only
    apply abs_le.mpr
    constructor <;> nlinarith
  · unfold q1NodalAliasV
    apply abs_le.mpr
    constructor <;> nlinarith

private theorem es_v_bounds (c d : ℝ) (hc : -1≤c ∧ c≤1) (hd : -1≤d ∧ d≤1)
    (e : Fin 2 × Fin 2) : 0≤q1NodalAliasV c d e ∧ q1NodalAliasV c d e≤1 := by
  have hx := es_signed_bounds c e.1 hc
  have hy := es_signed_bounds d e.2 hd
  have hxp : 0≤1+q1NodalSignedCos c e.1 := by linarith
  have hyp : 0≤1+q1NodalSignedCos d e.2 := by linarith
  have hp := mul_nonneg hxp hyp
  have hp' := mul_le_mul (show 1+q1NodalSignedCos c e.1≤2 by linarith)
    (show 1+q1NodalSignedCos d e.2≤2 by linarith) hyp (by norm_num : (0:ℝ)≤2)
  unfold q1NodalAliasV
  constructor <;> nlinarith

private theorem es_g_ab_lipschitz (A B A' B' η : ℝ)
    (hA : 0≤A ∧ A≤1) (hB' : 0≤B' ∧ B'≤1)
    (hη : 0≤η) (heA : |A'-A|≤2*η) (heB : |B'-B|≤2*η) :
    |(A'+B'-(4/3:ℝ)*A'*B')-(A+B-(4/3:ℝ)*A*B)|≤4*η := by
  have hca : |1-(4/3:ℝ)*A|≤1 := abs_le.mpr (by constructor <;> linarith)
  have hcb : |1-(4/3:ℝ)*B'|≤1 := abs_le.mpr (by constructor <;> linarith)
  have h1 : |(A'-A)*(1-(4/3:ℝ)*B')|≤2*η := by
    rw [abs_mul]
    have h := mul_le_mul heA hcb (abs_nonneg _) (by positivity : 0≤2*η)
    simpa only [mul_one] using h
  have h2 : |(B'-B)*(1-(4/3:ℝ)*A)|≤2*η := by
    rw [abs_mul]
    have h := mul_le_mul heB hca (abs_nonneg _) (by positivity : 0≤2*η)
    simpa only [mul_one] using h
  have he : (A'+B'-(4/3:ℝ)*A'*B')-(A+B-(4/3:ℝ)*A*B)=
      (A'-A)*(1-(4/3:ℝ)*B')+(B'-B)*(1-(4/3:ℝ)*A) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (by linarith)

private theorem es_g_lipschitz (c d c' d' η : ℝ)
    (hc : -1≤c ∧ c≤1) (hd : -1≤d ∧ d≤1)
    (hc' : -1≤c' ∧ c'≤1) (hd' : -1≤d' ∧ d'≤1)
    (hη : 0≤η) (hec : |c'-c|≤η) (hed : |d'-d|≤η) :
    |q1NodalAliasG c' d'-q1NodalAliasG c d|≤4*η := by
  have hAc := es_mul_error c' c c' c 1 1 η η (abs_le.mpr hc') (abs_le.mpr hc)
    hec hec (by norm_num) hη
  have hBd := es_mul_error d' d d' d 1 1 η η (abs_le.mpr hd') (abs_le.mpr hd)
    hed hed (by norm_num) hη
  have hA : 0≤1-c^2 ∧ 1-c^2≤1 := by constructor <;> nlinarith [sq_nonneg c]
  have hB' : 0≤1-d'^2 ∧ 1-d'^2≤1 := by constructor <;> nlinarith [sq_nonneg d']
  apply es_g_ab_lipschitz _ _ _ _ η hA hB' hη
  · have h := abs_le.mp hAc
    apply abs_le.mpr
    constructor <;> nlinarith
  · have h := abs_le.mp hBd
    apply abs_le.mpr
    constructor <;> nlinarith

private theorem es_inverse_error (a b τ η : ℝ) (hτ : 0<τ) (hη : 0≤η)
    (ha : τ/2≤a) (hb : τ≤b) (he : |a-b|≤4*η) :
    |a⁻¹-b⁻¹|≤8*η/τ^2 := by
  have ha0 : 0<a := by linarith
  have hb0 : 0<b := hτ.trans_le hb
  have hp0 : 0<a*b := mul_pos ha0 hb0
  have hp : τ^2/2≤a*b := by
    have h := mul_le_mul ha hb hτ.le ha0.le
    nlinarith
  have hid : a⁻¹-b⁻¹=(b-a)/(a*b) := by field_simp
  rw [hid,abs_div,abs_mul,abs_of_pos ha0,abs_of_pos hb0,abs_sub_comm]
  apply (div_le_iff₀ hp0).2
  calc
    |a-b|≤4*η := he
    _ = (8*η/τ^2)*(τ^2/2) := by field_simp; ring
    _ ≤ (8*η/τ^2)*(a*b) := mul_le_mul_of_nonneg_left hp (by positivity)

private theorem es_ratio_error (w w' g g' τ η : ℝ)
    (hτ : 0<τ) (hη : 0≤η) (hw : |w|≤1) (hew : |w'-w|≤2*η)
    (hg : τ≤g) (hg' : τ/2≤g') (heg : |g'-g|≤4*η) :
    |w'/g'-w/g|≤4*η/τ+8*η/τ^2 := by
  have hg0 : 0<g := hτ.trans_le hg
  have hg'0 : 0<g' := by linarith
  have hi := es_inverse_error g' g τ η hτ hη hg' hg heg
  have h1 : |(w'-w)/g'|≤4*η/τ := by
    rw [abs_div,abs_of_pos hg'0]
    calc
      |w'-w|/g'≤(2*η)/g' := div_le_div_of_nonneg_right hew hg'0.le
      _ ≤ (2*η)/(τ/2) := div_le_div_of_nonneg_left (by positivity)
        (by linarith : 0<τ/2) hg'
      _ = 4*η/τ := by ring
  have h2 : |w*(g'⁻¹-g⁻¹)|≤8*η/τ^2 := by
    rw [abs_mul]
    have h := mul_le_mul hw hi (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    simpa only [one_mul] using h
  have hid : w'/g'-w/g=(w'-w)/g'+w*(g'⁻¹-g⁻¹) := by
    field_simp
    ring
  rw [hid]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private noncomputable def es_entryReal (c d : ℝ) (e f : Fin 2 × Fin 2) : ℝ :=
  (if e=f then (q1NodalAliasMu c d e)⁻¹ else 0)-
    q1NodalAliasV c d e*q1NodalAliasV c d f/q1NodalAliasG c d

private theorem es_entry_stability (c d c' d' η τ : ℝ)
    (hc : -1≤c ∧ c≤1) (hd : -1≤d ∧ d≤1)
    (hc' : -1≤c' ∧ c'≤1) (hd' : -1≤d' ∧ d'≤1)
    (hη : 0≤η) (hτ : 0<τ) (hτ1 : τ≤1) (hsmall : 4*η≤τ/2)
    (hec : |c'-c|≤η) (hed : |d'-d|≤η)
    (hmu : ∀ e : Fin 2 × Fin 2, τ≤q1NodalAliasMu c d e)
    (hg : τ≤q1NodalAliasG c d) (e f : Fin 2 × Fin 2) :
    |es_entryReal c' d' e f-es_entryReal c d e f|≤20*η/τ^2 := by
  have hme := (es_mu_v_lipschitz c d c' d' η hc hd hc' hd' hη hec hed e).1
  have hve := (es_mu_v_lipschitz c d c' d' η hc hd hc' hd' hη hec hed e).2
  have hvf := (es_mu_v_lipschitz c d c' d' η hc hd hc' hd' hη hec hed f).2
  have hge := es_g_lipschitz c d c' d' η hc hd hc' hd' hη hec hed
  have hmu' : τ/2≤q1NodalAliasMu c' d' e := by
    have h := abs_le.mp hme
    linarith [hmu e]
  have hg' : τ/2≤q1NodalAliasG c' d' := by
    have h := abs_le.mp hge
    linarith
  have hveb := es_v_bounds c d hc hd e
  have hvfb := es_v_bounds c d hc hd f
  have hveb' := es_v_bounds c' d' hc' hd' e
  have hprod := es_mul_error _ _ _ _ 1 1 η η
    (abs_le.mpr (by constructor <;> linarith [hveb'.1,hveb'.2]))
    (abs_le.mpr (by constructor <;> linarith [hvfb.1,hvfb.2]))
    hve hvf (by norm_num) hη
  have hveabs : |q1NodalAliasV c d e|≤1 := abs_le.mpr (by constructor <;> linarith)
  have hvfabs : |q1NodalAliasV c d f|≤1 := abs_le.mpr (by constructor <;> linarith)
  have hwb : |q1NodalAliasV c d e*q1NodalAliasV c d f|≤1 := by
    rw [abs_mul]
    have h := mul_le_mul hveabs hvfabs (abs_nonneg (q1NodalAliasV c d f))
      (by norm_num : (0:ℝ)≤1)
    simpa only [one_mul] using h
  have hprod' : |q1NodalAliasV c' d' e*q1NodalAliasV c' d' f-
      q1NodalAliasV c d e*q1NodalAliasV c d f|≤2*η := by linarith
  have hr := es_ratio_error
    (q1NodalAliasV c d e*q1NodalAliasV c d f)
    (q1NodalAliasV c' d' e*q1NodalAliasV c' d' f)
    (q1NodalAliasG c d) (q1NodalAliasG c' d') τ η hτ hη hwb hprod' hg hg' hge
  have hi : |(if e=f then (q1NodalAliasMu c' d' e)⁻¹ else 0)-
      (if e=f then (q1NodalAliasMu c d e)⁻¹ else 0)|≤8*η/τ^2 := by
    by_cases hef : e=f
    · simpa only [if_pos hef] using
        es_inverse_error _ _ τ η hτ hη hmu' (hmu e) hme
    · simp only [if_neg hef,sub_self,abs_zero]
      positivity
  have ht2 : τ^2≤τ := by nlinarith
  have hrat : 4*η/τ≤4*η/τ^2 :=
    div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hτ) ht2
  unfold es_entryReal
  have heq (a b c d : ℝ) : (a-b)-(c-d)=(a-c)-(b-d) := by ring
  rw [heq]
  calc
    _ ≤ |(if e=f then (q1NodalAliasMu c' d' e)⁻¹ else 0)-
      (if e=f then (q1NodalAliasMu c d e)⁻¹ else 0)|+
      |q1NodalAliasV c' d' e*q1NodalAliasV c' d' f/q1NodalAliasG c' d'-
        q1NodalAliasV c d e*q1NodalAliasV c d f/q1NodalAliasG c d| := abs_sub _ _
    _ ≤ 8*η/τ^2+(4*η/τ+8*η/τ^2) := add_le_add hi hr
    _ ≤ 8*η/τ^2+(4*η/τ^2+8*η/τ^2) :=
      add_le_add le_rfl (add_le_add hrat le_rfl)
    _ = 20*η/τ^2 := by ring


private theorem ex_ediv_grid (s : ℕ) (P D : ℤ) (hD : 0<D) :
    |(((2:ℤ)^s*P/D : ℤ):ℝ)/(2:ℝ)^s-(P:ℝ)/(D:ℝ)|≤1/(2:ℝ)^s := by
  let A : ℤ := (2:ℤ)^s*P
  have hid := Int.mul_ediv_add_emod A D
  have hlo := Int.emod_nonneg A (ne_of_gt hD)
  have hhi := Int.emod_lt_of_pos A hD
  have hDR : (0:ℝ)<D := by exact_mod_cast hD
  have hS : (0:ℝ)<(2:ℝ)^s := by positivity
  have hr0 : (0:ℝ)≤(A%D:ℤ) := by exact_mod_cast hlo
  have hr1 : ((A%D:ℤ):ℝ)≤(D:ℝ) := by exact_mod_cast hhi.le
  have hidR : (D:ℝ)*((A/D:ℤ):ℝ)+((A%D:ℤ):ℝ)=(2:ℝ)^s*(P:ℝ) := by
    exact_mod_cast hid
  have he : ((A/D:ℤ):ℝ)/(2:ℝ)^s-(P:ℝ)/(D:ℝ)=
      -((A%D:ℤ):ℝ)/((2:ℝ)^s*(D:ℝ)) := by
    apply (eq_div_iff (ne_of_gt (mul_pos hS hDR))).2
    field_simp
    nlinarith only [hidR]
  change |((A/D:ℤ):ℝ)/(2:ℝ)^s-(P:ℝ)/(D:ℝ)|≤_
  rw [he,abs_div,abs_neg,abs_of_nonneg hr0,abs_of_pos (mul_pos hS hDR)]
  apply (div_le_iff₀ (mul_pos hS hDR)).2
  calc
    ((A%D:ℤ):ℝ)≤(D:ℝ) := hr1
    _ = (1/(2:ℝ)^s)*((2:ℝ)^s*(D:ℝ)) := by field_simp

private def ex_sign (x : Fin 7 → ℤ) (i : Fin 7) : ℤ := 1-2*x i
private def ex_delta (x : Fin 7 → ℤ) : ℤ :=
  (1-x 2-x 4+2*x 2*x 4)*(1-x 3-x 5+2*x 3*x 5)
private def ex_M (q : ℕ) (x : Fin 7 → ℤ) : ℤ :=
  (2:ℤ)^(2*q+2)-(2:ℤ)^q*(ex_sign x 2*x 0)-
    (2:ℤ)^q*(ex_sign x 3*x 1)-2*(ex_sign x 2*x 0)*(ex_sign x 3*x 1)
private def ex_V (q : ℕ) (x : Fin 7 → ℤ) (i j : Fin 7) : ℤ :=
  ((2:ℤ)^q+ex_sign x i*x 0)*((2:ℤ)^q+ex_sign x j*x 1)
private def ex_G (q : ℕ) (x : Fin 7 → ℤ) : ℤ :=
  3*(2:ℤ)^(2*q)*(((2:ℤ)^(2*q)-(x 0)^2)+((2:ℤ)^(2*q)-(x 1)^2))-
    4*((2:ℤ)^(2*q)-(x 0)^2)*((2:ℤ)^(2*q)-(x 1)^2)
private def ex_P (q : ℕ) (x : Fin 7 → ℤ) : ℤ :=
  24*ex_delta x*((2:ℤ)^(2*q)*ex_G q x)-
    3*ex_M q x*(ex_V q x 2 3*ex_V q x 4 5)
private def ex_Z (x : Fin 7 → ℤ) : ℤ := ex_delta x*(2*x 2+2*x 3-x 2*x 3)

private theorem ex_eval_sign (x : Fin 7 → ℤ) (i : Fin 7) :
    booleanSignedExprEval x (q1NodalDirectExprSign i)=ex_sign x i := by
  simp [q1NodalDirectExprSign,q1NodalDirectExprSub,booleanSignedExprEval,ex_sign]
  ring
private theorem ex_eval_delta (x : Fin 7 → ℤ) :
    booleanSignedExprEval x q1NodalDirectExprDelta=ex_delta x := by
  simp [q1NodalDirectExprDelta,q1NodalDirectExprEqBit,q1NodalDirectExprSub,
    booleanSignedExprEval,ex_delta]
  ring
private theorem ex_eval_M (q : ℕ) (x : Fin 7 → ℤ) :
    booleanSignedExprEval x (q1NodalDirectExprM q)=ex_M q x := by
  simp [q1NodalDirectExprM,q1NodalDirectExprX,q1NodalDirectExprY,q1NodalDirectExprSub,
    booleanSignedExprEval,ex_eval_sign,ex_M]
  ring
private theorem ex_eval_V (q : ℕ) (x : Fin 7 → ℤ) (i j : Fin 7) :
    booleanSignedExprEval x (q1NodalDirectExprV q i j)=ex_V q x i j := by
  simp [q1NodalDirectExprV,q1NodalDirectExprX,q1NodalDirectExprY,
    booleanSignedExprEval,ex_eval_sign,ex_V]
private theorem ex_eval_G (q : ℕ) (x : Fin 7 → ℤ) :
    booleanSignedExprEval x (q1NodalDirectExprG q)=ex_G q x := by
  simp [q1NodalDirectExprG,q1NodalDirectExprA,q1NodalDirectExprThree,q1NodalDirectExprSub,
    booleanSignedExprEval,ex_G,pow_two]
  ring
private theorem ex_eval_P (q : ℕ) (x : Fin 7 → ℤ) :
    booleanSignedExprEval x (q1NodalDirectExprP q)=ex_P q x := by
  simp [q1NodalDirectExprP,q1NodalDirectExprSub,q1NodalDirectExprThree,
    q1NodalDirectExprTwentyFour,booleanSignedExprEval,ex_eval_delta,ex_eval_G,
    ex_eval_M,ex_eval_V,ex_P]
  ring
private theorem ex_eval_Z (x : Fin 7 → ℤ) :
    booleanSignedExprEval x q1NodalDirectExprZeroP=ex_Z x := by
  simp only [q1NodalDirectExprZeroP,q1NodalDirectExprSub,booleanSignedExprEval,ex_eval_delta,ex_Z]
  norm_num
  ring_nf
  simp

private theorem ex_quotient_parse (q s : ℕ) (x : Fin 7 → ℤ) :
    booleanSignedExprEval x (q1NodalDirectEntryQuotientExpr q s)=
      booleanSignedRatio ((2:ℤ)^s*((1-x 6)*ex_P q x+x 6*ex_Z x))
        ((1-x 6)*(16*ex_M q x*ex_G q x)+8*x 6) := by
  simp only [q1NodalDirectEntryQuotientExpr,booleanSignedExprEval,
    q1NodalDirectExprNumerator,q1NodalDirectExprDenominator,q1NodalDirectExprSelect,
    q1NodalDirectExprSub,ex_eval_P,ex_eval_Z,ex_eval_M,ex_eval_G]
  congr 1; ring

private theorem ex_ratio_positive (P D : ℤ) (hD : 0<D) :
    booleanSignedRatio P D=P/D := by
  rw [booleanSignedRatio,if_neg (not_lt_of_ge hD.le),Int.natCast_natAbs,abs_of_pos hD]

attribute [local irreducible] ex_M ex_V ex_G ex_P ex_delta ex_Z

private theorem ex_quotient_nonzero_grid (q s : ℕ) (x : Fin 7 → ℤ) (hz : x 6=0)
    (hD : 0<16*ex_M q x*ex_G q x) :
    |((booleanSignedExprEval x (q1NodalDirectEntryQuotientExpr q s):ℤ):ℝ)/(2:ℝ)^s-
      (ex_P q x:ℝ)/(16*ex_M q x*ex_G q x:ℤ)|≤1/(2:ℝ)^s := by
  rw [ex_quotient_parse]
  simp only [hz,sub_zero,one_mul,zero_mul,mul_zero,add_zero]
  rw [ex_ratio_positive _ _ hD]
  exact ex_ediv_grid s (ex_P q x) (16*ex_M q x*ex_G q x) hD

private def ex_input (C1 C2 : ℤ) (e f : Fin 2 × Fin 2) (z : ℤ) : Fin 7 → ℤ :=
  ![C1,C2,if e.1=1 then 1 else 0,if e.2=1 then 1 else 0,
    if f.1=1 then 1 else 0,if f.2=1 then 1 else 0,z]

private theorem ex_signed_fraction (C : ℤ) (a : ℝ) (e : Fin 2) :
    q1NodalSignedCos ((C:ℝ)/a) e=
      (((1-2*(if e=1 then 1 else 0:ℤ))*C:ℤ):ℝ)/a := by
  fin_cases e
  · norm_num [q1NodalSignedCos]
  · norm_num [q1NodalSignedCos]
    ring

private theorem ex_pow_two_q (q : ℕ) :
    (2:ℝ)^(2*q)=((2:ℝ)^q)^2 := by
  rw [Nat.mul_comm 2 q,pow_mul]

private theorem ex_M_cast (q : ℕ) (C1 C2 : ℤ) (e f : Fin 2 × Fin 2) (z : ℤ) :
    (ex_M q (ex_input C1 C2 e f z):ℝ)=
      (3/2:ℝ)*((2:ℝ)^q)^2*
        q1NodalAliasMu ((C1:ℝ)/(2:ℝ)^q) ((C2:ℝ)/(2:ℝ)^q) e := by
  unfold ex_M ex_input ex_sign q1NodalAliasMu
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,ex_signed_fraction]
  push_cast
  rw [show (2:ℝ)^(2*q+2)=(2:ℝ)^(2*q)*4 by rw [pow_add]; norm_num,
    ex_pow_two_q]
  field_simp

private theorem ex_G_cast (q : ℕ) (C1 C2 : ℤ) (e f : Fin 2 × Fin 2) (z : ℤ) :
    (ex_G q (ex_input C1 C2 e f z):ℝ)=
      3*((2:ℝ)^q)^4*q1NodalAliasG ((C1:ℝ)/(2:ℝ)^q) ((C2:ℝ)/(2:ℝ)^q) := by
  unfold ex_G ex_input q1NodalAliasG
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  push_cast
  simp only [ex_pow_two_q]
  field_simp

private theorem ex_V_cast (q : ℕ) (C1 C2 : ℤ) (e f : Fin 2 × Fin 2) (z : ℤ) :
    (ex_V q (ex_input C1 C2 e f z) 2 3:ℝ)=
      4*((2:ℝ)^q)^2*q1NodalAliasV ((C1:ℝ)/(2:ℝ)^q) ((C2:ℝ)/(2:ℝ)^q) e ∧
    (ex_V q (ex_input C1 C2 e f z) 4 5:ℝ)=
      4*((2:ℝ)^q)^2*q1NodalAliasV ((C1:ℝ)/(2:ℝ)^q) ((C2:ℝ)/(2:ℝ)^q) f := by
  unfold ex_V ex_input ex_sign q1NodalAliasV
  constructor <;> simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,ex_signed_fraction] <;>
    push_cast <;> field_simp

private theorem ex_delta_cast (C1 C2 : ℤ) (e f : Fin 2 × Fin 2) (z : ℤ) :
    (ex_delta (ex_input C1 C2 e f z):ℝ)=if e=f then 1 else 0 := by
  have h2 : ex_input C1 C2 e f z 2=(if e.1=1 then 1 else 0) := rfl
  have h3 : ex_input C1 C2 e f z 3=(if e.2=1 then 1 else 0) := rfl
  have h4 : ex_input C1 C2 e f z 4=(if f.1=1 then 1 else 0) := rfl
  have h5 : ex_input C1 C2 e f z 5=(if f.2=1 then 1 else 0) := rfl
  unfold ex_delta
  rw [h2,h3,h4,h5]
  rcases e with ⟨e1,e2⟩
  rcases f with ⟨f1,f2⟩
  fin_cases e1 <;> fin_cases e2 <;> fin_cases f1 <;> fin_cases f2 <;> norm_num

private theorem ex_common_fraction (q : ℕ) (C1 C2 : ℤ) (e f : Fin 2 × Fin 2) (z : ℤ)
    (hmu : 0<q1NodalAliasMu ((C1:ℝ)/(2:ℝ)^q) ((C2:ℝ)/(2:ℝ)^q) e)
    (hg : 0<q1NodalAliasG ((C1:ℝ)/(2:ℝ)^q) ((C2:ℝ)/(2:ℝ)^q)) :
    (ex_P q (ex_input C1 C2 e f z):ℝ)/(16*ex_M q (ex_input C1 C2 e f z)*
      ex_G q (ex_input C1 C2 e f z):ℤ)=
      es_entryReal ((C1:ℝ)/(2:ℝ)^q) ((C2:ℝ)/(2:ℝ)^q) e f := by
  unfold ex_P
  push_cast
  rw [ex_pow_two_q,ex_delta_cast,ex_M_cast,ex_G_cast,(ex_V_cast q C1 C2 e f z).1,
    (ex_V_cast q C1 C2 e f z).2]
  unfold es_entryReal
  by_cases hef : e=f
  · rw [if_pos hef,if_pos hef]
    field_simp
    ring
  · rw [if_neg hef,if_neg hef]
    field_simp
    ring

private theorem ex_nonzero_grid_target (q s : ℕ) (C1 C2 : ℤ) (e f : Fin 2 × Fin 2)
    (hmu : 0<q1NodalAliasMu ((C1:ℝ)/(2:ℝ)^q) ((C2:ℝ)/(2:ℝ)^q) e)
    (hg : 0<q1NodalAliasG ((C1:ℝ)/(2:ℝ)^q) ((C2:ℝ)/(2:ℝ)^q)) :
    |((booleanSignedExprEval (ex_input C1 C2 e f 0)
      (q1NodalDirectEntryQuotientExpr q s):ℤ):ℝ)/(2:ℝ)^s-
      es_entryReal ((C1:ℝ)/(2:ℝ)^q) ((C2:ℝ)/(2:ℝ)^q) e f|≤1/(2:ℝ)^s := by
  have hM : 0<(ex_M q (ex_input C1 C2 e f 0):ℝ) := by
    rw [ex_M_cast]
    positivity
  have hG : 0<(ex_G q (ex_input C1 C2 e f 0):ℝ) := by
    rw [ex_G_cast]
    positivity
  have hD : 0<16*ex_M q (ex_input C1 C2 e f 0)*ex_G q (ex_input C1 C2 e f 0) := by
    exact_mod_cast (mul_pos (mul_pos (by norm_num : (0:ℝ)<16) hM) hG)
  rw [← ex_common_fraction q C1 C2 e f 0 hmu hg]
  exact ex_quotient_nonzero_grid q s (ex_input C1 C2 e f 0) rfl hD

private theorem ex_zero_grid (q s : ℕ) (x : Fin 7 → ℤ) (hz : x 6 = 1) (hs : 3 ≤ s) :
    ((booleanSignedExprEval x (q1NodalDirectEntryQuotientExpr q s):ℤ):ℝ)/(2:ℝ)^s=
      (ex_Z x:ℝ)/8 := by
  rw [ex_quotient_parse]
  simp only [hz,sub_self,zero_mul,one_mul,zero_add,mul_one]
  rw [ex_ratio_positive _ _ (by norm_num : (0:ℤ)<8)]
  have hp : (2:ℤ)^s=8*(2:ℤ)^(s-3) := by
    rw [show s=3+(s-3) by omega,pow_add]
    norm_num
  have hd : (2:ℤ)^s*ex_Z x/8=(2:ℤ)^(s-3)*ex_Z x := by
    rw [hp,mul_assoc,Int.mul_ediv_cancel_left _ (by norm_num : (8:ℤ)≠0)]
  rw [hd]
  have hpR : (2:ℝ)^s=8*(2:ℝ)^(s-3) := by exact_mod_cast hp
  push_cast
  rw [hpR]
  field_simp

private theorem ex_zero_block (C1 C2 : ℤ) (e f : Fin 2 × Fin 2) :
    (ex_Z (ex_input C1 C2 e f 1):ℝ)/8=(q1NodalRitzZeroBlock2D e f).re := by
  have h2 : ex_input C1 C2 e f 1 2=(if e.1=1 then 1 else 0) := rfl
  have h3 : ex_input C1 C2 e f 1 3=(if e.2=1 then 1 else 0) := rfl
  rw [ex_Z,h2,h3]
  push_cast
  rw [ex_delta_cast]
  rcases e with ⟨e1,e2⟩
  rcases f with ⟨f1,f2⟩
  fin_cases e1 <;> fin_cases e2 <;> fin_cases f1 <;> fin_cases f2 <;>
    norm_num [q1NodalRitzZeroBlock2D]

private theorem ex_zero_grid_target (q s : ℕ) (C1 C2 : ℤ) (e f : Fin 2 × Fin 2)
    (hs : 3 ≤ s) :
    ((booleanSignedExprEval (ex_input C1 C2 e f 1)
      (q1NodalDirectEntryQuotientExpr q s):ℤ):ℝ)/(2:ℝ)^s=
      (q1NodalRitzZeroBlock2D e f).re :=
  (ex_zero_grid q s (ex_input C1 C2 e f 1) rfl hs).trans (ex_zero_block C1 C2 e f)

private theorem ex_actual_integer_nonzero (N : ℕ) [NeZero N] (p : ℕ)
    (j l : Fin N) (e f : Fin 2 × Fin 2) (hne : (j,l) ≠ (0,0))
    (hmu : let q := q1NodalDirectEntryPrecision N p
      0<q1NodalAliasMu
        ((q1AngleCosineNumerator N j q q q:ℝ)/(2:ℝ)^q)
        ((q1AngleCosineNumerator N l q q q:ℝ)/(2:ℝ)^q) e)
    (hg : let q := q1NodalDirectEntryPrecision N p
      0<q1NodalAliasG
        ((q1AngleCosineNumerator N j q q q:ℝ)/(2:ℝ)^q)
        ((q1AngleCosineNumerator N l q q q:ℝ)/(2:ℝ)^q)) :
    let q := q1NodalDirectEntryPrecision N p
    |(q1NodalDirectEntryInteger N p j l e f:ℝ)/(2:ℝ)^(p+8)-
      es_entryReal ((q1AngleCosineNumerator N j q q q:ℝ)/(2:ℝ)^q)
        ((q1AngleCosineNumerator N l q q q:ℝ)/(2:ℝ)^q) e f|≤1/(2:ℝ)^(p+8) := by
  let q := q1NodalDirectEntryPrecision N p
  have h := ex_nonzero_grid_target q (p+8)
    (q1AngleCosineNumerator N j q q q) (q1AngleCosineNumerator N l q q q) e f hmu hg
  simpa only [q1NodalDirectEntryInteger,q1NodalDirectEntryScaleBits,if_neg hne,ex_input] using h

private theorem ex_actual_integer_zero (N : ℕ) [NeZero N] (p : ℕ)
    (j l : Fin N) (e f : Fin 2 × Fin 2) (hz : (j,l) = (0,0)) :
    (q1NodalDirectEntryInteger N p j l e f:ℝ)/(2:ℝ)^(p+8)=
      (q1NodalRitzZeroBlock2D e f).re := by
  let q := q1NodalDirectEntryPrecision N p
  have h := ex_zero_grid_target q (p+8)
    (q1AngleCosineNumerator N j q q q) (q1AngleCosineNumerator N l q q q) e f (by omega)
  simpa only [q1NodalDirectEntryInteger,q1NodalDirectEntryScaleBits,if_pos hz,ex_input] using h


private def deWord {M O : ℕ} (P : BooleanDAGWord M O) (x : Reg M) : Reg O :=
  fun j => booleanDAGValue P.graph x (P.output j)
private theorem de_append {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin o) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x ((booleanDAGAppendWord g r h).output j) =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) (h.output j) :=
  Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_dag_splice_value _ _ _ _ _
private theorem de_append_zero {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x (booleanDAGAppendWord g r h).zero =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) h.zero :=
  Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_dag_splice_value _ _ _ _ _
private theorem de_old {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin (M+K)) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x
      (Fin.castLE (by dsimp [booleanDAGAppendWord]; omega) j) = booleanDAGValue g x j :=
  Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_dag_splice_prefix _ _ _ _ _
private theorem de_snoc_old {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) (j : Fin (M+n)) :
    booleanDAGValue (g.snoc node) x (Fin.castLE (by omega) j) = booleanDAGValue g x j := by
  change booleanDAGValue (g.snoc node) x j.castSucc = _
  simp only [booleanDAGValue,Fin.lastCases_castSucc]
private theorem de_snoc_last {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) :
    booleanDAGValue (g.snoc node) x (Fin.last (M+n)) = booleanNodeValue node (booleanDAGValue g x) := by
  simp only [booleanDAGValue]
  exact Fin.lastCases_last (n := M+n) (motive := fun _ => Bool)
    (last := booleanNodeValue node (booleanDAGValue g x)) (cast := booleanDAGValue g x)
private theorem de_input {m n : ℕ} (g : BooleanDAG m n) (x : Reg m) (j : Fin m) :
    booleanDAGValue g x (Fin.castLE (by omega) j)=x j := by
  induction g with
  | nil => rfl
  | @snoc n g node ih =>
    change booleanDAGValue (g.snoc node) x
      (Fin.castLE (by omega) (Fin.castLE (by omega) j : Fin (m+n))) = _
    rw [de_snoc_old,ih]

private theorem de_kernel (w : ℕ) (x : Reg (2*w)) :
    booleanDAGValue (q1CosWordNonzeroKernel w).graph x (q1CosWordNonzeroKernel w).zero=false ∧
      booleanDAGValue (q1CosWordNonzeroKernel w).graph x ((q1CosWordNonzeroKernel w).output 0)=
        decide (0<booleanWordLSBValue w (booleanWordAdderRight w x)) := by
  have h := boolean_word_div_prefix w 0 (by omega) x
  exact ⟨h.1,h.2.1⟩

private theorem de_prefix_old (N n q : ℕ) (x : Reg (q1FrequencyRitzInputWidth n))
    (j : Fin (q1FrequencyRitzInputWidth n+(q1FrequencyRitzPrefix N n q).nodes)) :
    booleanDAGValue (q1NodalDirectEntryPrefix N n q).graph x
      (q1NodalDirectEntryOldLift N n q j) =
      booleanDAGValue (q1FrequencyRitzPrefix N n q).graph x j := by
  let p := q1FrequencyRitzPrefix N n q
  let u := booleanDAGAppendWord p.graph
    (booleanRootPair (2*n) (fun _ => p.zero)
      (fun j => ⟨j.val,by have := j.isLt; dsimp [q1FrequencyRitzInputWidth]; omega⟩))
    (q1CosWordNonzeroKernel (2*n))
  change booleanDAGValue (u.graph.snoc (.neg (u.output 0))) x
    (Fin.castLE (by omega : q1FrequencyRitzInputWidth n+u.nodes ≤ q1FrequencyRitzInputWidth n+(u.nodes+1))
      (Fin.castLE (by dsimp [u,p,booleanDAGAppendWord]; omega) j)) = _
  rw [de_snoc_old]
  exact de_old _ _ _ _ _

private theorem de_prefix_zero (N n q : ℕ) (x : Reg (q1FrequencyRitzInputWidth n)) :
    booleanDAGValue (q1NodalDirectEntryPrefix N n q).graph x
      (q1NodalDirectEntryPrefix N n q).zero=false := by
  dsimp only [q1NodalDirectEntryPrefix]
  simp only [booleanDAGValue,Fin.lastCases_castSucc]
  rw [de_append_zero]
  exact (de_kernel _ _).1

private theorem de_prefix_size (N n q : ℕ) :
    (q1NodalDirectEntryPrefix N n q).nodes ≤ 2*q1CosWordNodeBound N n q+6*n+2 := by
  have h := (q1_cos_word_resources N n q).2.2.1
  have he : (q1FrequencyRitzPrefix N n q).nodes =
      (q1CosWordProgram N n q).nodes+(q1CosWordProgram N n q).nodes := by
    unfold q1FrequencyRitzPrefix
    dsimp only [booleanDAGAppendWord]
    unfold q1FrequencyRitzPrefix0
    dsimp only [booleanDAGAppendWord]
    omega
  change (q1FrequencyRitzPrefix N n q).nodes+(3*(2*n)+1)+1 ≤ _
  rw [he]
  omega

private def deSource (N n q : ℕ) (x : Reg (q1FrequencyRitzInputWidth n)) : Reg (7*(q+2)) :=
  fun j => booleanDAGValue (q1NodalDirectEntryPrefix N n q).graph x
    (q1NodalDirectEntryExprSource N n q j)

private theorem de_slot (i q : ℕ) (k : Fin (q+2)) :
    (i*(q+2)+k.val)/(q+2)=i ∧ (i*(q+2)+k.val)%(q+2)=k.val := by
  constructor
  · rw [Nat.mul_comm i (q+2),Nat.mul_add_div (by omega : 0<q+2),Nat.div_eq_of_lt k.isLt,add_zero]
  · rw [Nat.mul_comm i (q+2),Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt k.isLt]

private theorem de_source_cos (N n q : ℕ) (x : Reg (q1FrequencyRitzInputWidth n))
    (i : Fin 2) (k : Fin (q+2)) :
    deSource N n q x ⟨i.val*(q+2)+k.val,by have := i.isLt; have := k.isLt; nlinarith⟩ =
      q1CosScalarRawCos n (q+1) (q1FrequencyRitzIntermediateInput N n q x) i k := by
  simp only [deSource,q1NodalDirectEntryExprSource,(de_slot i.val q k).1,
    (de_slot i.val q k).2,dif_pos i.isLt]
  rw [de_prefix_old]
  rfl

private theorem de_source_cos_value (N n q : ℕ) (x : Reg (q1FrequencyRitzInputWidth n))
    (i : Fin 2) :
    booleanSignedExprInputValue (q+1) (deSource N n q x) ⟨i.val,by have:=i.isLt; omega⟩ =
      q1CosWordExpected N n q (q1FrequencyRitzFrequency n x i) := by
  have hw : (fun k : Fin (q+2) => deSource N n q x
      ⟨i.val*(q+2)+k.val,by have := i.isLt; have := k.isLt; nlinarith⟩) =
      q1CosScalarRawCos n (q+1) (q1FrequencyRitzIntermediateInput N n q x) i := by
    funext k
    exact de_source_cos N n q x i k
  change q1DyadicScalarInputValue (q+1)
    (fun k : Fin (q+2) => deSource N n q x
      ⟨i.val*(q+2)+k.val,by have := i.isLt; have := k.isLt; nlinarith⟩) = _
  rw [hw]
  exact (q1_frequency_ritz_produced_values N n q x).1 i

private theorem de_prefix_bit (N n q : ℕ) (x : Reg (q1FrequencyRitzInputWidth n)) :
    booleanDAGValue (q1NodalDirectEntryPrefix N n q).graph x
      ((q1NodalDirectEntryPrefix N n q).output 0) =
      !decide (0<booleanWordLSBValue (2*n) (q1FrequencyRitzRawFrequency n x)) := by
  let p := q1FrequencyRitzPrefix N n q
  let u := booleanDAGAppendWord p.graph
    (booleanRootPair (2*n) (fun _ => p.zero)
      (fun j => ⟨j.val,by have := j.isLt; dsimp [q1FrequencyRitzInputWidth]; omega⟩))
    (q1CosWordNonzeroKernel (2*n))
  change booleanDAGValue (u.graph.snoc (.neg (u.output 0))) x
    (Fin.last (q1FrequencyRitzInputWidth n+u.nodes)) = _
  rw [de_snoc_last]
  simp only [booleanNodeValue]
  dsimp only [u]
  rw [de_append]
  have hx : booleanWordAdderRight (2*n) (fun t => booleanDAGValue (q1FrequencyRitzPrefix N n q).graph x
      (booleanRootPair (2*n) (fun _ => (q1FrequencyRitzPrefix N n q).zero)
        (fun j => ⟨j.val,by have := j.isLt; dsimp [q1FrequencyRitzInputWidth]; omega⟩) t)) =
      q1FrequencyRitzRawFrequency n x := by
    funext j
    simp only [booleanWordAdderRight,booleanRootPair]
    simp only [show ¬2*n+j.val<2*n by omega,Nat.add_sub_cancel_left]
    change booleanDAGValue _ x (Fin.castLE (by dsimp [q1FrequencyRitzInputWidth]; omega)
      (⟨j.val,by have := j.isLt; dsimp [q1FrequencyRitzInputWidth]; omega⟩ : Fin (q1FrequencyRitzInputWidth n))) = _
    rw [de_input]
    rfl
  rw [(de_kernel _ _).2,hx]

private theorem de_small_decode (q : ℕ) (b : Bool) :
    q1DyadicScalarInputValue (q+1) (fun k : Fin (q+2) => if k.val=0 then b else false) =
      if b then 1 else 0 := by
  have hm : booleanWordLSBValue (q+1) (fun k => if k.val=0 then b else false) =
      if b then 1 else 0 := by
    rw [boolean_word_lsb_value]
    rw [Finset.sum_eq_single (0 : Fin (q+1))]
    · simp
    · intro k _ hk
      have hv : k.val ≠ 0 := by
        intro h
        exact hk (Fin.ext h)
      simp [hv]
    · simp
  change (if (if q+1=0 then b else false) then
    -(booleanWordLSBValue (q+1) (fun k => if k.val=0 then b else false) : ℤ) else
    (booleanWordLSBValue (q+1) (fun k => if k.val=0 then b else false) : ℤ)) = _
  rw [if_neg (by omega : q+1≠0)]
  change (booleanWordLSBValue (q+1) (fun k => if k.val=0 then b else false) : ℤ) = _
  cases b <;> simpa using congrArg (fun a : ℕ => (a:ℤ)) hm

private theorem de_source_small (N n q : ℕ) (x : Reg (q1FrequencyRitzInputWidth n))
    (i : Fin 7) (hi : 2 ≤ i.val) (k : Fin (q+2)) :
    deSource N n q x ⟨i.val*(q+2)+k.val,by have := i.isLt; have := k.isLt; nlinarith⟩ =
      if k.val=0 then
        (if h : i.val<6 then x ⟨2*n+(i.val-2),by dsimp [q1FrequencyRitzInputWidth]; omega⟩
        else booleanDAGValue (q1NodalDirectEntryPrefix N n q).graph x
          ((q1NodalDirectEntryPrefix N n q).output 0)) else false := by
  have hn : ¬i.val<2 := by omega
  simp only [deSource,q1NodalDirectEntryExprSource,(de_slot i.val q k).1,
    (de_slot i.val q k).2,dif_neg hn]
  split_ifs with h hk hk
  · change booleanDAGValue _ x (Fin.castLE (by omega)
      (⟨2*n+(i.val-2),by dsimp [q1FrequencyRitzInputWidth]; omega⟩ : Fin (q1FrequencyRitzInputWidth n))) = _
    rw [de_input]
  · exact de_prefix_zero N n q x
  · rfl
  · exact de_prefix_zero N n q x

private theorem de_source_small_value (N n q : ℕ) (x : Reg (q1FrequencyRitzInputWidth n))
    (i : Fin 7) (hi : 2 ≤ i.val) :
    booleanSignedExprInputValue (q+1) (deSource N n q x) i =
      if (if h : i.val<6 then x ⟨2*n+(i.val-2),by dsimp [q1FrequencyRitzInputWidth]; omega⟩
        else booleanDAGValue (q1NodalDirectEntryPrefix N n q).graph x
          ((q1NodalDirectEntryPrefix N n q).output 0)) then 1 else 0 := by
  change q1DyadicScalarInputValue (q+1) (fun k : Fin (q+2) =>
    deSource N n q x ⟨i.val*(q+2)+k.val,by have := i.isLt; have := k.isLt; nlinarith⟩) = _
  have h := funext (de_source_small N n q x i hi)
  rw [h]
  exact de_small_decode q _


private theorem de_word_zero_iff (w : ℕ) (a : Reg w) :
    booleanWordLSBValue w a = 0 ↔ ∀ j, a j = false := by
  rw [boolean_word_lsb_value]
  constructor
  · intro h j
    have hj := (Finset.sum_eq_zero_iff.mp h) j (Finset.mem_univ j)
    cases hb : a j
    · rfl
    · simp [hb] at hj
  · intro h
    simp [h]
private theorem de_pair_zero_iff (n : ℕ) (a b : Reg n) :
    booleanWordLSBValue (2*n) (booleanWordAdderInput n a b) = 0 ↔
      booleanWordLSBValue n a = 0 ∧ booleanWordLSBValue n b = 0 := by
  rw [de_word_zero_iff,de_word_zero_iff,de_word_zero_iff]
  constructor
  · intro h
    constructor
    · intro j
      have hj := h ⟨j.val,by have := j.isLt; omega⟩
      simpa only [booleanWordAdderInput,dif_pos j.isLt] using hj
    · intro j
      have hn : ¬n+j.val < n := by omega
      have hj := h ⟨n+j.val,by have := j.isLt; omega⟩
      simpa only [booleanWordAdderInput,dif_neg hn,Nat.add_sub_cancel_left] using hj
  · rintro ⟨ha,hb⟩ j
    by_cases hj : j.val < n
    · simp only [booleanWordAdderInput,dif_pos hj]
      exact ha _
    · simp only [booleanWordAdderInput,dif_neg hj]
      exact hb _
private theorem de_frequency_zero_iff (N : ℕ) [NeZero N] (j l : Fin N) :
    booleanWordLSBValue (2*N.size)
      (booleanWordAdderInput N.size (booleanWordEncode N.size j.val) (booleanWordEncode N.size l.val)) = 0 ↔
      (j,l)=(0,0) := by
  rw [de_pair_zero_iff,boolean_word_encode_exact N.size j.val (Nat.size_le_size (Nat.le_of_lt j.isLt)),
    boolean_word_encode_exact N.size l.val (Nat.size_le_size (Nat.le_of_lt l.isLt))]
  simp only [Prod.mk.injEq,Fin.ext_iff,Fin.val_zero]

private theorem de_valid_word (N : ℕ) (j l : Fin N) (i k : Fin 2 × Fin 2) (s : Fin 2) :
    q1FrequencyRitzFrequency N.size (q1FrequencyRitzInput N j l i k) s=
      (![booleanWordEncode N.size j.val,booleanWordEncode N.size l.val] : Fin 2 → Reg N.size) s := by
  fin_cases s
  · change q1FrequencyRitzFrequency N.size (q1FrequencyRitzInput N j l i k) 0=booleanWordEncode N.size j.val
    funext t
    have h0 : t.val<2*N.size := by have := t.isLt; omega
    simp only [q1FrequencyRitzFrequency,Fin.val_zero,zero_mul,zero_add,q1FrequencyRitzInput,q1TailInput,
      dif_pos h0,booleanWordAdderInput,dif_pos t.isLt]
  · change q1FrequencyRitzFrequency N.size (q1FrequencyRitzInput N j l i k) 1=booleanWordEncode N.size l.val
    funext t
    have h0 : N.size+t.val<2*N.size := by have := t.isLt; omega
    have h1 : ¬N.size+t.val<N.size := by omega
    simp only [q1FrequencyRitzFrequency,Fin.val_one,one_mul,q1FrequencyRitzInput,q1TailInput,
      dif_pos h0,booleanWordAdderInput,dif_neg h1,Nat.add_sub_cancel_left]

private theorem de_valid_zero (N : ℕ) [NeZero N] (p : ℕ) (j l : Fin N) (e f : Fin 2 × Fin 2) :
    booleanDAGValue (q1NodalDirectEntryPrefix N N.size p).graph
      (q1FrequencyRitzInput N j l e f) ((q1NodalDirectEntryPrefix N N.size p).output 0) =
      decide ((j,l)=(0,0)) := by
  rw [de_prefix_bit]
  have hx : q1FrequencyRitzRawFrequency N.size (q1FrequencyRitzInput N j l e f) =
      booleanWordAdderInput N.size (booleanWordEncode N.size j.val) (booleanWordEncode N.size l.val) := by
    funext t
    simp only [q1FrequencyRitzRawFrequency,q1FrequencyRitzInput,q1TailInput,dif_pos t.isLt]
  rw [hx]
  by_cases hz : (j,l)=(0,0)
  · have hv := (de_frequency_zero_iff N j l).mpr hz
    simp [hv,hz]
  · have hv : 0 < booleanWordLSBValue (2*N.size)
        (booleanWordAdderInput N.size (booleanWordEncode N.size j.val) (booleanWordEncode N.size l.val)) :=
      Nat.pos_of_ne_zero ((de_frequency_zero_iff N j l).not.mpr hz)
    simp [hv,hz]

private def deValues (N : ℕ) [NeZero N] (q : ℕ) (j l : Fin N) (e f : Fin 2 × Fin 2) : Fin 7 → ℤ :=
  ![q1AngleCosineNumerator N j q q q,q1AngleCosineNumerator N l q q q,
    if e.1=1 then 1 else 0,if e.2=1 then 1 else 0,
    if f.1=1 then 1 else 0,if f.2=1 then 1 else 0,if (j,l)=(0,0) then 1 else 0]

private theorem de_valid_values (N : ℕ) [NeZero N] (q : ℕ) (j l : Fin N) (e f : Fin 2 × Fin 2) :
    booleanSignedExprInputValue (q+1) (deSource N N.size q (q1FrequencyRitzInput N j l e f)) =
      deValues N q j l e f := by
  funext i
  fin_cases i
  · change booleanSignedExprInputValue (q+1) (deSource N N.size q (q1FrequencyRitzInput N j l e f)) (0:Fin 7) = _
    have hc := de_source_cos_value N N.size q (q1FrequencyRitzInput N j l e f) 0
    norm_num only [Fin.val_zero] at hc
    rw [show (⟨0,by decide⟩ : Fin 7)=0 by rfl] at hc
    rw [hc,de_valid_word]
    change q1CosWordExpected N N.size q (booleanWordEncode N.size j.val) = _
    rw [←q1_cos_word_value,q1_cos_word_label]
    rfl
  · change booleanSignedExprInputValue (q+1) (deSource N N.size q (q1FrequencyRitzInput N j l e f)) (1:Fin 7) = _
    have hc := de_source_cos_value N N.size q (q1FrequencyRitzInput N j l e f) 1
    norm_num only [Fin.val_one] at hc
    rw [show (⟨1,by decide⟩ : Fin 7)=1 by rfl] at hc
    rw [hc,de_valid_word]
    change q1CosWordExpected N N.size q (booleanWordEncode N.size l.val) = _
    rw [←q1_cos_word_value,q1_cos_word_label]
    rfl
  · change booleanSignedExprInputValue (q+1) (deSource N N.size q (q1FrequencyRitzInput N j l e f)) (2:Fin 7) = _
    rw [de_source_small_value N N.size q _ 2 (by decide)]
    simp [deValues,q1FrequencyRitzInput,q1TailInput,q1FormedEntryBits]
  · change booleanSignedExprInputValue (q+1) (deSource N N.size q (q1FrequencyRitzInput N j l e f)) (3:Fin 7) = _
    rw [de_source_small_value N N.size q _ 3 (by decide)]
    simp [deValues,q1FrequencyRitzInput,q1TailInput,q1FormedEntryBits]
  · change booleanSignedExprInputValue (q+1) (deSource N N.size q (q1FrequencyRitzInput N j l e f)) (4:Fin 7) = _
    rw [de_source_small_value N N.size q _ 4 (by decide)]
    simp [deValues,q1FrequencyRitzInput,q1TailInput,q1FormedEntryBits]
  · change booleanSignedExprInputValue (q+1) (deSource N N.size q (q1FrequencyRitzInput N j l e f)) (5:Fin 7) = _
    rw [de_source_small_value N N.size q _ 5 (by decide)]
    simp [deValues,q1FrequencyRitzInput,q1TailInput,q1FormedEntryBits]
  · change booleanSignedExprInputValue (q+1) (deSource N N.size q (q1FrequencyRitzInput N j l e f)) (6:Fin 7) = _
    rw [de_source_small_value N N.size q _ 6 (by decide)]
    simp [de_valid_zero,deValues]


private theorem de_full_word (N p : ℕ) (x : Reg (q1FrequencyRitzInputWidth N.size)) :
    deWord (q1NodalDirectEntryFullProgram N p) x =
      booleanSignedExprResult (q1NodalDirectEntryPrecision N p+1)
        (q1NodalDirectEntryExpr (q1NodalDirectEntryPrecision N p) (q1NodalDirectEntryScaleBits p))
        (deSource N N.size (q1NodalDirectEntryPrecision N p) x) := by
  funext k
  unfold deWord q1NodalDirectEntryFullProgram
  rw [de_append]
  rfl

private theorem de_full_value (N : ℕ) [NeZero N] (p : ℕ) (j l : Fin N) (e f : Fin 2 × Fin 2) :
    let q := q1NodalDirectEntryPrecision N p
    let s := q1NodalDirectEntryScaleBits p
    let W := booleanSignedExprWidth (q+1) (q1NodalDirectEntryExpr q s)
    let a := deWord (q1NodalDirectEntryFullProgram N p) (q1FrequencyRitzInput N j l e f)
    booleanWordSignedValue W (fun k => a k.castSucc) (a (Fin.last W)) =
      q1NodalDirectEntryInteger N p j l e f + (2:ℤ)^(s+5) := by
  dsimp only
  rw [de_full_word]
  change booleanSignedExprValue _ _ _ = _
  rw [boolean_signed_expr_value,de_valid_values]
  rfl


private theorem de_low_nat (W m : ℕ) (hm : m≤W) (a : Reg (W+1)) (z : ℤ)
    (hz : 0≤z) (hfit : z<(2:ℤ)^m)
    (hv : booleanWordSignedValue W (fun k => a k.castSucc) (a (Fin.last W))=z) :
    ((bitVecEquiv m (fun j => a ⟨(Fin.rev j).val,by have := (Fin.rev j).isLt; omega⟩)).val : ℤ)=z := by
  have habs : (booleanWordLSBValue W (fun k => a k.castSucc) : ℤ)=z := by
    have hh := congrArg abs hv
    rw [abs_of_nonneg hz] at hh
    cases hs : a (Fin.last W)
    · simpa only [booleanWordSignedValue,hs,Bool.false_eq_true,ite_false,
        abs_of_nonneg (Int.natCast_nonneg _)] using hh
    · simpa only [booleanWordSignedValue,hs,ite_true,abs_neg,
        abs_of_nonneg (Int.natCast_nonneg _)] using hh
  have hlt : booleanWordLSBValue W (fun k => a k.castSucc)<2^m := by
    rw [←habs] at hfit
    exact_mod_cast hfit
  have hlo := boolean_signed_word_low_magnitude W m hm a
  rw [Nat.mod_eq_of_lt hlt] at hlo
  have ho : (bitVecEquiv m (fun j => a ⟨(Fin.rev j).val,by have := (Fin.rev j).isLt; omega⟩)).val =
      booleanWordLSBValue m (fun k => booleanSignedWordLow W m hm a k.castSucc) := by
    unfold booleanWordLSBValue
    congr 2
    funext k
    simp only [booleanSignedWordLow,Fin.snoc_castSucc]
  rw [ho,hlo,habs]


private theorem de_cos_error (N : ℕ) [NeZero N] (q : ℕ) (k : Fin N) :
    |(q1AngleCosineNumerator N k q q q : ℝ)/(2:ℝ)^q-q1AliasCos N k|≤
      (13/4:ℝ)/(2:ℝ)^q := by
  have h := q1_angle_cosine_error N k q q q
  have he : 2/(2:ℝ)^q+1/(2:ℝ)^q+1/(2:ℝ)^(q+2)=(13/4:ℝ)/(2:ℝ)^q := by
    rw [pow_add]
    norm_num
    ring
  rwa [he] at h

private theorem de_precision (N : ℕ) [NeZero N] (p : ℕ) :
    let q := q1NodalDirectEntryPrecision N p
    let s := q1NodalDirectEntryScaleBits p
    let η := (13/4:ℝ)/(2:ℝ)^q
    4*η ≤ (1/(N:ℝ)^2)/2 ∧
      20*η/(1/(N:ℝ)^2)^2+1/(2:ℝ)^s ≤ 1/(2:ℝ)^(p+4) := by
  dsimp only
  let A := (2:ℝ)^N.size
  let P := (2:ℝ)^p
  have hN : (1:ℝ)≤N := by exact_mod_cast NeZero.pos N
  have hP : 1≤P := one_le_pow₀ (by norm_num)
  have hA : (N:ℝ)≤A := by
    dsimp only [A]
    exact_mod_cast (Nat.lt_size_self N).le
  have hA0 : 0<A := by positivity
  have hP0 : 0<P := by positivity
  have hN0 : 0<(N:ℝ) := lt_of_lt_of_le (by norm_num) hN
  have hN4 : (N:ℝ)^4≤A^4 := pow_le_pow_left₀ (by positivity) hA 4
  have hN24 : (N:ℝ)^2≤A^4 := by
    have h : (N:ℝ)^2≤(N:ℝ)^4 := pow_le_pow_right₀ hN (by decide : 2≤4)
    exact h.trans hN4
  have hq : (2:ℝ)^(q1NodalDirectEntryPrecision N p)=P*A^4*65536 := by
    simp only [q1NodalDirectEntryPrecision,show 4*N.size=N.size*4 by omega,pow_add,pow_mul]
    norm_num
    rfl
  have hs : (2:ℝ)^(q1NodalDirectEntryScaleBits p)=P*256 := by
    simp only [q1NodalDirectEntryScaleBits,pow_add]
    norm_num
    rfl
  have hp : (2:ℝ)^(p+4)=P*16 := by norm_num [pow_add,P]
  rw [hq,hs,hp]
  constructor
  · have he : 4*((13/4:ℝ)/(P*A^4*65536))=13/(P*A^4*65536) := by ring
    rw [he,div_div]
    apply (div_le_div_iff₀ (by positivity : 0<P*A^4*65536)
      (by positivity : 0<(N:ℝ)^2*2)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hP (by positivity : 0≤A^4)]
  · have he : 20*((13/4:ℝ)/(P*A^4*65536))/(1/(N:ℝ)^2)^2+1/(P*256) =
        (65*(N:ℝ)^4+(256:ℝ)*A^4)/(65536*P*A^4) := by
      field_simp
      ring
    rw [he]
    apply (div_le_div_iff₀ (by positivity : 0<(65536:ℝ)*P*A^4) (by positivity : 0<P*16)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hN4 hP0.le]

private noncomputable def deReal (N : ℕ) [NeZero N] (j l : Fin N) (e f : Fin 2 × Fin 2) : ℝ :=
  if (j,l)=(0,0) then
    if e=f then (if e=(0,0) then 0 else if e=(1,1) then 3/8 else 1/4) else 0
  else es_entryReal (q1AliasCos N j) (q1AliasCos N l) e f

private theorem de_real_block (N : ℕ) [NeZero N] (j l : Fin N) (e f : Fin 2 × Fin 2) :
    q1NodalRationalRitzBlock N (j,l) e f = (deReal N j l e f : ℂ) := by
  by_cases h : (j,l)=(0,0)
  · simp only [q1NodalRationalRitzBlock,q1NodalRitzZeroBlock2D,Matrix.diagonal_apply,
      deReal,if_pos h]
    split_ifs <;> norm_num
  · simp only [q1NodalRationalRitzBlock,Matrix.sub_apply,Matrix.diagonal_apply,
      Matrix.of_apply,deReal,if_neg h,es_entryReal]
    split_ifs <;> simp

private theorem de_entry_bound (N : ℕ) [NeZero N] (j l : Fin N) (e f : Fin 2 × Fin 2) :
    |deReal N j l e f|≤12 := by
  have h := (Qatlib.Concepts.GramQueryCore.GammaDuality.gamma2_operator_entry_bound (q1NodalRationalRitzFamily N)
    (e,(j,l)) (f,(j,l))).trans (q1_nodal_rational_ritz_family_norm N)
  simpa only [q1NodalRationalRitzFamily,Matrix.blockDiagonal_apply,ite_true,
    de_real_block,Complex.norm_real,Real.norm_eq_abs] using h

private theorem de_out_width (q s : ℕ) :
    s+6 ≤ booleanSignedExprWidth (q+1) (q1NodalDirectEntryExpr q s) := by
  change s+6 ≤ max (booleanSignedExprWidth (q+1) (q1NodalDirectEntryQuotientExpr q s)) (s+6)+1
  exact (Nat.le_max_right _ _).trans (Nat.le_succ _)



private theorem de_integer_error (N : ℕ) [NeZero N] (p : ℕ) (j l : Fin N) (e f : Fin 2 × Fin 2) :
    |(q1NodalDirectEntryInteger N p j l e f:ℝ)/(2:ℝ)^(q1NodalDirectEntryScaleBits p)-
      deReal N j l e f|≤1/(2:ℝ)^(p+4) := by
  by_cases hz : (j,l)=(0,0)
  · have h := ex_actual_integer_zero N p j l e f hz
    have hb : (q1NodalRitzZeroBlock2D e f).re=deReal N j l e f := by
      have hc := congrArg Complex.re (de_real_block N j l e f)
      simpa only [q1NodalRationalRitzBlock,if_pos hz,Complex.ofReal_re] using hc
    change |(q1NodalDirectEntryInteger N p j l e f:ℝ)/(2:ℝ)^(p+8)-_|≤_
    rw [h,hb,sub_self,abs_zero]
    positivity
  · let q := q1NodalDirectEntryPrecision N p
    let η := (13/4:ℝ)/(2:ℝ)^q
    let τ := 1/(N:ℝ)^2
    let c := q1AliasCos N j
    let d := q1AliasCos N l
    let c' := (q1AngleCosineNumerator N j q q q:ℝ)/(2:ℝ)^q
    let d' := (q1AngleCosineNumerator N l q q q:ℝ)/(2:ℝ)^q
    have hc : -1≤c ∧ c≤1 := ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
    have hd : -1≤d ∧ d≤1 := ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
    have hc' : -1≤c' ∧ c'≤1 := q1_angle_cosine_bounds N j q q q
    have hd' : -1≤d' ∧ d'≤1 := q1_angle_cosine_bounds N l q q q
    have hη : 0≤η := by positivity
    have hτ : 0<τ := by
      have hN0 : (0:ℝ)<N := by exact_mod_cast NeZero.pos N
      exact one_div_pos.mpr (sq_pos_of_pos hN0)
    have hN : (1:ℝ)≤N := by exact_mod_cast NeZero.pos N
    have hτ1 : τ≤1 := by
      dsimp only [τ]
      exact (div_le_one (by positivity : (0:ℝ)<(N:ℝ)^2)).mpr (by nlinarith)
    have hsmall : 4*η≤τ/2 := (de_precision N p).1
    have hec : |c'-c|≤η := de_cos_error N q j
    have hed : |d'-d|≤η := de_cos_error N q l
    have hgap := eg_actual_gaps N j l hz
    have hμerr := (es_mu_v_lipschitz c d c' d' η hc hd hc' hd' hη hec hed e).1
    have hgerr := es_g_lipschitz c d c' d' η hc hd hc' hd' hη hec hed
    have hμ : 0<q1NodalAliasMu c' d' e := by
      have he := (abs_le.mp hμerr).1
      have hg : τ≤q1NodalAliasMu c d e := hgap.1 e
      linarith
    have hg : 0<q1NodalAliasG c' d' := by
      have he := (abs_le.mp hgerr).1
      have hgg : τ≤q1NodalAliasG c d := hgap.2
      linarith
    have hdiv := ex_actual_integer_nonzero N p j l e f hz hμ hg
    have hstab := es_entry_stability c d c' d' η τ hc hd hc' hd' hη hτ hτ1 hsmall
      hec hed hgap.1 hgap.2 e f
    change |(q1NodalDirectEntryInteger N p j l e f:ℝ)/(2:ℝ)^(p+8)-es_entryReal c' d' e f|≤_ at hdiv
    change |(q1NodalDirectEntryInteger N p j l e f:ℝ)/(2:ℝ)^(p+8)-deReal N j l e f|≤_
    rw [deReal,if_neg hz]
    calc
      _ ≤ |(q1NodalDirectEntryInteger N p j l e f:ℝ)/(2:ℝ)^(p+8)-es_entryReal c' d' e f|+
          |es_entryReal c' d' e f-es_entryReal c d e f| := abs_sub_le _ _ _
      _ ≤ 1/(2:ℝ)^(p+8)+20*η/τ^2 := add_le_add hdiv hstab
      _ ≤ 1/(2:ℝ)^(p+4) := by
        have hbudget : 20*η/τ^2+1/(2:ℝ)^(p+8)≤1/(2:ℝ)^(p+4) := (de_precision N p).2
        simpa only [add_comm] using hbudget

private theorem de_integer_range (N : ℕ) [NeZero N] (p : ℕ) (j l : Fin N) (e f : Fin 2 × Fin 2) :
    -(18*(2:ℤ)^(q1NodalDirectEntryScaleBits p))≤q1NodalDirectEntryInteger N p j l e f ∧
      q1NodalDirectEntryInteger N p j l e f≤18*(2:ℤ)^(q1NodalDirectEntryScaleBits p) := by
  have he := de_integer_error N p j l e f
  have hb := de_entry_bound N j l e f
  have hε : (1:ℝ)/(2:ℝ)^(p+4)≤1 := by
    exact (div_le_one (by positivity : (0:ℝ)<(2:ℝ)^(p+4))).mpr
      (one_le_pow₀ (by norm_num))
  have hq : |(q1NodalDirectEntryInteger N p j l e f:ℝ)/(2:ℝ)^(q1NodalDirectEntryScaleBits p)|≤13 := by
    calc
      _ ≤ |(q1NodalDirectEntryInteger N p j l e f:ℝ)/(2:ℝ)^(q1NodalDirectEntryScaleBits p)-deReal N j l e f|+
          |deReal N j l e f| := by
        have h := abs_add_le ((q1NodalDirectEntryInteger N p j l e f:ℝ)/
          (2:ℝ)^(q1NodalDirectEntryScaleBits p)-deReal N j l e f) (deReal N j l e f)
        simpa only [sub_add_cancel] using h
      _ ≤ 13 := by linarith
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<(2:ℝ)^(q1NodalDirectEntryScaleBits p))] at hq
  have hr := (div_le_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^(q1NodalDirectEntryScaleBits p))).mp hq
  have h18 : |(q1NodalDirectEntryInteger N p j l e f:ℝ)|≤18*(2:ℝ)^(q1NodalDirectEntryScaleBits p) := by
    nlinarith [show (0:ℝ)≤(2:ℝ)^(q1NodalDirectEntryScaleBits p) by positivity]
  have hz := abs_le.mp h18
  constructor
  · exact_mod_cast hz.1
  · exact_mod_cast hz.2

private def deWB (q s : ℕ) (E : Q1NodalDirectExpr) (K : ℕ) : Prop :=
  booleanSignedExprWidth (q+1) E ≤ K*(q+s+1)
private theorem de_w_input (q s : ℕ) (i : Fin 7) : deWB q s (.input i) 1 := by
  change q+1 ≤ 1*(q+s+1)
  omega
private theorem de_w_pow (q s k K : ℕ) (h : k+1≤K*(q+s+1)) : deWB q s (.pow2 k) K := h
private theorem de_w_neg (q s : ℕ) (a : Q1NodalDirectExpr) (K : ℕ)
    (h : deWB q s a K) : deWB q s (.neg a) K := h
private theorem de_w_weaken (q s : ℕ) (a : Q1NodalDirectExpr) (K L : ℕ)
    (h : deWB q s a K) (hKL : K≤L) : deWB q s a L :=
  h.trans (Nat.mul_le_mul_right (q+s+1) hKL)
private theorem de_w_add (q s : ℕ) (a b : Q1NodalDirectExpr) (K : ℕ)
    (ha : deWB q s a K) (hb : deWB q s b K) : deWB q s (.add a b) (K+1) := by
  change max (booleanSignedExprWidth (q+1) a) (booleanSignedExprWidth (q+1) b)+1 ≤ (K+1)*(q+s+1)
  have h := max_le ha hb
  rw [Nat.add_mul,one_mul]
  omega
private theorem de_w_mul (q s : ℕ) (a b : Q1NodalDirectExpr) (K : ℕ)
    (ha : deWB q s a K) (hb : deWB q s b K) : deWB q s (.mul a b) (2*K) := by
  change 2*max (booleanSignedExprWidth (q+1) a) (booleanSignedExprWidth (q+1) b) ≤ (2*K)*(q+s+1)
  have h := max_le ha hb
  rw [Nat.mul_assoc]
  omega
private theorem de_w_shift (q s : ℕ) (a : Q1NodalDirectExpr) (k K J : ℕ)
    (ha : deWB q s a K) (hk : k≤J*(q+s+1)) : deWB q s (.shift a k) (K+J) := by
  change booleanSignedExprWidth (q+1) a+k≤(K+J)*(q+s+1)
  rw [Nat.add_mul]
  exact Nat.add_le_add ha hk
private theorem de_w_ratio (q s : ℕ) (a b : Q1NodalDirectExpr) (K : ℕ)
    (ha : deWB q s a K) (hb : deWB q s b K) : deWB q s (.ratio a b) (K+2) := by
  change max (booleanSignedExprWidth (q+1) a) (booleanSignedExprWidth (q+1) b)+2 ≤ (K+2)*(q+s+1)
  have h := max_le ha hb
  rw [Nat.add_mul]
  omega

private theorem de_w_node0 (q s : ℕ) : deWB q s (.pow2 (0)) 1 := by
  exact de_w_pow q s _ 1 (by omega)

private theorem de_w_node1 (q s : ℕ) : deWB q s (.input 6) 1 := by
  exact de_w_input q s _

private theorem de_w_node2 (q s : ℕ) : deWB q s (.neg (.input 6)) 1 := by
  exact de_w_neg q s _ 1 (de_w_node1 q s)

private theorem de_w_node3 (q s : ℕ) : deWB q s (.add (.pow2 (0)) (.neg (.input 6))) 2 := by
  exact de_w_add q s _ _ 1 (de_w_node0 q s) (de_w_node2 q s)

private theorem de_w_node4 (q s : ℕ) : deWB q s (.pow2 (3)) 4 := by
  exact de_w_pow q s _ 4 (by omega)

private theorem de_w_node5 (q s : ℕ) : deWB q s (.pow2 (4)) 5 := by
  exact de_w_pow q s _ 5 (by omega)

private theorem de_w_node6 (q s : ℕ) : deWB q s (.add (.pow2 (3)) (.pow2 (4))) 6 := by
  exact de_w_add q s _ _ 5 (de_w_weaken q s _ 4 5 (de_w_node4 q s) (by decide)) (de_w_node5 q s)

private theorem de_w_node7 (q s : ℕ) : deWB q s (.input 2) 1 := by
  exact de_w_input q s _

private theorem de_w_node8 (q s : ℕ) : deWB q s (.neg (.input 2)) 1 := by
  exact de_w_neg q s _ 1 (de_w_node7 q s)

private theorem de_w_node9 (q s : ℕ) : deWB q s (.add (.pow2 (0)) (.neg (.input 2))) 2 := by
  exact de_w_add q s _ _ 1 (de_w_node0 q s) (de_w_node8 q s)

private theorem de_w_node10 (q s : ℕ) : deWB q s (.input 4) 1 := by
  exact de_w_input q s _

private theorem de_w_node11 (q s : ℕ) : deWB q s (.neg (.input 4)) 1 := by
  exact de_w_neg q s _ 1 (de_w_node10 q s)

private theorem de_w_node12 (q s : ℕ) : deWB q s (.add (.add (.pow2 (0)) (.neg (.input 2))) (.neg (.input 4))) 3 := by
  exact de_w_add q s _ _ 2 (de_w_node9 q s) (de_w_weaken q s _ 1 2 (de_w_node11 q s) (by decide))

private theorem de_w_node13 (q s : ℕ) : deWB q s (.mul (.input 2) (.input 4)) 2 := by
  exact de_w_mul q s _ _ 1 (de_w_node7 q s) (de_w_node10 q s)

private theorem de_w_node14 (q s : ℕ) : deWB q s (.shift (.mul (.input 2) (.input 4)) (1)) 3 := by
  exact de_w_shift q s _ _ 2 1 (de_w_node13 q s) (by omega)

private theorem de_w_node15 (q s : ℕ) : deWB q s (.add (.add (.add (.pow2 (0)) (.neg (.input 2))) (.neg (.input 4))) (.shift (.mul (.input 2) (.input 4)) (1))) 4 := by
  exact de_w_add q s _ _ 3 (de_w_node12 q s) (de_w_node14 q s)

private theorem de_w_node16 (q s : ℕ) : deWB q s (.input 3) 1 := by
  exact de_w_input q s _

private theorem de_w_node17 (q s : ℕ) : deWB q s (.neg (.input 3)) 1 := by
  exact de_w_neg q s _ 1 (de_w_node16 q s)

private theorem de_w_node18 (q s : ℕ) : deWB q s (.add (.pow2 (0)) (.neg (.input 3))) 2 := by
  exact de_w_add q s _ _ 1 (de_w_node0 q s) (de_w_node17 q s)

private theorem de_w_node19 (q s : ℕ) : deWB q s (.input 5) 1 := by
  exact de_w_input q s _

private theorem de_w_node20 (q s : ℕ) : deWB q s (.neg (.input 5)) 1 := by
  exact de_w_neg q s _ 1 (de_w_node19 q s)

private theorem de_w_node21 (q s : ℕ) : deWB q s (.add (.add (.pow2 (0)) (.neg (.input 3))) (.neg (.input 5))) 3 := by
  exact de_w_add q s _ _ 2 (de_w_node18 q s) (de_w_weaken q s _ 1 2 (de_w_node20 q s) (by decide))

private theorem de_w_node22 (q s : ℕ) : deWB q s (.mul (.input 3) (.input 5)) 2 := by
  exact de_w_mul q s _ _ 1 (de_w_node16 q s) (de_w_node19 q s)

private theorem de_w_node23 (q s : ℕ) : deWB q s (.shift (.mul (.input 3) (.input 5)) (1)) 3 := by
  exact de_w_shift q s _ _ 2 1 (de_w_node22 q s) (by omega)

private theorem de_w_node24 (q s : ℕ) : deWB q s (.add (.add (.add (.pow2 (0)) (.neg (.input 3))) (.neg (.input 5))) (.shift (.mul (.input 3) (.input 5)) (1))) 4 := by
  exact de_w_add q s _ _ 3 (de_w_node21 q s) (de_w_node23 q s)

private theorem de_w_node25 (q s : ℕ) : deWB q s (.mul (.add (.add (.add (.pow2 (0)) (.neg (.input 2))) (.neg (.input 4))) (.shift (.mul (.input 2) (.input 4)) (1))) (.add (.add (.add (.pow2 (0)) (.neg (.input 3))) (.neg (.input 5))) (.shift (.mul (.input 3) (.input 5)) (1)))) 8 := by
  exact de_w_mul q s _ _ 4 (de_w_node15 q s) (de_w_node24 q s)

private theorem de_w_node26 (q s : ℕ) : deWB q s (.pow2 (1)) 2 := by
  exact de_w_pow q s _ 2 (by omega)

private theorem de_w_node27 (q s : ℕ) : deWB q s (.add (.pow2 (0)) (.pow2 (1))) 3 := by
  exact de_w_add q s _ _ 2 (de_w_weaken q s _ 1 2 (de_w_node0 q s) (by decide)) (de_w_node26 q s)

private theorem de_w_node28 (q s : ℕ) : deWB q s (.pow2 (2*q)) 2 := by
  exact de_w_pow q s _ 2 (by omega)

private theorem de_w_node29 (q s : ℕ) : deWB q s (.input 0) 1 := by
  exact de_w_input q s _

private theorem de_w_node30 (q s : ℕ) : deWB q s (.mul (.input 0) (.input 0)) 2 := by
  exact de_w_mul q s _ _ 1 (de_w_node29 q s) (de_w_node29 q s)

private theorem de_w_node31 (q s : ℕ) : deWB q s (.neg (.mul (.input 0) (.input 0))) 2 := by
  exact de_w_neg q s _ 2 (de_w_node30 q s)

private theorem de_w_node32 (q s : ℕ) : deWB q s (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) 3 := by
  exact de_w_add q s _ _ 2 (de_w_node28 q s) (de_w_node31 q s)

private theorem de_w_node33 (q s : ℕ) : deWB q s (.input 1) 1 := by
  exact de_w_input q s _

private theorem de_w_node34 (q s : ℕ) : deWB q s (.mul (.input 1) (.input 1)) 2 := by
  exact de_w_mul q s _ _ 1 (de_w_node33 q s) (de_w_node33 q s)

private theorem de_w_node35 (q s : ℕ) : deWB q s (.neg (.mul (.input 1) (.input 1))) 2 := by
  exact de_w_neg q s _ 2 (de_w_node34 q s)

private theorem de_w_node36 (q s : ℕ) : deWB q s (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1)))) 3 := by
  exact de_w_add q s _ _ 2 (de_w_node28 q s) (de_w_node35 q s)

private theorem de_w_node37 (q s : ℕ) : deWB q s (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) 4 := by
  exact de_w_add q s _ _ 3 (de_w_node32 q s) (de_w_node36 q s)

private theorem de_w_node38 (q s : ℕ) : deWB q s (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q)) 6 := by
  exact de_w_shift q s _ _ 4 2 (de_w_node37 q s) (by omega)

private theorem de_w_node39 (q s : ℕ) : deWB q s (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) 12 := by
  exact de_w_mul q s _ _ 6 (de_w_weaken q s _ 3 6 (de_w_node27 q s) (by decide)) (de_w_node38 q s)

private theorem de_w_node40 (q s : ℕ) : deWB q s (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) 6 := by
  exact de_w_mul q s _ _ 3 (de_w_node32 q s) (de_w_node36 q s)

private theorem de_w_node41 (q s : ℕ) : deWB q s (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2)) 8 := by
  exact de_w_shift q s _ _ 6 2 (de_w_node40 q s) (by omega)

private theorem de_w_node42 (q s : ℕ) : deWB q s (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2))) 8 := by
  exact de_w_neg q s _ 8 (de_w_node41 q s)

private theorem de_w_node43 (q s : ℕ) : deWB q s (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2)))) 13 := by
  exact de_w_add q s _ _ 12 (de_w_node39 q s) (de_w_weaken q s _ 8 12 (de_w_node42 q s) (by decide))

private theorem de_w_node44 (q s : ℕ) : deWB q s (.shift (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2)))) (2*q)) 15 := by
  exact de_w_shift q s _ _ 13 2 (de_w_node43 q s) (by omega)

private theorem de_w_node45 (q s : ℕ) : deWB q s (.mul (.mul (.add (.add (.add (.pow2 (0)) (.neg (.input 2))) (.neg (.input 4))) (.shift (.mul (.input 2) (.input 4)) (1))) (.add (.add (.add (.pow2 (0)) (.neg (.input 3))) (.neg (.input 5))) (.shift (.mul (.input 3) (.input 5)) (1)))) (.shift (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2)))) (2*q))) 30 := by
  exact de_w_mul q s _ _ 15 (de_w_weaken q s _ 8 15 (de_w_node25 q s) (by decide)) (de_w_node44 q s)

private theorem de_w_node46 (q s : ℕ) : deWB q s (.mul (.add (.pow2 (3)) (.pow2 (4))) (.mul (.mul (.add (.add (.add (.pow2 (0)) (.neg (.input 2))) (.neg (.input 4))) (.shift (.mul (.input 2) (.input 4)) (1))) (.add (.add (.add (.pow2 (0)) (.neg (.input 3))) (.neg (.input 5))) (.shift (.mul (.input 3) (.input 5)) (1)))) (.shift (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2)))) (2*q)))) 60 := by
  exact de_w_mul q s _ _ 30 (de_w_weaken q s _ 6 30 (de_w_node6 q s) (by decide)) (de_w_node45 q s)

private theorem de_w_node47 (q s : ℕ) : deWB q s (.pow2 (2*q+2)) 3 := by
  exact de_w_pow q s _ 3 (by omega)

private theorem de_w_node48 (q s : ℕ) : deWB q s (.shift (.input 2) (1)) 2 := by
  exact de_w_shift q s _ _ 1 1 (de_w_node7 q s) (by omega)

private theorem de_w_node49 (q s : ℕ) : deWB q s (.neg (.shift (.input 2) (1))) 2 := by
  exact de_w_neg q s _ 2 (de_w_node48 q s)

private theorem de_w_node50 (q s : ℕ) : deWB q s (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) 3 := by
  exact de_w_add q s _ _ 2 (de_w_weaken q s _ 1 2 (de_w_node0 q s) (by decide)) (de_w_node49 q s)

private theorem de_w_node51 (q s : ℕ) : deWB q s (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) 6 := by
  exact de_w_mul q s _ _ 3 (de_w_node50 q s) (de_w_weaken q s _ 1 3 (de_w_node29 q s) (by decide))

private theorem de_w_node52 (q s : ℕ) : deWB q s (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (q)) 7 := by
  exact de_w_shift q s _ _ 6 1 (de_w_node51 q s) (by omega)

private theorem de_w_node53 (q s : ℕ) : deWB q s (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (q))) 7 := by
  exact de_w_neg q s _ 7 (de_w_node52 q s)

private theorem de_w_node54 (q s : ℕ) : deWB q s (.add (.pow2 (2*q+2)) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (q)))) 8 := by
  exact de_w_add q s _ _ 7 (de_w_weaken q s _ 3 7 (de_w_node47 q s) (by decide)) (de_w_node53 q s)

private theorem de_w_node55 (q s : ℕ) : deWB q s (.shift (.input 3) (1)) 2 := by
  exact de_w_shift q s _ _ 1 1 (de_w_node16 q s) (by omega)

private theorem de_w_node56 (q s : ℕ) : deWB q s (.neg (.shift (.input 3) (1))) 2 := by
  exact de_w_neg q s _ 2 (de_w_node55 q s)

private theorem de_w_node57 (q s : ℕ) : deWB q s (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) 3 := by
  exact de_w_add q s _ _ 2 (de_w_weaken q s _ 1 2 (de_w_node0 q s) (by decide)) (de_w_node56 q s)

private theorem de_w_node58 (q s : ℕ) : deWB q s (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)) 6 := by
  exact de_w_mul q s _ _ 3 (de_w_node57 q s) (de_w_weaken q s _ 1 3 (de_w_node33 q s) (by decide))

private theorem de_w_node59 (q s : ℕ) : deWB q s (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)) (q)) 7 := by
  exact de_w_shift q s _ _ 6 1 (de_w_node58 q s) (by omega)

private theorem de_w_node60 (q s : ℕ) : deWB q s (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)) (q))) 7 := by
  exact de_w_neg q s _ 7 (de_w_node59 q s)

private theorem de_w_node61 (q s : ℕ) : deWB q s (.add (.add (.pow2 (2*q+2)) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (q)))) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)) (q)))) 9 := by
  exact de_w_add q s _ _ 8 (de_w_node54 q s) (de_w_weaken q s _ 7 8 (de_w_node60 q s) (by decide))

private theorem de_w_node62 (q s : ℕ) : deWB q s (.mul (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1))) 12 := by
  exact de_w_mul q s _ _ 6 (de_w_node51 q s) (de_w_node58 q s)

private theorem de_w_node63 (q s : ℕ) : deWB q s (.shift (.mul (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1))) (1)) 13 := by
  exact de_w_shift q s _ _ 12 1 (de_w_node62 q s) (by omega)

private theorem de_w_node64 (q s : ℕ) : deWB q s (.neg (.shift (.mul (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1))) (1))) 13 := by
  exact de_w_neg q s _ 13 (de_w_node63 q s)

private theorem de_w_node65 (q s : ℕ) : deWB q s (.add (.add (.add (.pow2 (2*q+2)) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (q)))) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)) (q)))) (.neg (.shift (.mul (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1))) (1)))) 14 := by
  exact de_w_add q s _ _ 13 (de_w_weaken q s _ 9 13 (de_w_node61 q s) (by decide)) (de_w_node64 q s)

private theorem de_w_node66 (q s : ℕ) : deWB q s (.pow2 (q)) 1 := by
  exact de_w_pow q s _ 1 (by omega)

private theorem de_w_node67 (q s : ℕ) : deWB q s (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0))) 7 := by
  exact de_w_add q s _ _ 6 (de_w_weaken q s _ 1 6 (de_w_node66 q s) (by decide)) (de_w_node51 q s)

private theorem de_w_node68 (q s : ℕ) : deWB q s (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1))) 7 := by
  exact de_w_add q s _ _ 6 (de_w_weaken q s _ 1 6 (de_w_node66 q s) (by decide)) (de_w_node58 q s)

private theorem de_w_node69 (q s : ℕ) : deWB q s (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)))) 14 := by
  exact de_w_mul q s _ _ 7 (de_w_node67 q s) (de_w_node68 q s)

private theorem de_w_node70 (q s : ℕ) : deWB q s (.shift (.input 4) (1)) 2 := by
  exact de_w_shift q s _ _ 1 1 (de_w_node10 q s) (by omega)

private theorem de_w_node71 (q s : ℕ) : deWB q s (.neg (.shift (.input 4) (1))) 2 := by
  exact de_w_neg q s _ 2 (de_w_node70 q s)

private theorem de_w_node72 (q s : ℕ) : deWB q s (.add (.pow2 (0)) (.neg (.shift (.input 4) (1)))) 3 := by
  exact de_w_add q s _ _ 2 (de_w_weaken q s _ 1 2 (de_w_node0 q s) (by decide)) (de_w_node71 q s)

private theorem de_w_node73 (q s : ℕ) : deWB q s (.mul (.add (.pow2 (0)) (.neg (.shift (.input 4) (1)))) (.input 0)) 6 := by
  exact de_w_mul q s _ _ 3 (de_w_node72 q s) (de_w_weaken q s _ 1 3 (de_w_node29 q s) (by decide))

private theorem de_w_node74 (q s : ℕ) : deWB q s (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 4) (1)))) (.input 0))) 7 := by
  exact de_w_add q s _ _ 6 (de_w_weaken q s _ 1 6 (de_w_node66 q s) (by decide)) (de_w_node73 q s)

private theorem de_w_node75 (q s : ℕ) : deWB q s (.shift (.input 5) (1)) 2 := by
  exact de_w_shift q s _ _ 1 1 (de_w_node19 q s) (by omega)

private theorem de_w_node76 (q s : ℕ) : deWB q s (.neg (.shift (.input 5) (1))) 2 := by
  exact de_w_neg q s _ 2 (de_w_node75 q s)

private theorem de_w_node77 (q s : ℕ) : deWB q s (.add (.pow2 (0)) (.neg (.shift (.input 5) (1)))) 3 := by
  exact de_w_add q s _ _ 2 (de_w_weaken q s _ 1 2 (de_w_node0 q s) (by decide)) (de_w_node76 q s)

private theorem de_w_node78 (q s : ℕ) : deWB q s (.mul (.add (.pow2 (0)) (.neg (.shift (.input 5) (1)))) (.input 1)) 6 := by
  exact de_w_mul q s _ _ 3 (de_w_node77 q s) (de_w_weaken q s _ 1 3 (de_w_node33 q s) (by decide))

private theorem de_w_node79 (q s : ℕ) : deWB q s (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 5) (1)))) (.input 1))) 7 := by
  exact de_w_add q s _ _ 6 (de_w_weaken q s _ 1 6 (de_w_node66 q s) (by decide)) (de_w_node78 q s)

private theorem de_w_node80 (q s : ℕ) : deWB q s (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 4) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 5) (1)))) (.input 1)))) 14 := by
  exact de_w_mul q s _ _ 7 (de_w_node74 q s) (de_w_node79 q s)

private theorem de_w_node81 (q s : ℕ) : deWB q s (.mul (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)))) (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 4) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 5) (1)))) (.input 1))))) 28 := by
  exact de_w_mul q s _ _ 14 (de_w_node69 q s) (de_w_node80 q s)

private theorem de_w_node82 (q s : ℕ) : deWB q s (.mul (.add (.add (.add (.pow2 (2*q+2)) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (q)))) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)) (q)))) (.neg (.shift (.mul (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1))) (1)))) (.mul (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)))) (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 4) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 5) (1)))) (.input 1)))))) 56 := by
  exact de_w_mul q s _ _ 28 (de_w_weaken q s _ 14 28 (de_w_node65 q s) (by decide)) (de_w_node81 q s)

private theorem de_w_node83 (q s : ℕ) : deWB q s (.mul (.add (.pow2 (0)) (.pow2 (1))) (.mul (.add (.add (.add (.pow2 (2*q+2)) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (q)))) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)) (q)))) (.neg (.shift (.mul (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1))) (1)))) (.mul (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)))) (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 4) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 5) (1)))) (.input 1))))))) 112 := by
  exact de_w_mul q s _ _ 56 (de_w_weaken q s _ 3 56 (de_w_node27 q s) (by decide)) (de_w_node82 q s)

private theorem de_w_node84 (q s : ℕ) : deWB q s (.neg (.mul (.add (.pow2 (0)) (.pow2 (1))) (.mul (.add (.add (.add (.pow2 (2*q+2)) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (q)))) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)) (q)))) (.neg (.shift (.mul (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1))) (1)))) (.mul (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)))) (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 4) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 5) (1)))) (.input 1)))))))) 112 := by
  exact de_w_neg q s _ 112 (de_w_node83 q s)

private theorem de_w_node85 (q s : ℕ) : deWB q s (.add (.mul (.add (.pow2 (3)) (.pow2 (4))) (.mul (.mul (.add (.add (.add (.pow2 (0)) (.neg (.input 2))) (.neg (.input 4))) (.shift (.mul (.input 2) (.input 4)) (1))) (.add (.add (.add (.pow2 (0)) (.neg (.input 3))) (.neg (.input 5))) (.shift (.mul (.input 3) (.input 5)) (1)))) (.shift (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2)))) (2*q)))) (.neg (.mul (.add (.pow2 (0)) (.pow2 (1))) (.mul (.add (.add (.add (.pow2 (2*q+2)) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (q)))) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)) (q)))) (.neg (.shift (.mul (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1))) (1)))) (.mul (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)))) (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 4) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 5) (1)))) (.input 1))))))))) 113 := by
  exact de_w_add q s _ _ 112 (de_w_weaken q s _ 60 112 (de_w_node46 q s) (by decide)) (de_w_node84 q s)

private theorem de_w_node86 (q s : ℕ) : deWB q s (.mul (.add (.pow2 (0)) (.neg (.input 6))) (.add (.mul (.add (.pow2 (3)) (.pow2 (4))) (.mul (.mul (.add (.add (.add (.pow2 (0)) (.neg (.input 2))) (.neg (.input 4))) (.shift (.mul (.input 2) (.input 4)) (1))) (.add (.add (.add (.pow2 (0)) (.neg (.input 3))) (.neg (.input 5))) (.shift (.mul (.input 3) (.input 5)) (1)))) (.shift (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2)))) (2*q)))) (.neg (.mul (.add (.pow2 (0)) (.pow2 (1))) (.mul (.add (.add (.add (.pow2 (2*q+2)) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (q)))) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)) (q)))) (.neg (.shift (.mul (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1))) (1)))) (.mul (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)))) (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 4) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 5) (1)))) (.input 1)))))))))) 226 := by
  exact de_w_mul q s _ _ 113 (de_w_weaken q s _ 2 113 (de_w_node3 q s) (by decide)) (de_w_node85 q s)

private theorem de_w_node87 (q s : ℕ) : deWB q s (.add (.shift (.input 2) (1)) (.shift (.input 3) (1))) 3 := by
  exact de_w_add q s _ _ 2 (de_w_node48 q s) (de_w_node55 q s)

private theorem de_w_node88 (q s : ℕ) : deWB q s (.mul (.input 2) (.input 3)) 2 := by
  exact de_w_mul q s _ _ 1 (de_w_node7 q s) (de_w_node16 q s)

private theorem de_w_node89 (q s : ℕ) : deWB q s (.neg (.mul (.input 2) (.input 3))) 2 := by
  exact de_w_neg q s _ 2 (de_w_node88 q s)

private theorem de_w_node90 (q s : ℕ) : deWB q s (.add (.add (.shift (.input 2) (1)) (.shift (.input 3) (1))) (.neg (.mul (.input 2) (.input 3)))) 4 := by
  exact de_w_add q s _ _ 3 (de_w_node87 q s) (de_w_weaken q s _ 2 3 (de_w_node89 q s) (by decide))

private theorem de_w_node91 (q s : ℕ) : deWB q s (.mul (.mul (.add (.add (.add (.pow2 (0)) (.neg (.input 2))) (.neg (.input 4))) (.shift (.mul (.input 2) (.input 4)) (1))) (.add (.add (.add (.pow2 (0)) (.neg (.input 3))) (.neg (.input 5))) (.shift (.mul (.input 3) (.input 5)) (1)))) (.add (.add (.shift (.input 2) (1)) (.shift (.input 3) (1))) (.neg (.mul (.input 2) (.input 3))))) 16 := by
  exact de_w_mul q s _ _ 8 (de_w_node25 q s) (de_w_weaken q s _ 4 8 (de_w_node90 q s) (by decide))

private theorem de_w_node92 (q s : ℕ) : deWB q s (.mul (.input 6) (.mul (.mul (.add (.add (.add (.pow2 (0)) (.neg (.input 2))) (.neg (.input 4))) (.shift (.mul (.input 2) (.input 4)) (1))) (.add (.add (.add (.pow2 (0)) (.neg (.input 3))) (.neg (.input 5))) (.shift (.mul (.input 3) (.input 5)) (1)))) (.add (.add (.shift (.input 2) (1)) (.shift (.input 3) (1))) (.neg (.mul (.input 2) (.input 3)))))) 32 := by
  exact de_w_mul q s _ _ 16 (de_w_weaken q s _ 1 16 (de_w_node1 q s) (by decide)) (de_w_node91 q s)

private theorem de_w_node93 (q s : ℕ) : deWB q s (.add (.mul (.add (.pow2 (0)) (.neg (.input 6))) (.add (.mul (.add (.pow2 (3)) (.pow2 (4))) (.mul (.mul (.add (.add (.add (.pow2 (0)) (.neg (.input 2))) (.neg (.input 4))) (.shift (.mul (.input 2) (.input 4)) (1))) (.add (.add (.add (.pow2 (0)) (.neg (.input 3))) (.neg (.input 5))) (.shift (.mul (.input 3) (.input 5)) (1)))) (.shift (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2)))) (2*q)))) (.neg (.mul (.add (.pow2 (0)) (.pow2 (1))) (.mul (.add (.add (.add (.pow2 (2*q+2)) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (q)))) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)) (q)))) (.neg (.shift (.mul (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1))) (1)))) (.mul (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)))) (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 4) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 5) (1)))) (.input 1)))))))))) (.mul (.input 6) (.mul (.mul (.add (.add (.add (.pow2 (0)) (.neg (.input 2))) (.neg (.input 4))) (.shift (.mul (.input 2) (.input 4)) (1))) (.add (.add (.add (.pow2 (0)) (.neg (.input 3))) (.neg (.input 5))) (.shift (.mul (.input 3) (.input 5)) (1)))) (.add (.add (.shift (.input 2) (1)) (.shift (.input 3) (1))) (.neg (.mul (.input 2) (.input 3))))))) 227 := by
  exact de_w_add q s _ _ 226 (de_w_node86 q s) (de_w_weaken q s _ 32 226 (de_w_node92 q s) (by decide))

private theorem de_w_node94 (q s : ℕ) : deWB q s (.shift (.add (.mul (.add (.pow2 (0)) (.neg (.input 6))) (.add (.mul (.add (.pow2 (3)) (.pow2 (4))) (.mul (.mul (.add (.add (.add (.pow2 (0)) (.neg (.input 2))) (.neg (.input 4))) (.shift (.mul (.input 2) (.input 4)) (1))) (.add (.add (.add (.pow2 (0)) (.neg (.input 3))) (.neg (.input 5))) (.shift (.mul (.input 3) (.input 5)) (1)))) (.shift (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2)))) (2*q)))) (.neg (.mul (.add (.pow2 (0)) (.pow2 (1))) (.mul (.add (.add (.add (.pow2 (2*q+2)) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (q)))) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)) (q)))) (.neg (.shift (.mul (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1))) (1)))) (.mul (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)))) (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 4) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 5) (1)))) (.input 1)))))))))) (.mul (.input 6) (.mul (.mul (.add (.add (.add (.pow2 (0)) (.neg (.input 2))) (.neg (.input 4))) (.shift (.mul (.input 2) (.input 4)) (1))) (.add (.add (.add (.pow2 (0)) (.neg (.input 3))) (.neg (.input 5))) (.shift (.mul (.input 3) (.input 5)) (1)))) (.add (.add (.shift (.input 2) (1)) (.shift (.input 3) (1))) (.neg (.mul (.input 2) (.input 3))))))) (s)) 228 := by
  exact de_w_shift q s _ _ 227 1 (de_w_node93 q s) (by omega)

private theorem de_w_node95 (q s : ℕ) : deWB q s (.mul (.add (.add (.add (.pow2 (2*q+2)) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (q)))) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)) (q)))) (.neg (.shift (.mul (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1))) (1)))) (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2))))) 28 := by
  exact de_w_mul q s _ _ 14 (de_w_node65 q s) (de_w_weaken q s _ 13 14 (de_w_node43 q s) (by decide))

private theorem de_w_node96 (q s : ℕ) : deWB q s (.shift (.mul (.add (.add (.add (.pow2 (2*q+2)) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (q)))) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)) (q)))) (.neg (.shift (.mul (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1))) (1)))) (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2))))) (4)) 32 := by
  exact de_w_shift q s _ _ 28 4 (de_w_node95 q s) (by omega)

private theorem de_w_node97 (q s : ℕ) : deWB q s (.mul (.add (.pow2 (0)) (.neg (.input 6))) (.shift (.mul (.add (.add (.add (.pow2 (2*q+2)) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (q)))) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)) (q)))) (.neg (.shift (.mul (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1))) (1)))) (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2))))) (4))) 64 := by
  exact de_w_mul q s _ _ 32 (de_w_weaken q s _ 2 32 (de_w_node3 q s) (by decide)) (de_w_node96 q s)

private theorem de_w_node98 (q s : ℕ) : deWB q s (.mul (.input 6) (.pow2 (3))) 8 := by
  exact de_w_mul q s _ _ 4 (de_w_weaken q s _ 1 4 (de_w_node1 q s) (by decide)) (de_w_node4 q s)

private theorem de_w_node99 (q s : ℕ) : deWB q s (.add (.mul (.add (.pow2 (0)) (.neg (.input 6))) (.shift (.mul (.add (.add (.add (.pow2 (2*q+2)) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (q)))) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)) (q)))) (.neg (.shift (.mul (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1))) (1)))) (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2))))) (4))) (.mul (.input 6) (.pow2 (3)))) 65 := by
  exact de_w_add q s _ _ 64 (de_w_node97 q s) (de_w_weaken q s _ 8 64 (de_w_node98 q s) (by decide))

private theorem de_w_node100 (q s : ℕ) : deWB q s (.ratio (.shift (.add (.mul (.add (.pow2 (0)) (.neg (.input 6))) (.add (.mul (.add (.pow2 (3)) (.pow2 (4))) (.mul (.mul (.add (.add (.add (.pow2 (0)) (.neg (.input 2))) (.neg (.input 4))) (.shift (.mul (.input 2) (.input 4)) (1))) (.add (.add (.add (.pow2 (0)) (.neg (.input 3))) (.neg (.input 5))) (.shift (.mul (.input 3) (.input 5)) (1)))) (.shift (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2)))) (2*q)))) (.neg (.mul (.add (.pow2 (0)) (.pow2 (1))) (.mul (.add (.add (.add (.pow2 (2*q+2)) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (q)))) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)) (q)))) (.neg (.shift (.mul (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1))) (1)))) (.mul (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)))) (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 4) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 5) (1)))) (.input 1)))))))))) (.mul (.input 6) (.mul (.mul (.add (.add (.add (.pow2 (0)) (.neg (.input 2))) (.neg (.input 4))) (.shift (.mul (.input 2) (.input 4)) (1))) (.add (.add (.add (.pow2 (0)) (.neg (.input 3))) (.neg (.input 5))) (.shift (.mul (.input 3) (.input 5)) (1)))) (.add (.add (.shift (.input 2) (1)) (.shift (.input 3) (1))) (.neg (.mul (.input 2) (.input 3))))))) (s)) (.add (.mul (.add (.pow2 (0)) (.neg (.input 6))) (.shift (.mul (.add (.add (.add (.pow2 (2*q+2)) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (q)))) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)) (q)))) (.neg (.shift (.mul (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1))) (1)))) (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2))))) (4))) (.mul (.input 6) (.pow2 (3))))) 230 := by
  exact de_w_ratio q s _ _ 228 (de_w_node94 q s) (de_w_weaken q s _ 65 228 (de_w_node99 q s) (by decide))

private theorem de_w_node101 (q s : ℕ) : deWB q s (.pow2 (s+5)) 6 := by
  exact de_w_pow q s _ 6 (by omega)

private theorem de_w_node102 (q s : ℕ) : deWB q s (.add (.ratio (.shift (.add (.mul (.add (.pow2 (0)) (.neg (.input 6))) (.add (.mul (.add (.pow2 (3)) (.pow2 (4))) (.mul (.mul (.add (.add (.add (.pow2 (0)) (.neg (.input 2))) (.neg (.input 4))) (.shift (.mul (.input 2) (.input 4)) (1))) (.add (.add (.add (.pow2 (0)) (.neg (.input 3))) (.neg (.input 5))) (.shift (.mul (.input 3) (.input 5)) (1)))) (.shift (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2)))) (2*q)))) (.neg (.mul (.add (.pow2 (0)) (.pow2 (1))) (.mul (.add (.add (.add (.pow2 (2*q+2)) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (q)))) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)) (q)))) (.neg (.shift (.mul (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1))) (1)))) (.mul (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)))) (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 4) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 5) (1)))) (.input 1)))))))))) (.mul (.input 6) (.mul (.mul (.add (.add (.add (.pow2 (0)) (.neg (.input 2))) (.neg (.input 4))) (.shift (.mul (.input 2) (.input 4)) (1))) (.add (.add (.add (.pow2 (0)) (.neg (.input 3))) (.neg (.input 5))) (.shift (.mul (.input 3) (.input 5)) (1)))) (.add (.add (.shift (.input 2) (1)) (.shift (.input 3) (1))) (.neg (.mul (.input 2) (.input 3))))))) (s)) (.add (.mul (.add (.pow2 (0)) (.neg (.input 6))) (.shift (.mul (.add (.add (.add (.pow2 (2*q+2)) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (q)))) (.neg (.shift (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)) (q)))) (.neg (.shift (.mul (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1))) (1)))) (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2))))) (4))) (.mul (.input 6) (.pow2 (3))))) (.pow2 (s+5))) 231 := by
  exact de_w_add q s _ _ 230 (de_w_node100 q s) (de_w_weaken q s _ 6 230 (de_w_node101 q s) (by decide))

private theorem de_width (q s : ℕ) :
    booleanSignedExprWidth (q+1) (q1NodalDirectEntryExpr q s) ≤ 1024*(q+s+1) := by
  have h : deWB q s (q1NodalDirectEntryExpr q s) 231 := by
    simpa only [q1NodalDirectEntryExpr,q1NodalDirectEntryQuotientExpr,
      q1NodalDirectExprNumerator,q1NodalDirectExprDenominator,q1NodalDirectExprSelect,
      q1NodalDirectExprP,q1NodalDirectExprZeroP,q1NodalDirectExprG,q1NodalDirectExprM,
      q1NodalDirectExprA,q1NodalDirectExprV,q1NodalDirectExprDelta,q1NodalDirectExprEqBit,
      q1NodalDirectExprX,q1NodalDirectExprY,q1NodalDirectExprSign,q1NodalDirectExprSub,
      q1NodalDirectExprThree,q1NodalDirectExprTwentyFour] using de_w_node102 q s
  exact h.trans (Nat.mul_le_mul_right _ (by decide : 231≤1024))

/-- The exact program has a constant expression structure and paid local resources. -/
theorem q1_nodal_direct_entry_resources :
  ∀ (N p : ℕ),
  let P := q1NodalDirectEntryProgram N p
  let C := q1NodalDirectEntryNodeBound N p
  let m := q1NodalDirectEntryThresholdBits p
  let gs := booleanDAGSteps P.graph P.output
  let q := q1NodalDirectEntryPrecision N p
  let s := q1NodalDirectEntryScaleBits p
  let E := q1NodalDirectEntryExpr q s
  booleanSignedExprSize E ≤ 512 ∧
    booleanSignedExprWidth (q+1) E ≤ 1024*(q+s+1) ∧
    booleanSignedExprBudget (q+1) E ≤
      64*booleanSignedExprSize E*(booleanSignedExprWidth (q+1) E+1)^2 ∧
    P.nodes ≤ C ∧ reflectionLegal gs ∧ gs.length ≤ 30*C+m ∧
    QueryCount (reflectionCompile gs) = 0 ∧ GateCount (reflectionCompile gs) = gs.length ∧
    q1FrequencyRitzInputWidth N.size+P.nodes+m ≤ q1FrequencyRitzInputWidth N.size+C+m := by
  intro N p
  dsimp only
  let q := q1NodalDirectEntryPrecision N p
  let s := q1NodalDirectEntryScaleBits p
  let E := q1NodalDirectEntryExpr q s
  have he := boolean_signed_expr_resources (q+1) E
  have hn : (q1NodalDirectEntryProgram N p).nodes ≤ q1NodalDirectEntryNodeBound N p := by
    have hp := de_prefix_size N N.size q
    change (q1NodalDirectEntryPrefix N N.size q).nodes+
      (booleanSignedExprProgram (q+1) E).nodes ≤ _
    change _ ≤ 2*q1CosWordNodeBound N N.size q+6*N.size+2+booleanSignedExprBudget (q+1) E
    omega
  have hd := boolean_dag_resources (q1NodalDirectEntryProgram N p).graph
    (q1NodalDirectEntryProgram N p).output
  refine ⟨?_,?_,he.2.1,hn,hd.1,?_,hd.2.2.1,hd.2.2.2,by omega⟩
  · change 282 ≤ 512
    norm_num
  · exact de_width q s
  · exact hd.2.1.trans (by omega)


attribute [local irreducible] booleanSignedExprWidth q1NodalDirectEntryExpr
  q1NodalDirectEntryQuotientExpr q1NodalDirectEntryFullProgram q1SignedThresholdScan

private theorem de_threshold_of_value (N p : ℕ) (x : Reg (q1FrequencyRitzInputWidth N.size))
    (z : ℤ)
    (hz : -(18*(2:ℤ)^(q1NodalDirectEntryScaleBits p))≤z ∧
      z≤18*(2:ℤ)^(q1NodalDirectEntryScaleBits p))
    (hv : let q := q1NodalDirectEntryPrecision N p
      let s := q1NodalDirectEntryScaleBits p
      let W := booleanSignedExprWidth (q+1) (q1NodalDirectEntryExpr q s)
      let a := deWord (q1NodalDirectEntryFullProgram N p) x
      booleanWordSignedValue W (fun k => a k.castSucc) (a (Fin.last W)) =
        z+(2:ℤ)^(s+5)) :
    q1NodalDirectEntryResult N p x = q1SignedThresholdWord (q1NodalDirectEntryScaleBits p) z := by
  let s := q1NodalDirectEntryScaleBits p
  let m := q1NodalDirectEntryThresholdBits p
  let W := booleanSignedExprWidth (q1NodalDirectEntryPrecision N p+1) (q1NodalDirectEntryExpr
    (q1NodalDirectEntryPrecision N p) s)
  let a := deWord (q1NodalDirectEntryFullProgram N p) x
  have hm : m ≤ W := by
    simpa only [m,W,s,q1NodalDirectEntryThresholdBits,q1NodalDirectEntryScaleBits,
      Nat.add_assoc] using de_out_width (q1NodalDirectEntryPrecision N p) (p+8)

  have ht := q1_signed_threshold_word s z hz
  dsimp only at ht
  have hval : booleanWordSignedValue W (fun k => a k.castSucc) (a (Fin.last W)) =
      (q1SignedThresholdScan s z).threshold := by
    rw [q1_signed_threshold_value]
    change booleanWordSignedValue W (fun k => a k.castSucc) (a (Fin.last W)) = z+(2:ℤ)^(s+5) at hv
    have hp : (2:ℤ)^(s+5) = 32*(2:ℤ)^s := by ring
    rw [hp] at hv
    exact hv
  have hfit : (q1SignedThresholdScan s z).threshold < (2:ℤ)^m := ht.2.1
  have hlo := de_low_nat W m hm a _ ht.1 hfit hval
  apply (bitVecEquiv m).injective
  apply Fin.ext
  apply Int.natCast_inj.mp
  change ((bitVecEquiv m (fun j => a ⟨(Fin.rev j).val,by
    have hi : (Fin.rev j).val<W := (Fin.rev j).isLt.trans_le hm
    exact Nat.lt_succ_of_lt hi⟩)).val : ℤ) = _
  exact hlo.trans ht.2.2.symm


/-- The actual graph produces the canonical signed threshold on every valid label. -/
theorem q1_nodal_direct_entry_word :
  ∀ (N : ℕ) [NeZero N] (p : ℕ) (j l : Fin N) (e f : Fin 2 × Fin 2),
  let s := q1NodalDirectEntryScaleBits p
  let R := q1NodalDirectEntryInteger N p j l e f
  (-(18*(2 : ℤ)^s) ≤ R ∧ R ≤ 18*(2 : ℤ)^s) ∧
    q1NodalDirectEntryResult N p (q1FrequencyRitzInput N j l e f) =
      q1SignedThresholdWord s R := by
  intro N _ p j l e f
  dsimp only
  have hr := de_integer_range N p j l e f
  exact ⟨hr,de_threshold_of_value N p (q1FrequencyRitzInput N j l e f) _ hr
    (de_full_value N p j l e f)⟩

/-- The same program's comparison signal approximates the original unrotated block entry. -/
theorem q1_nodal_direct_entry_signal_error :
  ∀ (N : ℕ) [NeZero N] (p : ℕ) (j l : Fin N) (e f : Fin 2 × Fin 2),
  ‖(32 : ℂ) * (q1ComparisonValue (q1NodalDirectEntryThresholdBits p)
      (q1NodalDirectEntryResult N p (q1FrequencyRitzInput N j l e f)) : ℂ) -
      q1NodalRationalRitzBlock N (j,l) e f‖ ≤ 1/(2 : ℝ)^(p+4) := by
  intro N _ p j l e f
  let s := q1NodalDirectEntryScaleBits p
  let R := q1NodalDirectEntryInteger N p j l e f
  have hw := q1_nodal_direct_entry_word N p j l e f
  dsimp only at hw
  rw [hw.2]
  change ‖(32:ℂ)*(q1ComparisonValue (s+6) (q1SignedThresholdWord s R):ℂ)-
    q1NodalRationalRitzBlock N (j,l) e f‖≤_
  rw [(q1_signed_threshold_mean s R hw.1).1,de_real_block]
  have he : (32:ℂ)*(((R:ℝ)/(32*(2:ℝ)^s):ℝ):ℂ)=(((R:ℝ)/(2:ℝ)^s:ℝ):ℂ) := by
    push_cast
    field_simp
  rw [he,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact de_integer_error N p j l e f


end QuantumAlgorithmResearch.RitzQuantumAccess
