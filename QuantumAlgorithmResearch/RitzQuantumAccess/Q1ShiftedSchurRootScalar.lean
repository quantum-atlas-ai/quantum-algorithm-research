import QuantumAlgorithmResearch.RitzQuantumAccess.Q1CosWord
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurPositiveGuard
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
set_option backward.isDefEq.respectTransparency false
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Temp-only, uncompiled candidate. Scalar consumers of the ACTUAL native
cosine word and ACTUAL guarded original-label weights. No correct cosine,
weight, gap, branch decision or normalization promise is an input. This does
not prove raw bracket splice, whole search accuracy or native PREP semantics.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurRootScalar
set_option autoImplicit false
attribute [local irreducible] q1ShiftedSchurProducedWeight q1CosWordValue

/-- Decode the real existing native graph at an actual legal angle-grid label.
The graph's native input width is (2^b).size, not b. -/
def nativeCos (b qe : ℕ) (j : Fin (2^b)) : ℤ :=
  q1CosWordValue (2^b) (2^b).size qe
    (booleanWordEncode (2^b).size j.val)

noncomputable def epsilon (qe : ℕ) : ℝ :=
  2/(2:ℝ)^qe+1/(2:ℝ)^qe+1/(2:ℝ)^(qe+2)

private theorem square_stability (u c eps : ℝ)
    (hu : -1≤u ∧ u≤1) (hc : -1≤c ∧ c≤1)
    (heps : 0≤eps) (herr : |u-c|≤eps) : |u^2-c^2|≤2*eps := by
  have huabs : |u|≤1 := abs_le.mpr hu
  have hcabs : |c|≤1 := abs_le.mpr hc
  have hsum : |u+c|≤2 := (abs_add_le u c).trans (by linarith)
  calc
    |u^2-c^2|=|u-c| * |u+c| := by
      rw [←abs_mul]
      congr 1
      ring
    _ ≤ eps*2 := mul_le_mul herr hsum (abs_nonneg (u+c)) heps
    _ = 2*eps := by ring

/-- Actual graph readback and the primitive's proved clipping/error bounds
imply squared-cosine error at most twice the primitive error. -/
theorem native_cosine_square_error (b qe : ℕ) (j : Fin (2^b)) :
    |((nativeCos b qe j : ℝ)/(2:ℝ)^qe)^2-
      (Real.cos (Real.pi*(j.val:ℝ)/((2^b:ℕ):ℝ)))^2|≤2*epsilon qe := by
  have hlabel := q1_cos_word_label (2^b) j qe
  have hb := q1_angle_cosine_bounds (2^b) j qe qe qe
  have he := q1_angle_cosine_error (2^b) j qe qe qe
  have hcos : -1≤q1AliasCos (2^b) j ∧ q1AliasCos (2^b) j≤1 := by
    exact ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have hp : 0≤epsilon qe := by unfold epsilon; positivity
  have hs := square_stability
    ((q1AngleCosineNumerator (2^b) j qe qe qe : ℝ)/(2:ℝ)^qe)
    (q1AliasCos (2^b) j) (epsilon qe) hb hcos hp he
  simpa only [nativeCos,hlabel,q1AliasCos] using hs

/-- Internal exact ordered-field bridge. Its total positivity will be
DISCHARGED from original labels in the public theorem below. -/
private theorem integer_crossmul_iff (qe : ℕ) (A w0 w2 : ℤ)
    (hT : 0<2*w0+w2) :
    ((2:ℤ)^(2*qe)*(2*w0)≤A^2*(2*w0+w2)) ↔
      2*(w0:ℝ)/(2*(w0:ℝ)+(w2:ℝ))≤((A:ℝ)/(2:ℝ)^qe)^2 := by
  have ht : 0<2*(w0:ℝ)+(w2:ℝ) := by exact_mod_cast hT
  have hcast : ((2:ℤ)^(2*qe)*(2*w0)≤A^2*(2*w0+w2)) ↔
      (2:ℝ)^(2*qe)*(2*(w0:ℝ))≤(A:ℝ)^2*(2*(w0:ℝ)+(w2:ℝ)) := by
    constructor <;> intro h <;> exact_mod_cast h
  rw [hcast,div_pow,div_le_div_iff₀ ht (by positivity)]
  rw [show 2*qe=qe*2 by omega,pow_mul]
  constructor <;> intro h <;> nlinarith only [h]

/-- Original frequency labels produce the actual weights. The true/false
branches of their ACTUAL integer cross-product test satisfy the noisy endpoint
inequalities. Grid label j is arbitrary legal Fin(2^b); no midpoint, correct
comparison, cosine value, positive total or probability is supplied.

Precision Q+2n+4 guarantees the native weight total is positive even at k=0.
Root evaluation precision qe and grid exponent b are independent of it. -/
theorem actual_integer_noisy_branches (n Q b qe : ℕ)
    (k l : Fin (2^n)) (e : Fin 2) (hne : q1AliasIndex (2^n) e l≠0)
    (j : Fin (2^b)) :
    let qw := Q+2*n+4
    let x := q1NodalGreenInput (2^n) k l (0,e)
    let w0 := q1ShiftedSchurProducedWeight (2^n) (2^n).size qw 0 x
    let w2 := q1ShiftedSchurProducedWeight (2^n) (2^n).size qw 1 x
    let A := nativeCos b qe j
    let p : ℝ := 2*(w0:ℝ)/(2*(w0:ℝ)+(w2:ℝ))
    let F := (Real.cos (Real.pi*(j.val:ℝ)/((2^b:ℕ):ℝ)))^2
    let keep := (2:ℤ)^(2*qe)*(2*w0)≤A^2*(2*w0+w2)
    0<2*w0+w2 ∧ 0≤p ∧ p≤1 ∧
      (keep ↔ p≤((A:ℝ)/(2:ℝ)^qe)^2) ∧
      (keep → p-2*epsilon qe≤F) ∧ (¬keep → F≤p+2*epsilon qe) := by
  let qw := Q+2*n+4
  let x := q1NodalGreenInput (2^n) k l (0,e)
  let w0 := q1ShiftedSchurProducedWeight (2^n) (2^n).size qw 0 x
  let w2 := q1ShiftedSchurProducedWeight (2^n) (2^n).size qw 1 x
  let A := nativeCos b qe j
  let p : ℝ := 2*(w0:ℝ)/(2*(w0:ℝ)+(w2:ℝ))
  let F := (Real.cos (Real.pi*(j.val:ℝ)/((2^b:ℕ):ℝ)))^2
  let G := ((A:ℝ)/(2:ℝ)^qe)^2
  let keep := (2:ℤ)^(2*qe)*(2*w0)≤A^2*(2*w0+w2)
  have hp := q1_shifted_schur_actual_dyadic_produced_total_pos n Q k l e hne
  change 0<2*w0+w2 at hp
  have hn := q1_shifted_schur_actual_produced_weights_nonneg (2^n) k l e qw
  change 0≤w0 ∧ 0≤w2 at hn
  have ht : 0<2*(w0:ℝ)+(w2:ℝ) := by exact_mod_cast hp
  have h0 : (0:ℝ)≤(w0:ℝ) := by exact_mod_cast hn.1
  have h2 : (0:ℝ)≤(w2:ℝ) := by exact_mod_cast hn.2
  have hplo : 0≤p := div_nonneg (by positivity) ht.le
  have hphi : p≤1 := by
    dsimp only [p]
    apply (div_le_iff₀ ht).mpr
    nlinarith
  have hi : keep ↔ p≤G := integer_crossmul_iff qe A w0 w2 hp
  have he := native_cosine_square_error b qe j
  change |G-F|≤2*epsilon qe at he
  have he' := abs_le.mp he
  change 0<2*w0+w2 ∧ 0≤p ∧ p≤1 ∧
    (keep ↔ p≤G) ∧ (keep → p-2*epsilon qe≤F) ∧
      (¬keep → F≤p+2*epsilon qe)
  refine ⟨hp,hplo,hphi,hi,?_,?_⟩
  · intro hk
    have hpg := hi.mp hk
    linarith
  · intro hk
    have hgp : G<p := lt_of_not_ge (fun h => hk (hi.mpr h))
    linarith

/-- Exact derivative-free identity. This keeps the true squared-cosine
increment constant ONE rather than the weaker constant two. -/
theorem cosine_square_difference (a b : ℝ) :
    (Real.cos a)^2-(Real.cos b)^2 =
      -(Real.sin (a+b)*Real.sin (a-b)) := by
  rw [Real.cos_sq,Real.cos_sq]
  have h := Real.cos_sub_cos (2*a) (2*b)
  rw [show (2*a+2*b)/2=a+b by ring,
    show (2*a-2*b)/2=a-b by ring] at h
  nlinarith only [h]

/-- Global real cos² Lipschitz bound, available for the true function even
when every approximate native sample is nonmonotone. -/
theorem cosine_square_lipschitz (a b : ℝ) :
    |(Real.cos a)^2-(Real.cos b)^2|≤|a-b| := by
  rw [cosine_square_difference,abs_neg,abs_mul]
  calc
    |Real.sin (a+b)| * |Real.sin (a-b)| ≤ 1*|a-b| :=
      mul_le_mul (Real.abs_sin_le_one _) Real.abs_sin_le_abs
        (abs_nonneg _) (by norm_num)
    _ = |a-b| := one_mul _

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurRootScalar
