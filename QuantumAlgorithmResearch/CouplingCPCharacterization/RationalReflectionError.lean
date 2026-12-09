import QuantumAlgorithmResearch.CouplingCPCharacterization.RationalCompletionReference
import Mathlib.Analysis.CStarAlgebra.Matrix
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.RationalLDL
set_option backward.isDefEq.respectTransparency false
/-! # L2 reflection perturbation and actual rounded-update error

Directions are D-by-1 real matrices with the scoped L2 operator norm,
not functions with the default maximum-coordinate norm. Their Gram identity
connects this norm to the sum of coordinate squares. Normalization and
projector comparison give the Householder perturbation bound. The actual
stored update then satisfies E_next <= 10D(E+2^-h) under explicit current
reference/error hypotheses. The source endpoint follows the actual branch,
uses the first returned table for the optional second update, and returns
the final table error with one recurrence application per reflection.
The actual fold and guard-budget invariant are not proved here.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
set_option autoImplicit false
set_option maxHeartbeats 700000
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable def directionColumn {D : ℕ} (v : Fin D → ℝ) : Matrix (Fin D) (Fin 1) ℝ :=
  fun i _ => v i

theorem directionColumn_gram {D : ℕ} (v : Fin D → ℝ) :
    (directionColumn v)ᴴ*directionColumn v = (∑ j, v j^2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  have hi : i = j := Subsingleton.elim _ _
  simp [Matrix.mul_apply,directionColumn,hi,pow_two]

theorem directionColumn_norm_sq {D : ℕ} (v : Fin D → ℝ) :
    ‖directionColumn v‖^2 = ∑ j, v j^2 := by
  have hs : 0 ≤ ∑ j, v j^2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (directionColumn v)
  rw [directionColumn_gram,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs,norm_one,mul_one] at h
  nlinarith [h]

theorem directionColumn_norm_pos {D : ℕ} (v : Fin D → ℝ) (hv : (∑ j, v j^2) ≠ 0) :
    0 < ‖directionColumn v‖ := by
  have hs := directionColumn_norm_sq v
  by_contra hn
  have hz : ‖directionColumn v‖ = 0 := le_antisymm (le_of_not_gt hn) (norm_nonneg _)
  rw [hz] at hs
  exact hv (by linarith)

theorem directionColumn_norm_bound {D : ℕ} (v : Fin D → ℝ) (a : ℝ)
    (ha : 0 ≤ a) (hv : ∀ j, |v j| ≤ a) : ‖directionColumn v‖ ≤ Real.sqrt D*a := by
  have hs : (∑ j, v j^2) ≤ (D : ℝ)*a^2 := by
    calc
      _ ≤ ∑ _ : Fin D, a^2 := Finset.sum_le_sum (fun j _ => by nlinarith [sq_abs (v j),abs_nonneg (v j),hv j])
      _ = _ := by simp
  have he : (Real.sqrt D*a)^2 = (D : ℝ)*a^2 := by rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hb := mul_nonneg (Real.sqrt_nonneg (D : ℝ)) ha
  nlinarith [directionColumn_norm_sq v,norm_nonneg (directionColumn v)]

noncomputable def unitDirectionColumn {D : ℕ} (v : Fin D → ℝ) : Matrix (Fin D) (Fin 1) ℝ :=
  ‖directionColumn v‖⁻¹ • directionColumn v

theorem unitDirectionColumn_norm {D : ℕ} (v : Fin D → ℝ) (hv : (∑ j, v j^2) ≠ 0) :
    ‖unitDirectionColumn v‖ = 1 := by
  have hp := directionColumn_norm_pos v hv
  simp [unitDirectionColumn,norm_smul,hp.ne']

theorem unitDirectionColumn_projector {D : ℕ} (v : Fin D → ℝ) (hv : (∑ j, v j^2) ≠ 0) :
    unitDirectionColumn v*(unitDirectionColumn v)ᴴ =
      (1/(∑ j, v j^2)) • Matrix.vecMulVec v v := by
  have hp := directionColumn_norm_pos v hv
  ext i j
  simp only [Matrix.mul_apply,unitDirectionColumn,Matrix.conjTranspose_apply,
    Matrix.smul_apply,directionColumn,star_trivial,Fin.sum_univ_one,one_div,smul_eq_mul]
  rw [show ‖directionColumn v‖⁻¹*v i*(‖directionColumn v‖⁻¹*v j) =
      (‖directionColumn v‖^2)⁻¹*(v i*v j) by field_simp,directionColumn_norm_sq]
  rfl


theorem unitDirectionColumn_error {D : ℕ} (u v : Fin D → ℝ)
    (hu : (∑ j, u j^2) ≠ 0) (hv : (∑ j, v j^2) ≠ 0) :
    ‖unitDirectionColumn u-unitDirectionColumn v‖ ≤
      2*‖directionColumn u-directionColumn v‖/‖directionColumn v‖ := by
  let C := directionColumn v
  let Cp := directionColumn u
  let F := unitDirectionColumn u
  let V := unitDirectionColumn v
  have hn : 0 < ‖C‖ := directionColumn_norm_pos v hv
  have hnp : 0 < ‖Cp‖ := directionColumn_norm_pos u hu
  have hF : ‖F‖ = 1 := unitDirectionColumn_norm u hu
  have he : F-V = ‖C‖⁻¹ • (Cp-C)+(‖C‖⁻¹*(‖C‖-‖Cp‖)) • F := by
    ext i j
    simp only [F,V,unitDirectionColumn,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    change ‖Cp‖⁻¹ * Cp i j - ‖C‖⁻¹ * C i j =
      ‖C‖⁻¹ * (Cp i j-C i j)+(‖C‖⁻¹*(‖C‖-‖Cp‖))*(‖Cp‖⁻¹*Cp i j)
    field_simp
    ring
  have hab : |‖C‖-‖Cp‖| ≤ ‖Cp-C‖ := by
    calc
      _ ≤ ‖C-Cp‖ := abs_norm_sub_norm_le _ _
      _ = _ := norm_sub_rev _ _
  change ‖F-V‖ ≤ _
  rw [he]
  calc
    _ ≤ ‖‖C‖⁻¹ • (Cp-C)‖+‖(‖C‖⁻¹*(‖C‖-‖Cp‖)) • F‖ := norm_add_le _ _
    _ = ‖C‖⁻¹*‖Cp-C‖+‖C‖⁻¹*|‖C‖-‖Cp‖| := by
      simp [norm_smul,Real.norm_eq_abs,hF]
    _ ≤ ‖C‖⁻¹*‖Cp-C‖+‖C‖⁻¹*‖Cp-C‖ :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr hn.le))
    _ = _ := by change _ = 2*‖Cp-C‖/‖C‖; ring

theorem unitDirectionProjector_error {D : ℕ} (u v : Fin D → ℝ)
    (hu : (∑ j, u j^2) ≠ 0) (hv : (∑ j, v j^2) ≠ 0) :
    ‖unitDirectionColumn u*(unitDirectionColumn u)ᴴ-
      unitDirectionColumn v*(unitDirectionColumn v)ᴴ‖ ≤
        2*‖unitDirectionColumn u-unitDirectionColumn v‖ := by
  let F := unitDirectionColumn u
  let V := unitDirectionColumn v
  have he : F*Fᴴ-V*Vᴴ = (F-V)*Fᴴ+V*(F-V)ᴴ := by
    simp only [Matrix.sub_mul,Matrix.conjTranspose_sub,Matrix.mul_sub]
    abel
  change ‖F*Fᴴ-V*Vᴴ‖ ≤ 2*‖F-V‖
  rw [he]
  calc
    _ ≤ ‖(F-V)*Fᴴ‖+‖V*(F-V)ᴴ‖ := norm_add_le _ _
    _ ≤ ‖F-V‖*‖Fᴴ‖+‖V‖*‖(F-V)ᴴ‖ := add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
    _ = _ := by
      rw [Matrix.l2_opNorm_conjTranspose,Matrix.l2_opNorm_conjTranspose,
        show ‖F‖ = 1 from unitDirectionColumn_norm u hu,
        show ‖V‖ = 1 from unitDirectionColumn_norm v hv]
      ring

theorem referenceHouseholder_unitColumn {D : ℕ} (v : Fin D → ℝ) (hv : (∑ j, v j^2) ≠ 0) :
    referenceHouseholder v = 1-(2 : ℝ) • (unitDirectionColumn v*(unitDirectionColumn v)ᴴ) := by
  rw [unitDirectionColumn_projector v hv,referenceHouseholder,smul_smul,
    show (2 : ℝ)*(1/(∑ j, v j^2)) = 2/(∑ j, v j^2) by ring]

theorem referenceHouseholder_perturbation {D : ℕ} (u v : Fin D → ℝ)
    (hu : (∑ j, u j^2) ≠ 0) (hv : (∑ j, v j^2) ≠ 0) :
    ‖referenceHouseholder u-referenceHouseholder v‖ ≤
      8*‖directionColumn u-directionColumn v‖/‖directionColumn v‖ := by
  have he : referenceHouseholder u-referenceHouseholder v = (-2 : ℝ) •
      (unitDirectionColumn u*(unitDirectionColumn u)ᴴ-unitDirectionColumn v*(unitDirectionColumn v)ᴴ) := by
    rw [referenceHouseholder_unitColumn u hu,referenceHouseholder_unitColumn v hv]
    module
  rw [he,norm_smul]
  rw [show ‖(-2 : ℝ)‖ = 2 by norm_num]
  calc
    _ ≤ 2*(2*‖unitDirectionColumn u-unitDirectionColumn v‖) :=
      mul_le_mul_of_nonneg_left (unitDirectionProjector_error u v hu hv) (by norm_num)
    _ ≤ 2*(2*(2*‖directionColumn u-directionColumn v‖/‖directionColumn v‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (unitDirectionColumn_error u v hu hv) (by norm_num)) (by norm_num)
    _ = _ := by ring


theorem referenceHouseholder_norm_le_one {D : ℕ} (v : Fin D → ℝ) (hv : (∑ j, v j^2) ≠ 0) :
    ‖referenceHouseholder v‖ ≤ 1 := by
  have hg : (referenceHouseholder v)ᴴ*referenceHouseholder v = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using referenceHouseholder_orthogonal v hv
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (referenceHouseholder v)
  rw [hg] at h
  have h1 := IsStarProjection.norm_le (1 : Matrix (Fin D) (Fin D) ℝ) (IsStarProjection.one _)
  nlinarith [norm_nonneg (referenceHouseholder v)]

theorem directionColumn_entry_le {D : ℕ} (v : Fin D → ℝ) (i : Fin D) : |v i| ≤ ‖directionColumn v‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs,directionColumn_norm_sq]
  exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem directionColumn_sub {D : ℕ} (u v : Fin D → ℝ) :
    directionColumn (fun j => u j-v j) = directionColumn u-directionColumn v := rfl

theorem directionColumn_mul {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (v : Fin D → ℝ) :
    directionColumn (A *ᵥ v) = A*directionColumn v := rfl

theorem referenceHouseholder_entry_error {D : ℕ}
    (M U : Matrix (Fin D) (Fin D) ℝ) (u v : Fin D → ℝ) (E a : ℝ)
    (hU : Uᵀ*U=1) (hE0 : 0 ≤ E) (ha : 0 ≤ a)
    (hE : ∀ i j, |M i j-U i j| ≤ E) (hu : (∑ j, u j^2) ≠ 0)
    (hv : 1 ≤ ∑ j, v j^2) (hdir : ∀ j, |u j-v j| ≤ a) (i j : Fin D) :
    |(referenceHouseholder u*M) i j-(referenceHouseholder v*U) i j| ≤
      Real.sqrt D*E+8*(Real.sqrt D*a) := by
  have hvn : (∑ j, v j^2) ≠ 0 := by linarith
  have hn : 1 ≤ ‖directionColumn v‖ := by nlinarith [directionColumn_norm_sq v,norm_nonneg (directionColumn v)]
  have hcol : ‖directionColumn (fun b => M b j)-directionColumn (fun b => U b j)‖ ≤ Real.sqrt D*E := by
    rw [← directionColumn_sub]
    exact directionColumn_norm_bound _ E hE0 (fun b => hE b j)
  have hvec : ‖directionColumn u-directionColumn v‖ ≤ Real.sqrt D*a := by
    rw [← directionColumn_sub]
    exact directionColumn_norm_bound _ a ha hdir
  have hunit : ‖directionColumn (fun b => U b j)‖ = 1 := by
    have hs := directionColumn_norm_sq (fun b => U b j)
    rw [orthogonal_column_unit U hU j] at hs
    nlinarith [norm_nonneg (directionColumn (fun b => U b j))]
  have hd : ‖referenceHouseholder u-referenceHouseholder v‖ ≤ 8*(Real.sqrt D*a) := by
    have hdiv : ‖directionColumn u-directionColumn v‖/‖directionColumn v‖ ≤
        ‖directionColumn u-directionColumn v‖ := by
      exact div_le_self (norm_nonneg _) hn
    have hp := referenceHouseholder_perturbation u v hu hvn
    calc
      _ ≤ 8*(‖directionColumn u-directionColumn v‖/‖directionColumn v‖) := by simpa only [mul_div_assoc] using hp
      _ ≤ 8*‖directionColumn u-directionColumn v‖ := mul_le_mul_of_nonneg_left hdiv (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hvec (by norm_num)
  have he : directionColumn (fun b => (referenceHouseholder u*M) b j-(referenceHouseholder v*U) b j) =
      referenceHouseholder u*(directionColumn (fun b => M b j)-directionColumn (fun b => U b j))+
        (referenceHouseholder u-referenceHouseholder v)*directionColumn (fun b => U b j) := by
    ext b k
    simp only [directionColumn,Matrix.add_apply,Matrix.sub_apply,Matrix.mul_apply,
      mul_sub,sub_mul,Finset.sum_sub_distrib]
    ring
  apply (directionColumn_entry_le _ i).trans
  rw [he]
  calc
    _ ≤ ‖referenceHouseholder u*(directionColumn (fun b => M b j)-directionColumn (fun b => U b j))‖+
        ‖(referenceHouseholder u-referenceHouseholder v)*directionColumn (fun b => U b j)‖ := norm_add_le _ _
    _ ≤ ‖referenceHouseholder u‖*‖directionColumn (fun b => M b j)-directionColumn (fun b => U b j)‖+
        ‖referenceHouseholder u-referenceHouseholder v‖*‖directionColumn (fun b => U b j)‖ :=
      add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
    _ ≤ 1*(Real.sqrt D*E)+(8*(Real.sqrt D*a))*1 := add_le_add
      (mul_le_mul (referenceHouseholder_norm_le_one u hu) hcol (norm_nonneg _) (by norm_num))
      (mul_le_mul hd hunit.le (norm_nonneg _) (by positivity))
    _ = _ := by ring


theorem reflectUpdate_entry_step {D : ℕ} (hD : 1 ≤ D)
    (M : Vector (Vector ℚ D) D) (v : Vector ℚ D) (h : ℕ) (out : ReflectionUpdate D)
    (hout : reflectUpdate M v h = some out) (U : Matrix (Fin D) (Fin D) ℝ) (w : Fin D → ℝ)
    (hU : Uᵀ*U=1) (E : ℝ) (hE0 : 0 ≤ E)
    (hE : ∀ i j, |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M i j : ℝ)-U i j| ≤ E)
    (hw : 1 ≤ ∑ j, w j^2)
    (hdir : ∀ j, |(v.get j : ℝ)-w j| ≤ E+1/((2^h : ℕ) : ℝ)) (i j : Fin D) :
    |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out.table i j : ℝ)-(referenceHouseholder w*U) i j| ≤
      10*(D : ℝ)*(E+1/((2^h : ℕ) : ℝ)) := by
  let δ : ℝ := 1/((2^h : ℕ) : ℝ)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hvq : (∑ j, (v.get j)^2) ≠ 0 := by
    rw [← (reflectUpdate_data M v h out hout).1]
    exact (reflectUpdate_data M v h out hout).2.1
  have hvr : (∑ j, (v.get j : ℝ)^2) ≠ 0 := by exact_mod_cast hvq
  have hm := referenceHouseholder_entry_error (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.realMatrix (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M)) U (fun j => (v.get j : ℝ)) w
    E (E+δ) hU hE0 (add_nonneg hE0 hδ) hE hvr hw hdir i j
  have hr := (reflectUpdate_reference_error M v h out hout i j).le
  have ht : |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out.table i j : ℝ)-(referenceHouseholder w*U) i j| ≤
      δ+(Real.sqrt D*E+8*(Real.sqrt D*(E+δ))) := by
    calc
      _ ≤ |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out.table i j : ℝ)-
          (referenceHouseholder (fun a => (v.get a : ℝ))*Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.realMatrix (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M)) i j|+
          |(referenceHouseholder (fun a => (v.get a : ℝ))*Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.realMatrix (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M)) i j-
          (referenceHouseholder w*U) i j| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add hr hm
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hroot : Real.sqrt D ≤ (D : ℝ) := by
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ D),Real.sqrt_nonneg (D : ℝ)]
  have he := mul_le_mul_of_nonneg_right hroot hE0
  have hea := mul_le_mul_of_nonneg_right hroot (add_nonneg hE0 hδ)
  have hd := mul_le_mul_of_nonneg_right hDR hδ
  change _ ≤ 10*(D : ℝ)*(E+δ)
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ D) hE0]


/-- Both actual updates consume their real returned tables. E is the current
input error invariant, not a certificate of the final result. -/
theorem sourceUpdate_error_steps {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a x : Fin n) (ha : 0 < P a x)
    (M : Vector (Vector ℚ (2^T.registerBits)) (2^T.registerBits))
    (U : Matrix (Fin (2^T.registerBits)) (Fin (2^T.registerBits)) ℝ) (hU : Uᵀ*U=1)
    (E : ℝ) (hE0 : 0 ≤ E) (hE : ∀ i j, |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M i j : ℝ)-U i j| ≤ E)
    (hsmall : (2^T.registerBits : ℕ)*(E+1/((2^T.classicalBits : ℕ) : ℝ)) ≤ 1/4) :
    let δ : ℝ := 1/((2^T.classicalBits : ℕ) : ℝ)
    let B₁ := 10*((2^T.registerBits : ℕ) : ℝ)*(E+δ)
    let B₂ := 10*((2^T.registerBits : ℕ) : ℝ)*(B₁+δ)
    let w := idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x))
    ∃ aD d out, aD.val = a.val ∧ sourceDirection T a x (currentColumn M a.val) = some d ∧
      sourceUpdate T a x M = some out ∧
      let U₁ := referenceHouseholder (referenceFirst d.plus (fun j => U j aD) w)*U
      U₁ᵀ*U₁=1 ∧
      (∀ i j, |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out.first.table i j : ℝ)-U₁ i j| ≤ B₁) ∧
      (∀ z, out.second = some z → ∀ i j,
        |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix z.table i j : ℝ)-(referenceHouseholder w*U₁) i j| ≤ B₂) := by
  dsimp only
  let δ : ℝ := 1/((2^T.classicalBits : ℕ) : ℝ)
  let B₁ := 10*((2^T.registerBits : ℕ) : ℝ)*(E+δ)
  let w := idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x))
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hD : 1 ≤ 2^T.registerBits := by
    have hpos : 0 < 2^T.registerBits := by positivity
    omega
  obtain ⟨aD,d,haD,hd,hm,hdir,hdir2,_,_,_⟩ := sourceReference_endpoint S C P hC hP k T hT a x ha M U hU E hE hsmall
  obtain ⟨d₂,out,hd₂,hout,hfirst,_,hsecond⟩ := sourceUpdate_endpoint S C P hC hP k T hT a x ha M
  have he : d₂ = d := Option.some.inj (hd₂.symm.trans hd)
  subst d₂
  let v₀ := referenceFirst d.plus (fun j => U j aD) w
  let U₁ := referenceHouseholder v₀*U
  have hv₀ : 1 ≤ ∑ j, v₀ j^2 := by change _ ≤ ∑ j, referenceFirst d.plus (fun j => U j aD) w j^2; linarith
  have hv₀n : (∑ j, v₀ j^2) ≠ 0 := by linarith
  have hU₁ : U₁ᵀ*U₁=1 := orthogonal_mul _ U (referenceHouseholder_orthogonal v₀ hv₀n) hU
  have hw : (∑ j, w j^2) = 1 := by
    simpa [w,pow_two] using compileTargets_ideal_orthonormal S C P hC hP k T hT a a x ha ha
  have hferr : ∀ i j, |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out.first.table i j : ℝ)-U₁ i j| ≤ B₁ :=
    reflectUpdate_entry_step hD M d.first T.classicalBits out.first hfirst U v₀ hU E hE0 hE hv₀ hdir
  refine ⟨aD,d,out,haD,hd,hout,hU₁,hferr,?_⟩
  intro z hz i j
  rcases hsecond with ⟨_,hnone⟩ | ⟨v,z',hv,hz',hup,_⟩
  · rw [hnone] at hz
    cases hz
  · have hzz : z' = z := Option.some.inj (hz'.symm.trans hz)
    subst z'
    apply reflectUpdate_entry_step hD out.first.table v T.classicalBits z hup U₁ w hU₁ B₁ hB₁ hferr (by rw [hw])
    intro j
    have hj := hdir2 v hv j
    change _ ≤ B₁+δ
    linarith


theorem sourceDirection_second_flag {n : ℕ} (T : RoundedTargets n) (a x : Fin n)
    (c : Fin (2^T.registerBits) → ℚ) (d : DirectionStep (2^T.registerBits))
    (hd : sourceDirection T a x c = some d) : d.second.isSome = d.plus := by
  simp only [sourceDirection] at hd
  cases hv : (T.columns.get x).get a with
  | none => simp [hv] at hd
  | some v =>
    simp only [hv,Option.map_some,Option.some.injEq] at hd
    subst d
    by_cases hp : 0 ≤ ∑ j, c j*v.getD j.val 0
    · simp only [directionStep,hp,decide_true,if_true,Option.isSome_some]
    · simp only [directionStep,hp,decide_false,Bool.false_eq_true,if_false,Option.isSome_none]

theorem applyDirection_second_flag {D : ℕ} (M : Vector (Vector ℚ D) D) (d : DirectionStep D)
    (h : ℕ) (out : DirectionUpdate D) (hout : applyDirection M d h = some out) :
    out.second.isSome = d.second.isSome := by
  obtain ⟨_,hs⟩ := applyDirection_data M d h out hout
  rcases hs with ⟨hd,hout⟩ | ⟨v,z,hd,hout,_⟩ <;> simp [hd,hout]

/-- Final table from the actual one/two-update source step, with the error
recurrence applied ONCE PER REFLECTION rather than once per source column. -/
theorem sourceUpdate_entry_error {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a x : Fin n) (ha : 0 < P a x)
    (M : Vector (Vector ℚ (2^T.registerBits)) (2^T.registerBits))
    (U : Matrix (Fin (2^T.registerBits)) (Fin (2^T.registerBits)) ℝ) (hU : Uᵀ*U=1)
    (E : ℝ) (hE0 : 0 ≤ E) (hE : ∀ i j, |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M i j : ℝ)-U i j| ≤ E)
    (hsmall : (2^T.registerBits : ℕ)*(E+1/((2^T.classicalBits : ℕ) : ℝ)) ≤ 1/4) :
    let δ : ℝ := 1/((2^T.classicalBits : ℕ) : ℝ)
    let B₁ := 10*((2^T.registerBits : ℕ) : ℝ)*(E+δ)
    let B₂ := 10*((2^T.registerBits : ℕ) : ℝ)*(B₁+δ)
    let w := idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x))
    ∃ aD d out, aD.val = a.val ∧ sourceDirection T a x (currentColumn M a.val) = some d ∧
      sourceUpdate T a x M = some out ∧ out.second.isSome = d.plus ∧
      (referenceCompletion d.plus U w aD)ᵀ*referenceCompletion d.plus U w aD = 1 ∧
      ∀ i j, |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out.resultTable i j : ℝ)-referenceCompletion d.plus U w aD i j| ≤
        if d.plus then B₂ else B₁ := by
  dsimp only
  let w := idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x))
  obtain ⟨aD,d,out,haD,hd,hout,hU₁,hf,hs⟩ := sourceUpdate_error_steps S C P hC hP k T hT a x ha M U hU E hE0 hE hsmall
  have happly : applyDirection M d T.classicalBits = some out := by
    simpa [sourceUpdate,hd] using hout
  have hflag := (applyDirection_second_flag M d T.classicalBits out happly).trans (sourceDirection_second_flag T a x _ d hd)
  have hw : (∑ j, w j^2) = 1 := by
    simpa [w,pow_two] using compileTargets_ideal_orthonormal S C P hC hP k T hT a a x ha ha
  refine ⟨aD,d,out,haD,hd,hout,hflag,?_,?_⟩
  · cases hp : d.plus
    · simpa only [referenceCompletion,hp,Bool.false_eq_true,if_false] using hU₁
    · have hH := referenceHouseholder_orthogonal w (by rw [hw]; norm_num)
      have hh := orthogonal_mul _ _ hH hU₁
      simpa only [referenceCompletion,hp,if_true,Matrix.mul_assoc] using hh
  · intro i j
    cases hz : out.second with
    | none =>
      have hp : d.plus = false := by simpa [hz] using hflag.symm
      simpa only [DirectionUpdate.resultTable,hz,referenceCompletion,hp,Bool.false_eq_true,if_false] using hf i j
    | some z =>
      have hp : d.plus = true := by simpa [hz] using hflag.symm
      simpa only [DirectionUpdate.resultTable,hz,referenceCompletion,hp,if_true,Matrix.mul_assoc] using hs z hz i j

end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
