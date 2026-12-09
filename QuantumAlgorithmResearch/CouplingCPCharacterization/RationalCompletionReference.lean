import QuantumAlgorithmResearch.CouplingCPCharacterization.RationalReflectionUpdate
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.RationalLDL
set_option backward.isDefEq.respectTransparency false
/-! # The exact completion reference follows the actual rational branch

This is the mathematical reference for the rounded source update, not a
second runtime producer. Its source consumer derives target normalization,
coordinate bounds and original labels from the same compiled source. Given
an orthogonal reference and a current-table entry-error invariant E, it
bounds the actual dot error by D*(E+δ), the selected ideal direction's
norm, and both actual direction errors. The ideal one/two-reflection update
is orthogonal, prescribes the new target and fixes prior true columns.
Establishing and propagating E for the actual loop remains open; actual
prior columns are not asserted to be fixed exactly.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open scoped BigOperators

noncomputable def referenceFirst {D : ℕ} (plus : Bool) (c w : Fin D → ℝ) : Fin D → ℝ :=
  fun j => if plus then c j+w j else c j-w j

theorem unit_abs_le_one {D : ℕ} (c : Fin D → ℝ) (hc : (∑ j, c j^2) = 1) (i : Fin D) :
    |c i| ≤ 1 := by
  have hi : c i^2 ≤ ∑ j, c j^2 := Finset.single_le_sum (fun j _ => sq_nonneg (c j)) (Finset.mem_univ i)
  rw [hc] at hi
  have hh : |c i|^2 ≤ 1 := by simpa using hi
  nlinarith [abs_nonneg (c i)]

theorem referenceFirst_normSq {D : ℕ} (plus : Bool) (c w : Fin D → ℝ) :
    (∑ j, referenceFirst plus c w j ^ 2) =
      (∑ j, c j^2)+(∑ j, w j^2)+(if plus then 2 else -2)*(∑ j, c j*w j) := by
  cases plus <;> simp only [referenceFirst,Bool.false_eq_true,if_false,if_true]
  · calc
      _ = ∑ j, (c j^2+w j^2+-2*(c j*w j)) := by apply Finset.sum_congr rfl; intro j _; ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.mul_sum]
  · calc
      _ = ∑ j, (c j^2+w j^2+2*(c j*w j)) := by apply Finset.sum_congr rfl; intro j _; ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.mul_sum]

theorem completion_dot_error {D : ℕ} (cp q c w : Fin D → ℝ) (E δ : ℝ)
    (hc : ∀ j, |c j| ≤ 1) (hq : ∀ j, |q j| ≤ 1)
    (hE : ∀ j, |cp j-c j| ≤ E) (hδ : ∀ j, |q j-w j| ≤ δ) :
    |(∑ j, cp j*q j)-(∑ j, c j*w j)| ≤ (D : ℝ)*(E+δ) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, |cp j*q j-c j*w j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin D, (E+δ) := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ = |(cp j-c j)*q j+c j*(q j-w j)| := by congr 1; ring
        _ ≤ |(cp j-c j)*q j|+|c j*(q j-w j)| := abs_add_le _ _
        _ = |cp j-c j| *|q j|+|c j| *|q j-w j| := by rw [abs_mul,abs_mul]
        _ ≤ |cp j-c j|+|q j-w j| := by
          exact add_le_add (by simpa using mul_le_mul_of_nonneg_left (hq j) (abs_nonneg (cp j-c j)))
            (by simpa using mul_le_mul_of_nonneg_right (hc j) (abs_nonneg (q j-w j)))
        _ ≤ E+δ := add_le_add (hE j) (hδ j)
    _ = _ := by simp [mul_add]

theorem referenceFirst_coordinate_error {D : ℕ} (cp q : Fin D → ℚ) (c w : Fin D → ℝ) (E δ : ℝ)
    (hE : ∀ j, |(cp j : ℝ)-c j| ≤ E) (hδ : ∀ j, |(q j : ℝ)-w j| ≤ δ) (j : Fin D) :
    |((directionStep cp q).first.get j : ℝ)-referenceFirst (directionStep cp q).plus c w j| ≤ E+δ := by
  rw [(directionStep_data cp q).2.1 j]
  cases hp : (directionStep cp q).plus
  · simp only [Bool.false_eq_true,if_false,Rat.cast_sub,referenceFirst]
    calc
      _ = |((cp j : ℝ)-c j)-((q j : ℝ)-w j)| := by congr 1; ring
      _ ≤ |(cp j : ℝ)-c j|+|(q j : ℝ)-w j| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le ((cp j : ℝ)-c j) (-((q j : ℝ)-w j))
      _ ≤ E+δ := add_le_add (hE j) (hδ j)
  · simp only [if_true,Rat.cast_add,referenceFirst]
    calc
      _ = |((cp j : ℝ)-c j)+((q j : ℝ)-w j)| := by congr 1; ring
      _ ≤ |(cp j : ℝ)-c j|+|(q j : ℝ)-w j| := abs_add_le _ _
      _ ≤ E+δ := add_le_add (hE j) (hδ j)

theorem directionStep_second_coordinates {D : ℕ} (cp q : Fin D → ℚ) (v : Vector ℚ D)
    (hv : (directionStep cp q).second = some v) (j : Fin D) : v.get j = q j := by
  rw [(directionStep_data cp q).2.2] at hv
  split_ifs at hv
  simp only [Option.some.injEq] at hv
  subst v
  simp [Vector.get]

theorem selectedReference_margin {D : ℕ} (cp q : Fin D → ℚ) (c w : Fin D → ℝ) (ε : ℝ)
    (hc : (∑ j, c j^2) = 1) (hw : (∑ j, w j^2) = 1)
    (herr : |(∑ j, (cp j : ℝ)*(q j : ℝ))-(∑ j, c j*w j)| ≤ ε)
    (hε : ε ≤ 1/4) :
    (3/2 : ℝ) ≤ ∑ j, referenceFirst (directionStep cp q).plus c w j ^ 2 := by
  rw [referenceFirst_normSq,hc,hw]
  have herrs := abs_le.mp herr
  by_cases hd : 0 ≤ ∑ j, cp j*q j
  · have hdr : 0 ≤ ∑ j, (cp j : ℝ)*(q j : ℝ) := by exact_mod_cast hd
    simp only [directionStep,hd,decide_true,if_true]
    linarith
  · have hdr : (∑ j, (cp j : ℝ)*(q j : ℝ)) < 0 := by exact_mod_cast (lt_of_not_ge hd)
    simp only [directionStep,hd,decide_false,Bool.false_eq_true,if_false]
    linarith


noncomputable def referenceHouseholder {D : ℕ} (v : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  1 - (2/(∑ j, v j^2)) • Matrix.vecMulVec v v

theorem referenceHouseholder_action {D : ℕ} (v z : Fin D → ℝ) (i : Fin D) :
    (referenceHouseholder v *ᵥ z) i = z i-2*v i*(∑ j, v j*z j)/(∑ j, v j^2) := by
  simp only [referenceHouseholder,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,op_smul_eq_smul,dotProduct]
  ring

theorem referenceHouseholder_mul {D : ℕ} (v : Fin D → ℝ) (M : Matrix (Fin D) (Fin D) ℝ)
    (i j : Fin D) : (referenceHouseholder v*M) i j =
      M i j-2*v i*(∑ a, v a*M a j)/(∑ a, v a^2) := by
  rw [referenceHouseholder,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.vecMulVec_apply]
  rw [show (∑ a, v i*v a*M a j) = v i*(∑ a, v a*M a j) by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring]
  ring

theorem unroundedUpdate_reference {D : ℕ} (M : Matrix (Fin D) (Fin D) ℚ) (v : Fin D → ℚ) :
    Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.realMatrix (unroundedUpdate M v) = referenceHouseholder (fun j => (v j : ℝ))*Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.realMatrix M := by
  ext i j
  rw [referenceHouseholder_mul]
  simp [Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.realMatrix,unroundedUpdate]

/-- The actual stored output's rounding error against the same rational
reflection, interpreted over the reals; no ideal-direction comparison yet. -/
theorem reflectUpdate_reference_error {D : ℕ} (M : Vector (Vector ℚ D) D) (v : Vector ℚ D)
    (h : ℕ) (out : ReflectionUpdate D) (hout : reflectUpdate M v h = some out) (i j : Fin D) :
    |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out.table i j : ℝ)-
      (referenceHouseholder (fun a => (v.get a : ℝ))*Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.realMatrix (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M)) i j| <
      1/((2^h : ℕ) : ℝ) := by
  have he := congrArg (fun A => A i j) (unroundedUpdate_reference (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M) (fun a => v.get a))
  change (unroundedUpdate (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M) (fun a => v.get a) i j : ℝ) =
    (referenceHouseholder (fun a => (v.get a : ℝ))*Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.realMatrix (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M)) i j at he
  rw [← he]
  have hq := (reflectUpdate_error M v h out hout i j).2.2
  have hr := (Rat.cast_lt (K := ℝ)).mpr hq
  push_cast at hr
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hr

theorem referenceHouseholder_fix {D : ℕ} (v z : Fin D → ℝ)
    (hz : (∑ j, v j*z j) = 0) : referenceHouseholder v *ᵥ z = z := by
  funext i
  rw [referenceHouseholder_action,hz]
  ring

theorem referenceHouseholder_orthogonal {D : ℕ} (v : Fin D → ℝ)
    (hv : (∑ j, v j^2) ≠ 0) : (referenceHouseholder v)ᵀ * referenceHouseholder v = 1 := by
  let s := ∑ j, v j^2
  let P := Matrix.vecMulVec v v
  have hp : P*P = s • P := by
    rw [show P*P = Matrix.vecMulVec v ((v ⬝ᵥ v) • v) by exact Matrix.vecMulVec_mul_vecMulVec v v v v]
    rw [Matrix.vecMulVec_smul]
    congr 1
    change (∑ j, v j*v j) = ∑ j, v j^2
    apply Finset.sum_congr rfl
    intro j _
    ring
  have ht : (referenceHouseholder v)ᵀ = referenceHouseholder v := by
    simp [referenceHouseholder]
  rw [ht]
  change (1-(2/s) • P)*(1-(2/s) • P) = 1
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,hp,smul_sub,smul_smul]
  have hc : (2/s)*(2/s*s) = 2/s+2/s := by dsimp [s]; field_simp; ring
  rw [hc,add_smul]
  abel


theorem referenceHouseholder_selected_column {D : ℕ} (plus : Bool) (c w : Fin D → ℝ)
    (hc : (∑ j, c j^2) = 1) (hw : (∑ j, w j^2) = 1)
    (hv : (∑ j, referenceFirst plus c w j^2) ≠ 0) :
    referenceHouseholder (referenceFirst plus c w) *ᵥ c = if plus then -w else w := by
  have he : (∑ j, referenceFirst plus c w j^2) =
      2*(∑ j, referenceFirst plus c w j*c j)-(∑ j, c j^2)+(∑ j, w j^2) := by
    calc
      _ = ∑ j, (2*referenceFirst plus c w j*c j-c j^2+w j^2) := by
        apply Finset.sum_congr rfl
        intro j _
        cases plus <;> simp only [referenceFirst,Bool.false_eq_true,if_false,if_true] <;> ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]; simp only [mul_assoc]
  rw [hc,hw] at he
  funext i
  rw [referenceHouseholder_action]
  have hh : 2*referenceFirst plus c w i*(∑ j, referenceFirst plus c w j*c j)/
      (∑ j, referenceFirst plus c w j^2) = referenceFirst plus c w i := by
    apply (div_eq_iff hv).mpr
    rw [he]
    ring
  rw [hh]
  cases plus <;> simp [referenceFirst]

theorem referenceHouseholder_neg_self {D : ℕ} (w : Fin D → ℝ)
    (hw : (∑ j, w j^2) = 1) : referenceHouseholder w *ᵥ (-w) = w := by
  funext i
  rw [referenceHouseholder_action]
  have hs : (∑ j, w j*(-w) j) = -1 := by
    simp only [Pi.neg_apply,mul_neg]
    rw [Finset.sum_neg_distrib,show (∑ j, w j*w j) = ∑ j, w j^2 by apply Finset.sum_congr rfl; intro j _; ring,hw]
  rw [hs,hw]
  simp
  ring

noncomputable def referenceCompletion {D : ℕ} (plus : Bool) (U : Matrix (Fin D) (Fin D) ℝ)
    (w : Fin D → ℝ) (a : Fin D) : Matrix (Fin D) (Fin D) ℝ :=
  let H := referenceHouseholder (referenceFirst plus (fun j => U j a) w)
  if plus then referenceHouseholder w*H*U else H*U

theorem orthogonal_mul {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℝ)
    (hA : Aᵀ*A=1) (hB : Bᵀ*B=1) : (A*B)ᵀ*(A*B)=1 := by
  rw [Matrix.transpose_mul]
  calc
    _ = Bᵀ*(Aᵀ*A)*B := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hA,Matrix.mul_one,hB]

theorem referenceCompletion_orthogonal {D : ℕ} (plus : Bool) (U : Matrix (Fin D) (Fin D) ℝ)
    (w : Fin D → ℝ) (a : Fin D) (hU : Uᵀ*U=1)
    (hw : (∑ j, w j^2) ≠ 0) (hv : (∑ j, referenceFirst plus (fun j => U j a) w j^2) ≠ 0) :
    (referenceCompletion plus U w a)ᵀ * referenceCompletion plus U w a = 1 := by
  have hH := referenceHouseholder_orthogonal (referenceFirst plus (fun j => U j a) w) hv
  cases plus
  · exact orthogonal_mul _ _ hH hU
  · exact orthogonal_mul _ _ (orthogonal_mul _ _ (referenceHouseholder_orthogonal w hw) hH) hU

theorem referenceCompletion_column {D : ℕ} (plus : Bool) (U : Matrix (Fin D) (Fin D) ℝ)
    (w : Fin D → ℝ) (a : Fin D) (hc : (∑ j, U j a ^ 2) = 1) (hw : (∑ j, w j^2) = 1)
    (hv : (∑ j, referenceFirst plus (fun j => U j a) w j^2) ≠ 0) :
    (fun j => referenceCompletion plus U w a j a) = w := by
  have hfirst := referenceHouseholder_selected_column plus (fun j => U j a) w hc hw hv
  have hcol (A B : Matrix (Fin D) (Fin D) ℝ) : (fun j => (A*B) j a) = A *ᵥ (fun j => B j a) := rfl
  cases plus
  · simpa only [referenceCompletion, Bool.false_eq_true, ite_false, hcol] using hfirst
  · change (fun j => ((referenceHouseholder w * referenceHouseholder (referenceFirst true (fun j => U j a) w))*U) j a) = w
    rw [hcol,← Matrix.mulVec_mulVec,hfirst]
    exact referenceHouseholder_neg_self w hw

theorem referenceCompletion_fix {D : ℕ} (plus : Bool) (U : Matrix (Fin D) (Fin D) ℝ)
    (w : Fin D → ℝ) (a b : Fin D) (hc : (∑ j, U j a*U j b) = 0)
    (hw : (∑ j, w j*U j b) = 0) :
    (fun j => referenceCompletion plus U w a j b) = fun j => U j b := by
  have horth : (∑ j, referenceFirst plus (fun i => U i a) w j*U j b) = 0 := by
    cases plus <;> simp [referenceFirst,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,hc,hw]
  have hf := referenceHouseholder_fix (referenceFirst plus (fun i => U i a) w) (fun i => U i b) horth
  have hs := referenceHouseholder_fix w (fun i => U i b) hw
  have hcol (A B : Matrix (Fin D) (Fin D) ℝ) : (fun j => (A*B) j b) = A *ᵥ (fun j => B j b) := rfl
  cases plus
  · exact hf
  · change (fun j => ((referenceHouseholder w * referenceHouseholder (referenceFirst true (fun j => U j a) w))*U) j b) = _
    rw [hcol,← Matrix.mulVec_mulVec,hf]
    exact hs


theorem orthogonal_column_inner {D : ℕ} (U : Matrix (Fin D) (Fin D) ℝ)
    (hU : Uᵀ*U=1) (a b : Fin D) : (∑ j, U j a*U j b) = if a=b then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun A => A a b) hU

theorem orthogonal_column_unit {D : ℕ} (U : Matrix (Fin D) (Fin D) ℝ)
    (hU : Uᵀ*U=1) (a : Fin D) : (∑ j, U j a^2) = 1 := by
  simpa [pow_two] using orthogonal_column_inner U hU a a

/-- A reference step follows the actual branch, not the ideal dot's sign.
The approximation hypotheses are invariants for the later recurrence;
this theorem does not assert that the actual rounded table satisfies them. -/
theorem sourceReference_endpoint {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a x : Fin n) (ha : 0 < P a x)
    (M : Vector (Vector ℚ (2^T.registerBits)) (2^T.registerBits))
    (U : Matrix (Fin (2^T.registerBits)) (Fin (2^T.registerBits)) ℝ) (hU : Uᵀ*U=1)
    (E : ℝ) (hE : ∀ i j, |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M i j : ℝ)-U i j| ≤ E)
    (hsmall : (2^T.registerBits : ℕ)*(E+1/((2^T.classicalBits : ℕ) : ℝ)) ≤ 1/4) :
    let w := idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x))
    ∃ aD d, aD.val = a.val ∧ sourceDirection T a x (currentColumn M a.val) = some d ∧
      (3/2 : ℝ) ≤ (∑ j, referenceFirst d.plus (fun j => U j aD) w j^2) ∧
      (∀ j, |(d.first.get j : ℝ)-referenceFirst d.plus (fun j => U j aD) w j| ≤
        E+1/((2^T.classicalBits : ℕ) : ℝ)) ∧
      (∀ v, d.second = some v → ∀ j, |(v.get j : ℝ)-w j| < 1/((2^T.classicalBits : ℕ) : ℝ)) ∧
      (referenceCompletion d.plus U w aD)ᵀ * referenceCompletion d.plus U w aD = 1 ∧
      (fun j => referenceCompletion d.plus U w aD j aD) = w ∧
      (∀ bD, aD ≠ bD → (∑ j, w j*U j bD) = 0 →
        (fun j => referenceCompletion d.plus U w aD j bD) = fun j => U j bD) := by
  dsimp only
  let w := idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x))
  let q := roundedCoordinates T.compression (P a x) T.classicalBits (2^T.registerBits) (finProdFinEquiv (a,x))
  let cp := currentColumn M a.val
  obtain ⟨aD,haD,hcol⟩ := currentColumn_source_eq n C P k T hT a M
  have hc : (∑ j, U j aD^2) = 1 := orthogonal_column_unit U hU aD
  have hw : (∑ j, w j^2) = 1 := by
    simpa [w,pow_two] using compileTargets_ideal_orthonormal S C P hC hP k T hT a a x ha ha
  obtain ⟨_,hQ,_,_,_,_,_⟩ := compileTargets_endpoint n C P k T hT
  obtain ⟨_,hd,_⟩ := sourceCompression_sound n C T.compression hQ
  have hq : ∀ j, |(q j : ℝ)| ≤ 1 := fun j =>
    (roundedCoordinates_bounds T.compression (fun j => le_of_lt (hd j)) (P a x) ha T.classicalBits
      (2^T.registerBits) (finProdFinEquiv (a,x))
      (sourceCompression_radicand S C P hC hP T.compression hQ a x ha) j).1
  have hδlt : ∀ j, |(q j : ℝ)-w j| < 1/((2^T.classicalBits : ℕ) : ℝ) := by
    intro j
    exact (roundedVector_error T.compression (fun j => le_of_lt (hd j)) (P a x) ha
      T.classicalBits (2^T.registerBits) (finProdFinEquiv (a,x)) j)
  have hδ := fun j => (hδlt j).le
  have hcp : ∀ j, |(cp j : ℝ)-U j aD| ≤ E := by
    intro j
    simpa only [cp,hcol] using hE j aD
  have herr := completion_dot_error (fun j => (cp j : ℝ)) (fun j => (q j : ℝ)) (fun j => U j aD) w
    E (1/((2^T.classicalBits : ℕ) : ℝ)) (unit_abs_le_one _ hc) hq hcp hδ
  have hm := selectedReference_margin cp q (fun j => U j aD) w _ hc hw herr hsmall
  have hv : (∑ j, referenceFirst (directionStep cp q).plus (fun j => U j aD) w j^2) ≠ 0 := by linarith
  refine ⟨aD,directionStep cp q,haD,sourceDirection_eq n C P k T hT a x ha cp,hm,?_,?_,?_,?_,?_⟩
  · exact referenceFirst_coordinate_error cp q _ _ _ _ hcp hδ
  · intro v hv j
    rw [directionStep_second_coordinates cp q v hv j]
    exact hδlt j
  · exact referenceCompletion_orthogonal _ U w aD hU (by rw [hw]; norm_num) hv
  · exact referenceCompletion_column _ U w aD hc hw hv
  · intro bD hab hwb
    apply referenceCompletion_fix
    · simpa [hab] using orthogonal_column_inner U hU aD bD
    · exact hwb


/-- Previously prescribed TRUE source columns are fixed by the ideal reference.
No corresponding exact-fixing assertion is made about the rounded execution. -/
theorem sourceReference_prescribed {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a b x : Fin n) (ha : 0 < P a x) (hb : 0 < P b x) (hab : a ≠ b)
    (aD bD : Fin (2^T.registerBits)) (haD : aD.val = a.val) (hbD : bD.val = b.val)
    (U : Matrix (Fin (2^T.registerBits)) (Fin (2^T.registerBits)) ℝ) (hU : Uᵀ*U=1)
    (hprior : (fun j => U j bD) = idealVector T.compression (P b x) (2^T.registerBits) (finProdFinEquiv (b,x)))
    (plus : Bool) :
    (fun j => referenceCompletion plus U
      (idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x))) aD j bD) =
      idealVector T.compression (P b x) (2^T.registerBits) (finProdFinEquiv (b,x)) := by
  have hne : aD ≠ bD := by
    intro he
    apply hab
    apply Fin.ext
    exact haD.symm.trans ((congrArg Fin.val he).trans hbD)
  have hcross : (∑ j, U j aD*U j bD) = 0 := by
    simpa [hne] using orthogonal_column_inner U hU aD bD
  have htarget : (∑ j, idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x)) j * U j bD) = 0 := by
    have h := compileTargets_ideal_orthonormal S C P hC hP k T hT a b x ha hb
    simpa [← hprior,hab] using h
  exact (referenceCompletion_fix plus U _ aD bD hcross htarget).trans hprior

end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
