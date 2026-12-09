import QuantumAlgorithmResearch.CouplingCPCharacterization.FiniteGrandWeights
import Qatlib.Concepts.ReferenceError.RefTraceError.TensorOperatorNorm
import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
import Mathlib.Tactic.Abel
import Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.ReferenceError.RefTraceError

/-! The actual finite coefficient table in the retained-old-input frame.
The old input makes errors orthogonal blocks. This proves the coefficient
part of the frontend error, not Boolean execution or rotation synthesis. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FiniteWeights
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker
variable {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I]

noncomputable def columnFrame (c : A → I → ℂ) : Matrix (A × I) A ℂ :=
  fun p a => if p.1 = a then c a p.2 else 0

omit [Fintype A] [Fintype I] in
theorem columnFrame_sub (c d : A → I → ℂ) :
    columnFrame c-columnFrame d = columnFrame (fun a i => c a i-d a i) := by
  ext p a
  by_cases h : p.1 = a <;> simp [columnFrame, h]

theorem columnFrame_gram (c : A → I → ℂ) :
    (columnFrame c).conjTranspose * columnFrame c =
      Matrix.diagonal (fun a => ∑ i, star (c a i)*c a i) := by
  classical
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  by_cases h : a = b
  · subst b
    simp [columnFrame, mul_ite]
  · have hba : b ≠ a := Ne.symm h
    simp [columnFrame, h, hba, mul_ite]

theorem sqrtFrame_gram (q : A → I → ℝ) (hq : ∀ a i, 0 ≤ q a i) :
    (columnFrame (fun a i => (Real.sqrt (q a i) : ℂ))).conjTranspose *
      columnFrame (fun a i => (Real.sqrt (q a i) : ℂ)) =
      Matrix.diagonal (fun a => ((∑ i, q a i : ℝ) : ℂ)) := by
  rw [columnFrame_gram]
  congr 1
  funext a
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1
  exact Real.mul_self_sqrt (hq a i)

theorem sqrtFrame_isometry (q : A → I → ℝ) (hq : ∀ a i, 0 ≤ q a i)
    (hn : ∀ a, ∑ i, q a i = 1) :
    (columnFrame (fun a i => (Real.sqrt (q a i) : ℂ))).conjTranspose *
      columnFrame (fun a i => (Real.sqrt (q a i) : ℂ)) = 1 := by
  rw [sqrtFrame_gram q hq]
  simp [hn]

theorem sqrtFrame_error_gram (p q : A → I → ℝ) :
    (columnFrame (fun a i => (Real.sqrt (p a i) : ℂ))-
      columnFrame (fun a i => (Real.sqrt (q a i) : ℂ))).conjTranspose *
      (columnFrame (fun a i => (Real.sqrt (p a i) : ℂ))-
      columnFrame (fun a i => (Real.sqrt (q a i) : ℂ))) =
      Matrix.diagonal (fun a => ((∑ i, (Real.sqrt (p a i)-Real.sqrt (q a i))^2 : ℝ) : ℂ)) := by
  rw [columnFrame_sub, columnFrame_gram]
  congr 1
  funext a
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← Complex.ofReal_sub, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, pow_two]

theorem sqrtFrame_error_le (p q : A → I → ℝ) (budget : ℝ) (hb : 0 ≤ budget)
    (he : ∀ a, (∑ i, (Real.sqrt (p a i)-Real.sqrt (q a i))^2) ≤ budget) :
    ‖columnFrame (fun a i => (Real.sqrt (p a i) : ℂ))-
      columnFrame (fun a i => (Real.sqrt (q a i) : ℂ))‖ ≤ Real.sqrt budget := by
  let E := columnFrame (fun a i => (Real.sqrt (p a i) : ℂ))-
      columnFrame (fun a i => (Real.sqrt (q a i) : ℂ))
  have hn : ‖E‖*‖E‖ ≤ budget := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, show E = _ from rfl,
      sqrtFrame_error_gram, Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg hb).mpr
    intro a
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    exact he a
  have hs := Real.sq_sqrt hb
  have hsn := Real.sqrt_nonneg budget
  change ‖E‖ ≤ _
  nlinarith [norm_nonneg E]

private theorem isometry_norm_le {O : Type*} [Fintype O]
    (W : Matrix O A ℂ) (hW : W.conjTranspose*W = 1) : ‖W‖ ≤ 1 := by
  have hn : ‖W‖*‖W‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hW]
    exact Qatlib.Foundations.OperatorErrors.OperatorError.l2_norm_one_le
  nlinarith [norm_nonneg W]

/-- Rectangular raw conjugation error. The square-factorization proof uses
existing trace-norm APIs; no density/positivity or nonempty-register premise. -/
private theorem frame_raw_error {O : Type*} [Fintype O] [DecidableEq O]
    (W V : Matrix O A ℂ) (hW : W.conjTranspose*W = 1)
    (hV : V.conjTranspose*V = 1) (delta : ℝ) (he : ‖W-V‖ ≤ delta)
    (X : Matrix A A ℂ) :
    Matrix.traceNorm (W*X*W.conjTranspose-V*X*V.conjTranspose) ≤
      2*delta*Matrix.traceNorm X := by
  classical
  let E := W-V
  have hnW := isometry_norm_le W hW
  have hnV := isometry_norm_le V hV
  have htw : Matrix.traceNorm (W*X*W.conjTranspose) = Matrix.traceNorm X := by
    rw [Matrix.traceNorm_isometry_right (u := W) (by
      unfold Matrix.Isometry
      convert hW using 1
      ext i j
      simp [Matrix.one_apply])]
    exact Matrix.traceNorm_isometry_left (u := W) (by
      unfold Matrix.Isometry
      convert hW using 1
      ext i j
      simp [Matrix.one_apply])
  have htv : Matrix.traceNorm (V*X*V.conjTranspose) = Matrix.traceNorm X := by
    rw [Matrix.traceNorm_isometry_right (u := V) (by
      unfold Matrix.Isometry
      convert hV using 1
      ext i j
      simp [Matrix.one_apply])]
    exact Matrix.traceNorm_isometry_left (u := V) (by
      unfold Matrix.Isometry
      convert hV using 1
      ext i j
      simp [Matrix.one_apply])
  have hf1 : (E*W.conjTranspose)*(W*X*W.conjTranspose) = E*X*W.conjTranspose := by
    calc
      _ = E*(W.conjTranspose*W)*X*W.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW]; simp
  have hf2 : (V*X*V.conjTranspose)*(V*E.conjTranspose) = V*X*E.conjTranspose := by
    calc
      _ = V*X*(V.conjTranspose*V)*E.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV]; simp
  have hsplit : W*X*W.conjTranspose-V*X*V.conjTranspose =
      (E*W.conjTranspose)*(W*X*W.conjTranspose)+
        (V*X*V.conjTranspose)*(V*E.conjTranspose) := by
    rw [hf1, hf2]
    dsimp [E]
    simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hn1 : ‖E*W.conjTranspose‖ ≤ delta := by
    calc
      _ ≤ ‖E‖*‖W.conjTranspose‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖E‖*‖W‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ ≤ ‖E‖*1 := mul_le_mul_of_nonneg_left hnW (norm_nonneg E)
      _ ≤ delta := by simpa [E] using he
  have hn2 : ‖V*E.conjTranspose‖ ≤ delta := by
    calc
      _ ≤ ‖V‖*‖E.conjTranspose‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖V‖*‖E‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ ≤ 1*‖E‖ := mul_le_mul_of_nonneg_right hnV (norm_nonneg E)
      _ ≤ delta := by simpa [E] using he
  rw [hsplit]
  calc
    _ ≤ Matrix.traceNorm ((E*W.conjTranspose)*(W*X*W.conjTranspose))+
        Matrix.traceNorm ((V*X*V.conjTranspose)*(V*E.conjTranspose)) := Matrix.traceNorm_add_le _ _
    _ ≤ ‖E*W.conjTranspose‖*Matrix.traceNorm (W*X*W.conjTranspose)+
        Matrix.traceNorm (V*X*V.conjTranspose)*‖V*E.conjTranspose‖ :=
      add_le_add (Matrix.traceNorm_mul_le_opNorm_traceNorm _ _)
        (Matrix.traceNorm_mul_le_traceNorm_opNorm _ _)
    _ ≤ delta*Matrix.traceNorm X+Matrix.traceNorm X*delta := by
      rw [htw, htv]
      exact add_le_add (mul_le_mul_of_nonneg_right hn1 (Matrix.traceNorm_nonneg X))
        (mul_le_mul_of_nonneg_left hn2 (Matrix.traceNorm_nonneg X))
    _ = _ := by ring

end QuantumAlgorithmResearch.CouplingCPCharacterization.FiniteWeights

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker
variable {n κ s : ℕ} {S : CouplingSource (Fin n)}

/-- Actual normalized finite Nat mass coefficients, in the retained-old-input
frame used before the compiler's common source cleanup. -/
noncomputable def finiteGrandFrame (G : GrandRepresentation S κ) (P : GrandSlots G s)
    (D : GrandNumericalFields n κ) (scale : ℕ) :
    Matrix (Fin n × (Fin κ × Fin s)) (Fin n) ℂ :=
  FiniteWeights.columnFrame (fun a i =>
    (Real.sqrt (GrandNumericalFields.normalizedSlot G P D scale a i) : ℂ))

noncomputable def originalGrandFrame (G : GrandRepresentation S κ) (π : StationaryLaw S)
    (P : GrandSlots G s) : Matrix (Fin n × (Fin κ × Fin s)) (Fin n) ℂ :=
  FiniteWeights.columnFrame (fun a i => (Real.sqrt (originalSlotWeight G π P a i) : ℂ))

/-- No input isometry, normalized-output certificate or free correct-weight
oracle. Normalization follows from the actual counts and original source.
The reference bound includes empty references and has no sqrt(n) loss. -/
theorem grand_coefficient_frame_endpoint
    (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : GrandSlots G s)
    (D : GrandNumericalFields n κ) (hp : ∀ r, 0 < (D.probability r).2)
    (hd : ∀ x a, 0 < (D.ratio x a).2)
    (scale : ℕ) (hs : 0 < scale) (alpha : ℝ) (halpha : 0 ≤ alpha)
    (ha : ∀ a i, |GrandNumericalFields.slotValue G P D a i-
      originalSlotWeight G π P a i| ≤ alpha)
    (hsmall : ((κ*s : ℕ) : ℝ)*(alpha+1/(scale : ℝ)) < 1) :
    let W := finiteGrandFrame G P D scale
    let V := originalGrandFrame G π P
    let error := Real.sqrt (2*((κ*s : ℕ) : ℝ)*(alpha+1/(scale : ℝ)))
    W.conjTranspose*W = 1 ∧ V.conjTranspose*V = 1 ∧ ‖W-V‖ ≤ error ∧
      ∀ r : ℕ, ‖(W-V) ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)‖ ≤ error := by
  dsimp only
  have hc (a : Fin n) := grand_normalized_counts G π P D hp hd scale hs alpha ha hsmall a
  have hW : (finiteGrandFrame G P D scale).conjTranspose*finiteGrandFrame G P D scale = 1 :=
    FiniteWeights.sqrtFrame_isometry _ (fun a i => (hc a).2.2.1 i) (fun a => (hc a).2.1)
  have hV : (originalGrandFrame G π P).conjTranspose*originalGrandFrame G π P = 1 :=
    FiniteWeights.sqrtFrame_isometry _ (originalSlotWeight_nonneg G π P) (originalSlotWeight_sum G π P)
  have he : ‖finiteGrandFrame G P D scale-originalGrandFrame G π P‖ ≤
      Real.sqrt (2*((κ*s : ℕ) : ℝ)*(alpha+1/(scale : ℝ))) :=
    FiniteWeights.sqrtFrame_error_le _ _ _ (by positivity) (fun a => (hc a).2.2.2)
  refine ⟨hW, hV, he, ?_⟩
  intro r
  calc
    _ ≤ ‖finiteGrandFrame G P D scale-originalGrandFrame G π P‖*
        ‖(1 : Matrix (Fin r) (Fin r) ℂ)‖ := Qatlib.Concepts.ReferenceError.RefTraceError.l2_norm_kronecker_le _ _
    _ ≤ ‖finiteGrandFrame G P D scale-originalGrandFrame G π P‖*1 :=
      mul_le_mul_of_nonneg_left Qatlib.Foundations.OperatorErrors.OperatorError.l2_norm_one_le (norm_nonneg _)
    _ ≤ _ := by simpa using he
/-- Coefficient-only raw/reference half-trace transport on the complete
retained-old-input frame. No positivity or Hermitian restriction on X.
The subsequent physical tree/cleanup identification is a separate bridge. -/
theorem grand_coefficient_raw_reference
    (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : GrandSlots G s)
    (D : GrandNumericalFields n κ) (hp : ∀ r, 0 < (D.probability r).2)
    (hd : ∀ x a, 0 < (D.ratio x a).2)
    (scale : ℕ) (hs : 0 < scale) (alpha : ℝ) (halpha : 0 ≤ alpha)
    (ha : ∀ a i, |GrandNumericalFields.slotValue G P D a i-
      originalSlotWeight G π P a i| ≤ alpha)
    (hsmall : ((κ*s : ℕ) : ℝ)*(alpha+1/(scale : ℝ)) < 1)
    (r : ℕ) (X : Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ) :
    let W := finiteGrandFrame G P D scale ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)
    let V := originalGrandFrame G π P ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)
    Matrix.traceNorm (W*X*W.conjTranspose-V*X*V.conjTranspose)/2 ≤
      Real.sqrt (2*((κ*s : ℕ) : ℝ)*(alpha+1/(scale : ℝ)))*Matrix.traceNorm X := by
  have hc := grand_coefficient_frame_endpoint G π P D hp hd scale hs alpha halpha ha hsmall
  dsimp only
  have hW : (finiteGrandFrame G P D scale ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)).conjTranspose*
      (finiteGrandFrame G P D scale ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hc.1, Matrix.one_mul, Matrix.one_kronecker_one]
  have hV : (originalGrandFrame G π P ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)).conjTranspose*
      (originalGrandFrame G π P ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hc.2.1, Matrix.one_mul, Matrix.one_kronecker_one]
  have hdiff : finiteGrandFrame G P D scale ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)-
      originalGrandFrame G π P ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ) =
      (finiteGrandFrame G P D scale-originalGrandFrame G π P) ⊗ₖ
        (1 : Matrix (Fin r) (Fin r) ℂ) := by
    ext i j
    simp [Matrix.kroneckerMap_apply, sub_mul]
  have he := FiniteWeights.frame_raw_error _ _ hW hV
    (Real.sqrt (2*((κ*s : ℕ) : ℝ)*(alpha+1/(scale : ℝ))))
    (by rw [hdiff]; exact hc.2.2.2 r) X
  linarith
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
