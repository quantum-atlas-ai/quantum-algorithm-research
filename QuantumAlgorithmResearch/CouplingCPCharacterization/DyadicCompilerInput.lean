import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicCompilerIsometry
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # The actual source input embeds into the proved physical error frame

Only input coordinates are restricted. Every physical output survives the
transport; no actual intermediate or output cleanup is assumed.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Matrix
open scoped Classical Matrix.Norms.L2Operator Kronecker

def compilerFrameBasis (s q a v : ℕ) : WorkBasis (compilerFlag s q) (compilerWork s q) :=
  ⟨compilerRegister s q a v,
    compilerRegister_aux s q a v _ (by dsimp [compilerFlag]; omega),
    compilerRegister_work s q a v⟩

def denseCompilerFrameInput (n precision : ℕ) :
    Matrix (WorkBasis (compilerFlag (rowAddressBits n) (rowSelectorBits n precision))
      (compilerWork (rowAddressBits n) (rowSelectorBits n precision))) (Fin n) ℂ :=
  fun x a => Qatlib.Foundations.PureStateMath.Ket (compilerFrameBasis (rowAddressBits n) (rowSelectorBits n precision) a.val 0) x

theorem compilerRegister_label_zero (s q a v : ℕ) :
    FixedAngle.labelValue (compilerLabel s q) (compilerRegister s q a v) = 0 := by
  apply (labelValue_zero_iff _ _).mpr
  intro i
  exact compilerRegister_aux _ _ _ _ _ (by dsimp [compilerLabel]; omega)

private theorem diagonal_ket_columns {I J : Type*} [Fintype I] [DecidableEq I]
    (basis : J → I) (f : I → ℂ) (hf : ∀ a, f (basis a) = 1) :
    Matrix.diagonal f * Matrix.of (fun x a => Qatlib.Foundations.PureStateMath.Ket (basis a) x) =
      Matrix.of (fun x a => Qatlib.Foundations.PureStateMath.Ket (basis a) x) := by
  ext x a
  rw [Matrix.diagonal_mul]
  by_cases hx : x = basis a
  · subst x; simp [hf, Qatlib.Foundations.PureStateMath.Ket]
  · simp [Qatlib.Foundations.PureStateMath.Ket,hx]

theorem denseCompilerFrameInput_selector (n precision : ℕ) :
    workZeroProjector (compilerLabel (rowAddressBits n) (rowSelectorBits n precision))
      (compilerFlag (rowAddressBits n) (rowSelectorBits n precision))
      (compilerWork (rowAddressBits n) (rowSelectorBits n precision)) *
      denseCompilerFrameInput n precision = denseCompilerFrameInput n precision := by
  apply diagonal_ket_columns
  intro a
  simp only [compilerFrameBasis, compilerRegister_label_zero, ↓reduceIte]

theorem denseCompilerFrameInput_extra (n precision : ℕ) :
    workExtraProjector (compilerFlag (rowAddressBits n) (rowSelectorBits n precision))
      (compilerWork (rowAddressBits n) (rowSelectorBits n precision))
      (compilerExtra (rowAddressBits n) (rowSelectorBits n precision)) *
      denseCompilerFrameInput n precision = denseCompilerFrameInput n precision := by
  apply diagonal_ket_columns
  intro a
  have he := compilerRegister_aux (rowAddressBits n) (rowSelectorBits n precision) a.val 0
    (compilerExtra (rowAddressBits n) (rowSelectorBits n precision)) (by dsimp [compilerExtra]; omega)
  simp only [compilerFrameBasis, he, ↓reduceIte]

theorem denseCompilerFrameInput_isometry (n precision : ℕ) :
    (denseCompilerFrameInput n precision)ᴴ * denseCompilerFrameInput n precision = 1 := by
  have hi : Function.Injective (fun a : Fin n =>
      compilerFrameBasis (rowAddressBits n) (rowSelectorBits n precision) a.val 0) := by
    intro a b he
    apply Fin.ext
    exact compilerRegister_old_injective _ _ _ _ _ _ (rational_source_old_bound a)
      (rational_source_old_bound b) (congrArg Subtype.val he)
  ext a b
  change Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket (compilerFrameBasis (rowAddressBits n) (rowSelectorBits n precision) a.val 0))
    (Qatlib.Foundations.PureStateMath.Ket (compilerFrameBasis (rowAddressBits n) (rowSelectorBits n precision) b.val 0)) = _
  rw [inner_ket_ket]
  simp only [hi.eq_iff, Matrix.one_apply]

private theorem rectangular_ket {I J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix I J ℂ) (j : J) (i : I) : M.mulVec (Qatlib.Foundations.PureStateMath.Ket j) i = M i j := by
  have hk : (Qatlib.Foundations.PureStateMath.Ket j : J → ℂ) = Pi.single j 1 := by
    funext x
    simp only [Qatlib.Foundations.PureStateMath.Ket, Pi.single_apply]
  rw [hk, Matrix.mulVec_single_one]
  rfl

/-- Full physical D, not only a work-preserving D. -/
theorem workColumns_mul_compilerInput (n precision : ℕ)
    (D : Matrix (Reg (denseCompilerWidth n precision)) (Reg (denseCompilerWidth n precision)) ℂ) :
    workColumns (compilerFlag (rowAddressBits n) (rowSelectorBits n precision))
      (compilerWork (rowAddressBits n) (rowSelectorBits n precision)) D *
      denseCompilerFrameInput n precision = D * denseCompilerInput n precision := by
  ext y a
  change (workColumns _ _ D).mulVec (Qatlib.Foundations.PureStateMath.Ket (compilerFrameBasis _ _ a.val 0)) y =
    D.mulVec (Qatlib.Foundations.PureStateMath.Ket (compilerRegister _ _ a.val 0)) y
  rw [rectangular_ket, rectangular_ket]
  rfl

theorem compiler_error_input_factor (n precision : ℕ)
    (D : Matrix (Reg (denseCompilerWidth n precision)) (Reg (denseCompilerWidth n precision)) ℂ) :
    (workColumns (compilerFlag (rowAddressBits n) (rowSelectorBits n precision))
      (compilerWork (rowAddressBits n) (rowSelectorBits n precision)) D *
      workZeroProjector (compilerLabel (rowAddressBits n) (rowSelectorBits n precision))
        (compilerFlag (rowAddressBits n) (rowSelectorBits n precision))
        (compilerWork (rowAddressBits n) (rowSelectorBits n precision)) *
      workExtraProjector (compilerFlag (rowAddressBits n) (rowSelectorBits n precision))
        (compilerWork (rowAddressBits n) (rowSelectorBits n precision))
        (compilerExtra (rowAddressBits n) (rowSelectorBits n precision))) *
      denseCompilerFrameInput n precision = D * denseCompilerInput n precision := by
  rw [Matrix.mul_assoc, denseCompilerFrameInput_extra, Matrix.mul_assoc,
    denseCompilerFrameInput_selector, workColumns_mul_compilerInput]

/-- Uniformly contractive even for empty logical or reference dimensions. -/
theorem denseCompilerFrameInput_reference_norm {R : Type*} [Fintype R] [DecidableEq R]
    (n precision : ℕ) :
    ‖denseCompilerFrameInput n precision ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ 1 := by
  have hg : (denseCompilerFrameInput n precision ⊗ₖ (1 : Matrix R R ℂ))ᴴ *
      (denseCompilerFrameInput n precision ⊗ₖ (1 : Matrix R R ℂ)) =
      (1 : Matrix (Fin n × R) (Fin n × R) ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      denseCompilerFrameInput_isometry, Matrix.one_mul]
    simp
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self (denseCompilerFrameInput n precision ⊗ₖ (1 : Matrix R R ℂ))
  rw [hg] at hn
  have ho := IsStarProjection.norm_le (1 : Matrix (Fin n × R) (Fin n × R) ℂ)
    (IsStarProjection.one (Matrix (Fin n × R) (Fin n × R) ℂ))
  nlinarith [norm_nonneg (denseCompilerFrameInput n precision ⊗ₖ (1 : Matrix R R ℂ))]

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
