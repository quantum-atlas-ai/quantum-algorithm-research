import QuantumAlgorithmResearch.CouplingWarmStart.ComparatorFactory
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.InstrumentCore.PovmBridge

/-!
# Fresh/reset execution of the source-level measured comparator factory

The binary instrument retains the coherent label on success. On failure it
projects onto the complementary event, discards the whole failed bank, appends
a fresh zero bank and executes the remaining attempts. Its CP/TP properties
are derived, as is its equality to the unconditional retry density.

This is a source-level matrix interpreter. FactoryNativeMCX separately proves
the actual native good-bit word and its clean scratch matrix action.
FactoryNativeMeasure connects its single-good-bit measurement, ordinary discard
and fresh reset on arbitrary complex inputs. FactoryNativeComparator separately
connects the shared-prefix comparator. FactoryNativeAttempt composes the
complete native word and all measured retries. The append-then-trace reset
does not certify the physical width or the initialization/discard ledger.
-/
open Matrix
open scoped BigOperators Kronecker ComplexOrder
set_option autoImplicit false
namespace QuantumAlgorithmResearch.CouplingWarmStart

theorem factorySuccessSelection_rows (h : ℕ) :
    factorySuccessSelection h * (factorySuccessSelection h)ᴴ = 1 := by
  ext b c
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, factorySuccessSelection]
  simp only [apply_ite]
  simp [Matrix.one_apply, eq_comm]

noncomputable def factoryGoodProjector (h : ℕ) : Matrix (FactoryBasis h) (FactoryBasis h) ℂ :=
  (factorySuccessSelection h)ᴴ * factorySuccessSelection h

theorem factoryGoodProjector_hermitian (h : ℕ) : (factoryGoodProjector h).IsHermitian := by
  simp [Matrix.IsHermitian, factoryGoodProjector]

theorem factoryGoodProjector_idem (h : ℕ) :
    factoryGoodProjector h * factoryGoodProjector h = factoryGoodProjector h := by
  unfold factoryGoodProjector
  calc
    _ = (factorySuccessSelection h)ᴴ *
        (factorySuccessSelection h * (factorySuccessSelection h)ᴴ) *
          factorySuccessSelection h := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [factorySuccessSelection_rows, Matrix.mul_one]

noncomputable def factoryFailureProjector (h : ℕ) : Matrix (FactoryBasis h) (FactoryBasis h) ℂ :=
  1 - factoryGoodProjector h

theorem factoryFailureProjector_hermitian (h : ℕ) : (factoryFailureProjector h).IsHermitian :=
  Matrix.isHermitian_one.sub (factoryGoodProjector_hermitian h)

theorem factoryFailureProjector_idem (h : ℕ) :
    factoryFailureProjector h * factoryFailureProjector h = factoryFailureProjector h := by
  simp [factoryFailureProjector, Matrix.sub_mul, Matrix.mul_sub, factoryGoodProjector_idem]

-- The failed outcome is the actual complementary projective branch.
theorem factoryFailureBranch_trace (h : ℕ) (A : Bool → ℕ) :
    Matrix.trace (factoryFailureProjector h * outerProduct (factoryAttemptState h A) *
      (factoryFailureProjector h)ᴴ) =
      (1 - factorySuccessMass h A : ℂ) := by
  rw [(factoryFailureProjector_hermitian h).eq, Matrix.trace_mul_cycle,
    factoryFailureProjector_idem, factoryFailureProjector, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
  rw [(outerProduct_density (factoryAttemptState_normalized h A)).2]
  have hg : Matrix.trace (factoryGoodProjector h * outerProduct (factoryAttemptState h A)) =
      Matrix.trace (factorySuccessDensity h A) := by
    rw [factoryGoodProjector, factorySuccessDensity, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
  rw [hg, factorySuccessDensity_trace]


section Reset
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private def factoryAppendOutput (ρ : Matrix J J ℂ) : MatrixMap I (I × J) ℂ where
  toFun X := X ⊗ₖ ρ
  map_add' X Y := Matrix.add_kronecker X Y ρ
  map_smul' a X := by simp only [Matrix.smul_kronecker, RingHom.id_apply]

private noncomputable def factoryResetOutput (ρ : Matrix J J ℂ) : MatrixMap I J ℂ :=
  (CPTPMap.traceLeft (d₁ := I) (d₂ := J)).map.comp (factoryAppendOutput ρ)

private theorem factoryResetOutput_apply (ρ : Matrix J J ℂ) (X : Matrix I I ℂ) :
    factoryResetOutput ρ X = Matrix.trace X • ρ := by
  change Matrix.traceLeft (X ⊗ₖ ρ) = Matrix.trace X • ρ
  ext i j
  simp [Matrix.traceLeft, Matrix.kroneckerMap_apply, Matrix.trace, Finset.sum_mul]

private theorem factoryResetOutput_cp (ρ : Matrix J J ℂ) (hρ : ρ.PosSemidef) :
    (factoryResetOutput (I := I) ρ).IsCompletelyPositive := by
  have ha : (factoryAppendOutput (I := I) ρ).IsCompletelyPositive :=
    MatrixMap.kron_kronecker_const (A := I) (d := J) hρ
  exact ha.comp (CPTPMap.traceLeft (d₁ := I) (d₂ := J)).cp

private theorem factoryResetOutput_tp (ρ : Matrix J J ℂ) (htρ : Matrix.trace ρ = 1) :
    (factoryResetOutput (I := I) ρ).IsTracePreserving := by
  intro X
  rw [factoryResetOutput_apply, Matrix.trace_smul, htρ, smul_eq_mul, mul_one]
end Reset

/-- Real binary projective branching: keep the label on success, otherwise
throw away the entire failed bank, prepare the next fresh zero bank and run
its remaining attempts. No conditioning or normalized failure state. -/
noncomputable def factoryRetryProgram (h : ℕ) (A : Bool → ℕ) :
    ℕ → MatrixMap (FactoryBasis h) Bool ℂ
  | 0 => factoryResetOutput (outerProduct (Qatlib.Foundations.PureStateMath.Ket false))
  | L+1 =>
      ((MatrixMap.conj (factorySuccessSelection h)) +
        (factoryRetryProgram h A L).comp
          ((factoryResetOutput (outerProduct (Qatlib.Foundations.PureStateMath.Ket (factoryZero h)))).comp
            (MatrixMap.conj (factoryFailureProjector h)))).comp
        (MatrixMap.conj (factoryAttemptGate h A))

/-- The zero-attempt exit keeps subnormalized trace mass. -/
theorem factoryRetryProgram_zero_apply (h : ℕ) (A : Bool → ℕ)
    (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) :
    factoryRetryProgram h A 0 X = Matrix.trace X • outerProduct (Qatlib.Foundations.PureStateMath.Ket false) :=
  factoryResetOutput_apply _ X

/-- Exact branch semantics on arbitrary complex input, before assuming a fresh
zero bank. The failed branch is discarded before the recursive output is used. -/
theorem factoryRetryProgram_succ_apply (h : ℕ) (A : Bool → ℕ) (L : ℕ)
    (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) :
    let Y := factoryAttemptGate h A * X * (factoryAttemptGate h A)ᴴ
    factoryRetryProgram h A (L+1) X =
      factorySuccessSelection h * Y * (factorySuccessSelection h)ᴴ +
      Matrix.trace (factoryFailureProjector h * Y * (factoryFailureProjector h)ᴴ) •
        factoryRetryProgram h A L (outerProduct (Qatlib.Foundations.PureStateMath.Ket (factoryZero h))) := by
  dsimp only
  rw [factoryRetryProgram]
  simp only [LinearMap.comp_apply, LinearMap.add_apply, MatrixMap.conj,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [factoryResetOutput_apply, map_smul]

theorem factoryRetryProgram_tp (h : ℕ) (A : Bool → ℕ) (L : ℕ) :
    (factoryRetryProgram h A L).IsTracePreserving := by
  induction L with
  | zero => exact factoryResetOutput_tp _ (outerProduct_density (normalized_ket false)).2
  | succ L ih =>
    intro X
    let Y := factoryAttemptGate h A * X * (factoryAttemptGate h A)ᴴ
    change Matrix.trace
      (factorySuccessSelection h * Y * (factorySuccessSelection h)ᴴ +
        factoryRetryProgram h A L (factoryResetOutput (outerProduct (Qatlib.Foundations.PureStateMath.Ket (factoryZero h)))
          (factoryFailureProjector h * Y * (factoryFailureProjector h)ᴴ))) = Matrix.trace X
    rw [Matrix.trace_add, ih,
      factoryResetOutput_tp _ (outerProduct_density (normalized_ket (factoryZero h))).2]
    have hs : Matrix.trace (factorySuccessSelection h * Y * (factorySuccessSelection h)ᴴ) =
        Matrix.trace (factoryGoodProjector h * Y) := by
      rw [factoryGoodProjector, Matrix.trace_mul_cycle]
    rw [hs, (factoryFailureProjector_hermitian h).eq, Matrix.trace_mul_cycle, factoryFailureProjector_idem,
      factoryFailureProjector, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, add_sub_cancel]
    dsimp [Y]
    have hu : (factoryAttemptGate h A)ᴴ * factoryAttemptGate h A = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (factoryAttemptGate_unitary h A)
    rw [Matrix.trace_mul_cycle, hu, Matrix.one_mul]

theorem factoryRetryProgram_cp (h : ℕ) (A : Bool → ℕ) (L : ℕ) :
    (factoryRetryProgram h A L).IsCompletelyPositive := by
  induction L with
  | zero => exact factoryResetOutput_cp _ (outerProduct_posSemidef _)
  | succ L ih =>
    have hr : (factoryResetOutput (I := FactoryBasis h)
        (outerProduct (Qatlib.Foundations.PureStateMath.Ket (factoryZero h)))).IsCompletelyPositive :=
      factoryResetOutput_cp _ (outerProduct_posSemidef _)
    exact (MatrixMap.conj_isCompletelyPositive (factoryAttemptGate h A)).comp
      ((MatrixMap.conj_isCompletelyPositive _).add
        (((MatrixMap.conj_isCompletelyPositive _).comp hr).comp ih))

theorem factoryRetryProgram_output (h : ℕ) (A : Bool → ℕ) (L : ℕ) :
    factoryRetryProgram h A L (outerProduct (Qatlib.Foundations.PureStateMath.Ket (factoryZero h))) =
      factoryRetryDensity h A L := by
  induction L with
  | zero =>
    rw [factoryRetryProgram, factoryResetOutput_apply,
      (outerProduct_density (normalized_ket (factoryZero h))).2, one_smul]
    rfl
  | succ L ih =>
    have hp : factoryAttemptGate h A * outerProduct (Qatlib.Foundations.PureStateMath.Ket (factoryZero h)) *
        (factoryAttemptGate h A)ᴴ = outerProduct (factoryAttemptState h A) :=
      Qatlib.Concepts.InstrumentCore.PovmBridge.conjugate_outerProduct _ _
    rw [factoryRetryProgram]
    simp only [LinearMap.comp_apply, LinearMap.add_apply, MatrixMap.conj,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [hp]
    change factorySuccessDensity h A +
      factoryRetryProgram h A L (factoryResetOutput (outerProduct (Qatlib.Foundations.PureStateMath.Ket (factoryZero h)))
        (factoryFailureProjector h * outerProduct (factoryAttemptState h A) * (factoryFailureProjector h)ᴴ)) = _
    rw [factoryResetOutput_apply, factoryFailureBranch_trace, map_smul, ih]
    simp only [factoryRetryDensity, Complex.ofReal_sub, Complex.ofReal_one]

end QuantumAlgorithmResearch.CouplingWarmStart
