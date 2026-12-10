module

public import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.QueryDerivatives
public import QuantumInfo.Channels.Unbundled
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-!

# Coherent implementation of finite instruments
-/

namespace QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse

open Finset Matrix
open scoped BigOperators

@[expose] public section

variable {O A B E : Type} [Fintype O] [Fintype A] [Fintype B] [Fintype E]

/-- A finite instrument consists of completely positive branch maps whose sum preserves trace. -/
structure FiniteInstrument (O A B : Type) [Fintype O] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] where
  branch : O → MatrixMap A B ℂ
  completelyPositive : ∀ o, (branch o).IsCompletelyPositive
  tracePreserving : ∀ X, (∑ o, (branch o X).trace) = X.trace

/-- Each branch admits a Kraus family over the same finite index. -/
theorem instrument_kraus_decomposition [DecidableEq A] [DecidableEq B]
    (I : FiniteInstrument O A B) :
    ∃ K : O → (B × A) → Matrix B A ℂ,
      ∀ o, I.branch o = MatrixMap.of_kraus (K o) (K o) := by
  choose K h using fun o => MatrixMap.IsCompletelyPositive.exists_kraus (I.branch o)
    (I.completelyPositive o)
  exact ⟨K, h⟩

/-- The Gram operator of an amplitude whose auxiliary register is discarded. -/
noncomputable def discardAmplitude (ψ : E → A → ℂ) : Matrix A A ℂ :=
  ∑ e, vecMulVec (ψ e) (star (ψ e))

omit [Fintype B] in
/-- Conjugating a pure density by a Kraus operator applies the operator to its amplitude. -/
theorem conjugate_amplitude (K : Matrix B A ℂ) (ψ : A → ℂ) :
    K * vecMulVec ψ (star ψ) * K.conjTranspose = vecMulVec (K *ᵥ ψ) (star (K *ᵥ ψ)) := by
  rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]

/-- This is the branch amplitude obtained by appending the selected outcome and its Kraus label.
The old auxiliary register is kept. -/
def appendKraus (K : O → (B × A) → Matrix B A ℂ) (ψ : E → A → ℂ)
    (o : O) (z : (B × A) × E) : B → ℂ :=
  K o z.1 *ᵥ ψ z.2

/-- Discarding the Kraus labels and the old auxiliary register gives precisely the operational
branch of the instrument on the input reduced density. -/
theorem instrument_branch_dilation [DecidableEq A] [DecidableEq B] (I : FiniteInstrument O A B)
    (K : O → (B × A) → Matrix B A ℂ)
    (hK : ∀ o, I.branch o = MatrixMap.of_kraus (K o) (K o)) (ψ : E → A → ℂ) (o : O) :
    discardAmplitude (appendKraus K ψ o) = I.branch o (discardAmplitude ψ) := by
  unfold discardAmplitude
  rw [hK, MatrixMap.of_kraus_eq_sum_conj]
  simp only [LinearMap.sum_apply, MatrixMap.conj_apply, Matrix.mul_sum, Matrix.sum_mul]
  rw [Fintype.sum_prod_type]
  simp only [appendKraus, conjugate_amplitude]

/-- The trace of the reduced density is the total squared amplitude. -/
theorem discardAmplitude_trace (ψ : E → A → ℂ) :
    (discardAmplitude ψ).trace.re = ∑ e, ∑ i, ‖ψ e i‖ ^ 2 := by
  rw [discardAmplitude, Matrix.trace_sum, Complex.re_sum]
  apply sum_congr rfl
  intro e _
  rw [Matrix.trace_vecMulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- The matrix of the coherent dilation stacks the Kraus operators without deleting the
outcome label. -/
def stackedInstrument (K : O → (B × A) → Matrix B A ℂ) :
    Matrix (O × (B × A) × B) A ℂ :=
  fun i j => K i.1 i.2.1 i.2.2 j

/-- The coherent implementation is a linear map on Euclidean amplitudes. -/
noncomputable def instrumentLift [DecidableEq A] (K : O → (B × A) → Matrix B A ℂ) :
    EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ (O × (B × A) × B) :=
  (stackedInstrument K).toEuclideanLin.toContinuousLinearMap

/-- The coherent implementation preserves the norm, as a consequence of the trace-preserving
instrument equation. -/
theorem instrumentLift_norm [DecidableEq A] [DecidableEq B] (I : FiniteInstrument O A B)
    (K : O → (B × A) → Matrix B A ℂ)
    (hK : ∀ o, I.branch o = MatrixMap.of_kraus (K o) (K o)) (ψ : EuclideanSpace ℂ A) :
    ‖instrumentLift K ψ‖ = ‖ψ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [instrumentLift, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLpLin_apply, Fintype.sum_prod_type]
  let φ (_ : Unit) (i : A) := ψ i
  have htotal := congrArg Complex.re (I.tracePreserving (discardAmplitude φ))
  rw [Complex.re_sum, discardAmplitude_trace] at htotal
  simp_rw [← instrument_branch_dilation I K hK, discardAmplitude_trace, Fintype.sum_prod_type] at htotal
  simpa [stackedInstrument, appendKraus, φ, Matrix.mulVec] using htotal

/-- An arbitrary instrument supplies a norm-one coherent lift for its classical outcome and
environment registers. -/
theorem instrumentLift_contracts [DecidableEq A] [DecidableEq B] (I : FiniteInstrument O A B)
    (K : O → (B × A) → Matrix B A ℂ)
    (hK : ∀ o, I.branch o = MatrixMap.of_kraus (K o) (K o)) :
    ‖instrumentLift K‖ ≤ 1 :=
  (instrumentLift K).opNorm_le_bound zero_le_one fun ψ => by
    rw [instrumentLift_norm I K hK, one_mul]

/-- The coherent output of an instrument chosen by the history. The old history and the new
outcome both remain readable while the Kraus labels remain private. -/
noncomputable def feedForwardAmplitude {H : Type} (K : H → O → (B × A) → Matrix B A ℂ)
    (ψ : EuclideanSpace ℂ (H × E × A)) :
    EuclideanSpace ℂ ((H × O) × ((B × A) × E) × B) :=
  WithLp.toLp 2 fun p =>
    appendKraus (K p.1.1) (fun e i => ψ (p.1.1, e, i)) p.1.2 p.2.1 p.2.2

/-- The classical–quantum density transition is exact even when the current hidden register is
entangled with the active quantum register. -/
theorem feedForward_density {H : Type} [DecidableEq A] [DecidableEq B]
    (I : H → FiniteInstrument O A B) (K : H → O → (B × A) → Matrix B A ℂ)
    (hK : ∀ h o, (I h).branch o = MatrixMap.of_kraus (K h o) (K h o))
    (ψ : EuclideanSpace ℂ (H × E × A)) (h : H) (o : O) :
    discardAmplitude (fun e i => feedForwardAmplitude K ψ ((h, o), e, i)) =
      (I h).branch o (discardAmplitude (fun e i => ψ (h, e, i))) := by
  simp only [feedForwardAmplitude, PiLp.toLp_apply]
  exact instrument_branch_dilation (I h) (K h) (hK h) (fun e i => ψ (h, e, i)) o

/-- Retaining the coherent history during instrument feed-forward preserves the entire
state norm, independently of the matrices chosen at different histories. -/
theorem feedForward_norm {H : Type} [Fintype H] [DecidableEq A] [DecidableEq B]
    (I : H → FiniteInstrument O A B) (K : H → O → (B × A) → Matrix B A ℂ)
    (hK : ∀ h o, (I h).branch o = MatrixMap.of_kraus (K h o) (K h o))
    (ψ : EuclideanSpace ℂ (H × E × A)) :
    ‖feedForwardAmplitude K ψ‖ = ‖ψ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro h _
  have he := congrArg Complex.re ((I h).tracePreserving (discardAmplitude (fun e i => ψ (h, e, i))))
  rw [Complex.re_sum, discardAmplitude_trace] at he
  simp_rw [← feedForward_density I K hK, discardAmplitude_trace] at he
  simpa only [Fintype.sum_prod_type] using he

/-- The timed operation is an isometry defined from the branch Kraus operators. -/
noncomputable def feedForwardLift {H : Type} [Fintype H]
    (K : H → O → (B × A) → Matrix B A ℂ) :
    EuclideanSpace ℂ (H × E × A) →L[ℂ] EuclideanSpace ℂ ((H × O) × ((B × A) × E) × B) :=
  let L : EuclideanSpace ℂ (H × E × A) →ₗ[ℂ] EuclideanSpace ℂ ((H × O) × ((B × A) × E) × B) :=
    { toFun := feedForwardAmplitude K
      map_add' := fun u v => by
        ext p
        change (K p.1.1 p.1.2 p.2.1.1 *ᵥ
          ((fun i => u (p.1.1, p.2.1.2, i)) + (fun i => v (p.1.1, p.2.1.2, i)))) p.2.2 = _
        rw [mulVec_add]
        rfl
      map_smul' := fun c u => by
        ext p
        change (K p.1.1 p.1.2 p.2.1.1 *ᵥ (c • (fun i => u (p.1.1, p.2.1.2, i)))) p.2.2 = _
        rw [mulVec_smul]
        rfl }
  L.toContinuousLinearMap

set_option maxHeartbeats 1800000 in
/-- The operation can be used as a contractive angle-independent gate in a purified query layer. -/
theorem feedForwardLift_contracts {H : Type} [Fintype H] [DecidableEq A] [DecidableEq B]
    (I : H → FiniteInstrument O A B) (K : H → O → (B × A) → Matrix B A ℂ)
    (hK : ∀ h o, (I h).branch o = MatrixMap.of_kraus (K h o) (K h o)) :
    ‖(feedForwardLift (E := E) K)‖ ≤ 1 := by
  apply (feedForwardLift (E := E) K).opNorm_le_bound zero_le_one
  intro ψ
  rw [one_mul]
  have h : feedForwardLift (E := E) K ψ = feedForwardAmplitude K ψ := by
    simp only [feedForwardLift, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  rw [h, feedForward_norm I K hK ψ]

end
end QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse
