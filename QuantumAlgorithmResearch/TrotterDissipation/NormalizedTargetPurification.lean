module

public import QuantumAlgorithmResearch.Concepts.QuantumCircuit.NormalizedTargetPrecision
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelStructureKraus
import Qatlib.Concepts.MixedFidelity.FidelityMetric.PhyslibBridge
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.NormNum

/-!
# Precision transport under purification of a joint input

Packing the additional spectator into the reference realizes both
branch lifts using the existing complete positivity predicate.
Dropping the spectator preserves the two raw traces and contracts
the normalized comparison.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.HspRecovery.SieveLaw
open Qatlib.Concepts.ReferenceError.DensityToRaw
open Qatlib.Foundations.PureStateMath
open scoped BigOperators ComplexOrder

private noncomputable def packedReference (r : ℕ) (Z : Type*) [Fintype Z] :
    Fin r × Z ≃ Fin (r * Fintype.card Z) :=
  ((Equiv.refl (Fin r)).prodCongr (Fintype.equivFin Z)).trans finProdFinEquiv

private noncomputable def spectatorPacking (r d : ℕ) (Z : Type*) [Fintype Z] :
    ((Fin r × Fin d) × Z) ≃ Fin (r * Fintype.card Z) × Fin d where
  toFun x := (packedReference r Z (x.1.1, x.2), x.1.2)
  invFun x := ((((packedReference r Z).symm x.1).1, x.2), ((packedReference r Z).symm x.1).2)
  left_inv := by
    rintro ⟨⟨a, i⟩, u⟩
    change ((((packedReference r Z).symm (packedReference r Z (a, u))).1, i),
      ((packedReference r Z).symm (packedReference r Z (a, u))).2) = ((a, i), u)
    rw [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨b, i⟩
    change (packedReference r Z (((packedReference r Z).symm b).1,
      ((packedReference r Z).symm b).2), i) = (b, i)
    rw [Prod.eta, Equiv.apply_symm_apply]

private theorem spectatorPacking_apply {r d : ℕ} {Z : Type*} [Fintype Z]
    (a : Fin r) (i : Fin d) (u : Z) :
    spectatorPacking r d Z ((a, i), u) = (packedReference r Z (a, u), i) := rfl

private theorem spectatorPacking_symm_apply {r d : ℕ} {Z : Type*} [Fintype Z]
    (a : Fin r) (i : Fin d) (u : Z) :
    (spectatorPacking r d Z).symm (packedReference r Z (a, u), i) = ((a, i), u) :=
  (spectatorPacking r d Z).symm_apply_apply ((a, i), u)

/-- The usual reference amplification with an extra spectator displayed
as a separate last tensor factor. -/
public noncomputable def amplificationWithSpectator {d e r : ℕ}
    {Z : Type*} [Fintype Z] (T : Operator d →ₗ[ℂ] Operator e)
    (X : Matrix ((Fin r × Fin d) × Z) ((Fin r × Fin d) × Z) ℂ) :
    Matrix ((Fin r × Fin e) × Z) ((Fin r × Fin e) × Z) ℂ :=
  (ChannelAmplification T (r * Fintype.card Z)
    (X.submatrix (spectatorPacking r d Z).symm (spectatorPacking r d Z).symm)).submatrix
      (spectatorPacking r e Z) (spectatorPacking r e Z)

/-- The spectator lift applies the supplied system map to each joint
reference block with the original and extra labels held fixed. -/
public theorem amplification_with_spectator_apply {d e r : ℕ} {Z : Type*} [Fintype Z]
    (T : Operator d →ₗ[ℂ] Operator e)
    (X : Matrix ((Fin r × Fin d) × Z) ((Fin r × Fin d) × Z) ℂ)
    (a b : Fin r) (i j : Fin e) (u v : Z) :
    amplificationWithSpectator T X ((a, i), u) ((b, j), v) =
      T (fun k l => X ((a, k), u) ((b, l), v)) i j := by
  simp only [amplificationWithSpectator, Matrix.submatrix_apply, spectatorPacking_apply,
    ChannelAmplification, spectatorPacking_symm_apply]

/-- Discarding the extra spectator commutes with the local map on all
matrices, before conditioning or testing the success flag. -/
public theorem traceRight_amplification_with_spectator {d e r : ℕ} {Z : Type*} [Fintype Z]
    (T : Operator d →ₗ[ℂ] Operator e)
    (X : Matrix ((Fin r × Fin d) × Z) ((Fin r × Fin d) × Z) ℂ) :
    Matrix.traceRight (amplificationWithSpectator T X) =
      ChannelAmplification T r (Matrix.traceRight X) := by
  apply Matrix.ext
  rintro ⟨a, i⟩ ⟨b, j⟩
  let W (u : Z) : Operator d := fun k l => X ((a, k), u) ((b, l), u)
  have hW :
      (∑ u : Z, W u) = (fun k l => ∑ u : Z, X ((a, k), u) ((b, l), u) : Operator d) := by
    apply Matrix.ext
    intro k l
    exact Matrix.sum_apply k l Finset.univ W
  change (∑ u : Z, amplificationWithSpectator T X ((a, i), u) ((b, j), u)) =
    T (fun k l => ∑ u : Z, X ((a, k), u) ((b, l), u)) i j
  simp only [amplification_with_spectator_apply]
  rw [← hW, map_sum, Matrix.sum_apply]

/-- Complete positivity of the physical system map implies positivity
on every positive input with the added spectator. -/
public theorem amplification_with_spectator_posSemidef {d e r : ℕ}
    {Z : Type*} [Fintype Z] (T : Operator d →ₗ[ℂ] Operator e) (hT : CompletelyPositive T)
    (X : Matrix ((Fin r × Fin d) × Z) ((Fin r × Fin d) × Z) ℂ) (hX : X.PosSemidef) :
    (amplificationWithSpectator T X).PosSemidef :=
  (hT _ _ (hX.submatrix (spectatorPacking r d Z).symm)).submatrix (spectatorPacking r e Z)

/-- The positive matrix factor supplies a pure joint vector whose
reduced operator is the input and whose full trace is unchanged. -/
public theorem pure_spectator_extension {I : Type} [Fintype I] [DecidableEq I]
    (X : Matrix I I ℂ) (hX : X.PosSemidef) :
    ∃ ψ : I × I → ℂ,
      let Y := Matrix.vecMulVec ψ (fun x => star (ψ x))
      Y.PosSemidef ∧ Matrix.traceRight Y = X ∧ Matrix.trace Y = Matrix.trace X := by
  obtain ⟨V, hV⟩ := psd_eq_mul_conjTranspose X hX
  let ψ : I × I → ℂ := fun x => V x.1 x.2
  let Y := Matrix.vecMulVec ψ (fun x => star (ψ x))
  have hY : Matrix.traceRight Y = X := by
    apply Matrix.ext
    intro i j
    change (∑ u : I, V i u * star (V j u)) = X i j
    simp only [hV, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine ⟨ψ, Matrix.posSemidef_vecMulVec_self_star ψ, hY, ?_⟩
  exact (Matrix.traceRight_trace Y).symm.trans (congrArg Matrix.trace hY)

/-- Removing a spectator commutes with positive-branch normalization
and with the zero-trace convention. -/
public theorem traceRight_normalized_branch {I Z : Type} [Fintype I] [Fintype Z]
    (A : Matrix (I × Z) (I × Z) ℂ) :
    normalizedPositiveBranch (Matrix.traceRight A) =
      Matrix.traceRight (normalizedPositiveBranch A) := by
  by_cases h : 0 < (Matrix.trace A).re
  · simp only [normalizedPositiveBranch, Matrix.traceRight_trace, ite_eq_left h,
      Matrix.traceRight_smul]
  · have hzero : Matrix.traceRight (0 : Matrix (I × Z) (I × Z) ℂ) = 0 := by
      apply Matrix.ext
      intro i j
      simp [Matrix.traceRight]
    simp only [normalizedPositiveBranch, Matrix.traceRight_trace, ite_eq_right h, hzero]

private theorem normalized_branch_posSemidef {I : Type} [Fintype I]
    (A : Matrix I I ℂ) (hA : A.PosSemidef) : (normalizedPositiveBranch A).PosSemidef := by
  unfold normalizedPositiveBranch
  split
  · rename_i h
    exact hA.smul (by
      rw [← Complex.ofReal_inv]
      exact RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr h.le))
  · exact Matrix.PosSemidef.zero

/-- Dropping the extra reference contracts the normalized comparison
of the two positive branches, including zero-mass outputs. -/
public theorem traceRight_conditioned_contraction {I Z : Type}
    [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
    (A B : Matrix (I × Z) (I × Z) ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Matrix.traceNorm (normalizedPositiveBranch (Matrix.traceRight A) -
      normalizedPositiveBranch (Matrix.traceRight B)) / 2 ≤
      Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) / 2 := by
  have hH := (normalized_branch_posSemidef A hA).isHermitian.sub
    (normalized_branch_posSemidef B hB).isHermitian
  rw [traceRight_normalized_branch, traceRight_normalized_branch, ← Matrix.traceRight_sub]
  exact div_le_div_of_nonneg_right (traceRight_hermitian_trace_contraction _ hH) (by norm_num)

/-- Purifying an actual joint input preserves the success and target
masses for the given operations. The mixed-input comparison is bounded
by the comparison on the same pure extension. -/
public theorem purification_transports_target_precision {d e r : ℕ}
    (S M : Operator d →ₗ[ℂ] Operator e)
    (hS : CompletelyPositive S) (hTNI : TraceNonIncreasing S) (hM : CompletelyPositive M)
    (X : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ) (hX : X.PosSemidef) :
    ∃ ψ : (Fin r × Fin d) × (Fin r × Fin d) → ℂ,
      let Y := Matrix.vecMulVec ψ (fun i => star (ψ i))
      let A := ChannelAmplification S r X
      let B := ChannelAmplification M r X
      let AP := amplificationWithSpectator S Y
      let BP := amplificationWithSpectator M Y
      Y.PosSemidef ∧ Matrix.traceRight Y = X ∧ Matrix.trace Y = Matrix.trace X ∧
      Matrix.trace AP = Matrix.trace A ∧ Matrix.trace BP = Matrix.trace B ∧
      (Matrix.trace A).re ≤ (Matrix.trace X).re ∧
      ((Matrix.trace B).re = 0 → B = 0 ∧ BP = 0) ∧
      Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) / 2 ≤
        Matrix.traceNorm (normalizedPositiveBranch AP - normalizedPositiveBranch BP) / 2 := by
  obtain ⟨ψ, hY, hDrop, hTrY⟩ := pure_spectator_extension X hX
  let Y := Matrix.vecMulVec ψ (fun i => star (ψ i))
  let A := ChannelAmplification S r X
  let B := ChannelAmplification M r X
  let AP := amplificationWithSpectator S Y
  let BP := amplificationWithSpectator M Y
  have hA : Matrix.traceRight AP = A := by
    change Matrix.traceRight (amplificationWithSpectator S Y) = _
    rw [traceRight_amplification_with_spectator, hDrop]
  have hB : Matrix.traceRight BP = B := by
    change Matrix.traceRight (amplificationWithSpectator M Y) = _
    rw [traceRight_amplification_with_spectator, hDrop]
  have hTrA : Matrix.trace AP = Matrix.trace A :=
    (Matrix.traceRight_trace AP).symm.trans (congrArg Matrix.trace hA)
  have hTrB : Matrix.trace BP = Matrix.trace B :=
    (Matrix.traceRight_trace BP).symm.trans (congrArg Matrix.trace hB)
  have hAPpos : AP.PosSemidef := amplification_with_spectator_posSemidef S hS Y hY
  have hBPpos : BP.PosSemidef := amplification_with_spectator_posSemidef M hM Y hY
  refine ⟨ψ, hY, hDrop, hTrY, hTrA, hTrB, amplification_trace_nonincreasing S hTNI X hX, ?_, ?_⟩
  · intro hz
    have hBpos : B.PosSemidef := hM r X hX
    have hzB : Matrix.trace B = 0 :=
      Complex.ext hz (RCLike.nonneg_iff.mp hBpos.trace_nonneg).2
    exact ⟨hBpos.trace_eq_zero_iff.mp hzB, hBPpos.trace_eq_zero_iff.mp (hTrB.trans hzB)⟩
  · have h := traceRight_conditioned_contraction AP BP hAPpos hBPpos
    rw [hA, hB] at h
    exact h

/-- Relabeling both indices commutes with positive-branch normalization,
including its zero-trace convention. -/
public theorem normalized_submatrix_equiv {I J : Type} [Fintype I] [Fintype J]
    (f : J ≃ I) (A : Matrix I I ℂ) :
    normalizedPositiveBranch (A.submatrix f f) = (normalizedPositiveBranch A).submatrix f f := by
  by_cases h : 0 < (Matrix.trace A).re
  · simp only [normalizedPositiveBranch, Matrix.trace_submatrix, ite_eq_left h] <;> rfl
  · simp only [normalizedPositiveBranch, Matrix.trace_submatrix, ite_eq_right h] <;> rfl

/-- A pure-state precision bound stated for the standard finite reference
amplification also applies with the reference displayed in two factors.
The relabeling preserves the trace and the conditioned trace distance. -/
public theorem pure_amplified_bound_with_spectator {d e r : ℕ} {Z : Type}
    [Fintype Z] [DecidableEq Z] (S M : Operator d →ₗ[ℂ] Operator e) (ε : ℝ)
    (hPure : ∀ (n : ℕ) (v : Fin n × Fin d → ℂ),
      let U := Matrix.vecMulVec v (fun i => star (v i))
      Matrix.trace U = 1 →
      Matrix.traceNorm (normalizedPositiveBranch (ChannelAmplification S n U) -
        normalizedPositiveBranch (ChannelAmplification M n U)) / 2 ≤ ε)
    (ψ : (Fin r × Fin d) × Z → ℂ) :
    let X := Matrix.vecMulVec ψ (fun i => star (ψ i))
    Matrix.trace X = 1 →
    Matrix.traceNorm (normalizedPositiveBranch (amplificationWithSpectator S X) -
      normalizedPositiveBranch (amplificationWithSpectator M X)) / 2 ≤ ε := by
  intro X hψ
  let n := r * Fintype.card Z
  let a := spectatorPacking r d Z
  let b := spectatorPacking r e Z
  let v : Fin n × Fin d → ℂ := fun i => ψ (a.symm i)
  let U := Matrix.vecMulVec v (fun i => star (v i))
  have hX : X.submatrix a.symm a.symm = U := rfl
  have hU : Matrix.trace U = 1 := by
    rw [← hX, Matrix.trace_submatrix, hψ]
  let A := ChannelAmplification S n U
  let B := ChannelAmplification M n U
  change Matrix.traceNorm (normalizedPositiveBranch (A.submatrix b b) -
    normalizedPositiveBranch (B.submatrix b b)) / 2 ≤ ε
  rw [normalized_submatrix_equiv, normalized_submatrix_equiv]
  have hsub :
      (normalizedPositiveBranch A).submatrix b b - (normalizedPositiveBranch B).submatrix b b =
        (normalizedPositiveBranch A - normalizedPositiveBranch B).submatrix b b := rfl
  rw [hsub, Qatlib.Concepts.MixedFidelity.FidelityMetric.traceNorm_submatrix_equiv]
  exact hPure n v hU

end QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget
