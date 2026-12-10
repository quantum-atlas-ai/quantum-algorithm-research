module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLowerPair
public import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardHybrid.AmplitudeExpectedHybrid
public import Qatlib.Concepts.ReferenceError.RefTraceError.TensorOperatorNorm
public import Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
public import Qatlib.Foundations.MatrixGeometry.BranchUnitary.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # G14 expected-query replacement with a direction register -/

@[expose] public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLower

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.MatrixGeometry.BranchUnitary
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-- A controlled matrix has operator norm bounded by a uniform norm bound on every block. -/
theorem g14Controlled_norm_le {I C : Type*} [Fintype I] [DecidableEq I]
    [Fintype C] [DecidableEq C] (B : C → Matrix I I ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hB : ∀ c, ‖B c‖ ≤ δ) : ‖controlled B‖ ≤ δ := by
  apply l2_opNorm_le_of_mulVec_le hδ
  intro v
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))).mp ?_
  rw [norm_toEuclidean_fromVec_sq, mul_pow, norm_toEuclidean_fromVec_sq,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i c => ‖v (i, c)‖ ^ 2)]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  have hb := l2_norm_mulVec_fromVec_le (B c) (fun i => v (i, c))
  have hbc := hb.trans (mul_le_mul_of_nonneg_right (hB c) (norm_nonneg _))
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))).mpr hbc
  rw [mul_pow, norm_toEuclidean_fromVec_sq, norm_toEuclidean_fromVec_sq] at hsq
  simpa only [controlled_apply] using hsq

/-- The fixed direction register chooses the supplied preparation or its literal adjoint. -/
def g14BothDirections {I : Type*} (U : Matrix I I ℂ) :
    Matrix (I × Bool) (I × Bool) ℂ :=
  controlled fun reverse : Bool => if reverse then Uᴴ else U

/-- Supplying both legal query directions gives a legal unitary to the enlarged model. -/
theorem g14BothDirections_unitary {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    g14BothDirections U ∈ Matrix.unitaryGroup (I × Bool) ℂ := by
  apply controlled_unitary
  intro reverse
  cases reverse
  · exact hU
  · exact conjTranspose_mem_unitaryGroup hU

/-- Selectable forward and reverse calls share the original operator distance bound. -/
theorem g14BothDirections_distance {I : Type*} [Fintype I] [DecidableEq I]
    (U V : Matrix I I ℂ) : ‖g14BothDirections U - g14BothDirections V‖ ≤ ‖U - V‖ := by
  let family (W : Matrix I I ℂ) (c : Bool) := if c then Wᴴ else W
  have he : g14BothDirections U - g14BothDirections V =
      controlled (fun c => family U c - family V c) := by
    ext ⟨i, c⟩ ⟨j, b⟩
    by_cases hc : c = b <;>
      simp [g14BothDirections, family, controlled, Matrix.blockDiagonal_apply, hc]
  rw [he]
  apply g14Controlled_norm_le _ (norm_nonneg _)
  intro c
  cases c
  · exact le_rfl
  · change ‖Uᴴ - Vᴴ‖ ≤ ‖U - V‖
    rw [← Matrix.conjTranspose_sub, ← Matrix.star_eq_conjTranspose, norm_star]

/-- One stronger call can apply either direction, with the direction bit retained. -/
noncomputable def directionalCompletion (χ : ℝ) (side : Bool) :
    Matrix (Fin 2 × Bool) (Fin 2 × Bool) ℂ :=
  controlled fun reverse : Bool =>
    if reverse then (g14Completion χ side)ᴴ else g14Completion χ side

/-- Both directions act in their literal blocks with no oracle-dependent label changes. -/
theorem directionalCompletion_slice (χ : ℝ) (side reverse : Bool)
    (ψ : Fin 2 × Bool → ℂ) (i : Fin 2) :
    (directionalCompletion χ side *ᵥ ψ) (i, reverse) =
      ((if reverse then (g14Completion χ side)ᴴ else g14Completion χ side) *ᵥ
        (fun j => ψ (j, reverse))) i :=
  controlled_apply _ _ _ _

/-- The direction-selecting call is unitary on the two blocks. -/
theorem directionalCompletion_unitary (χ : ℝ) (side : Bool) :
    directionalCompletion χ side ∈ Matrix.unitaryGroup (Fin 2 × Bool) ℂ := by
  apply controlled_unitary
  intro reverse
  cases reverse
  · exact g14Completion_unitary χ side
  · exact conjTranspose_mem_unitaryGroup (g14Completion_unitary χ side)

/-- Comparing the hard pair in both direction blocks costs no norm factor. -/
theorem directionalCompletion_distance {χ : ℝ} (hχ : 0 < χ) :
    ‖directionalCompletion χ true - directionalCompletion χ false‖ ≤ 2 / χ := by
  let J : Matrix (Fin 2 × Bool) (Fin 2 × Bool) ℂ :=
    controlled fun b : Bool => planeRotation 0 (if b then -1 else 1)
  have hJ : J ∈ Matrix.unitaryGroup (Fin 2 × Bool) ℂ := by
    apply controlled_unitary
    intro b
    cases b <;> apply planeRotation_unitary <;> norm_num
  have hD : directionalCompletion χ true - directionalCompletion χ false =
      ((2 * g14Sin χ : ℝ) : ℂ) • J := by
    ext ⟨i, b⟩ ⟨j, c⟩
    cases b <;> cases c <;> fin_cases i <;> fin_cases j <;>
      simp [J, directionalCompletion, controlled, Matrix.blockDiagonal_apply, g14Completion,
        planeRotation, Matrix.conjTranspose_apply, Complex.conj_ofReal, Complex.ofReal_mul] <;> ring
  have hs : 0 ≤ g14Sin χ := by unfold g14Sin; positivity
  have hr : χ ≤ Real.sqrt (1 + χ ^ 2) := by
    apply (Real.le_sqrt hχ.le (by positivity)).2
    linarith
  rw [hD, norm_smul, CStarRing.norm_of_mem_unitary hJ, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (by norm_num) hs), g14Sin, mul_one_div]
  exact div_le_div_of_nonneg_left (by norm_num) hχ hr

/-- A tagged hard oracle on the data, direction bit and a finite spectator workspace. -/
noncomputable def workspaceCompletion {A : Type*} [DecidableEq A]
    {d : ℕ} (layout : (Fin 2 × Bool) × A ≃ Fin d) (χ : ℝ) (side : Bool) : Operator d :=
  relabelGate layout (directionalCompletion χ side ⊗ₖ (1 : Matrix A A ℂ))

/-- Adding the spectator space and relabeling the basis preserves unitarity. -/
theorem workspaceCompletion_unitary {A : Type*} [Fintype A] [DecidableEq A] {d : ℕ}
    (layout : (Fin 2 × Bool) × A ≃ Fin d) (χ : ℝ) (side : Bool) :
    workspaceCompletion layout χ side ∈ Matrix.unitaryGroup (Fin d) ℂ :=
  (relabelGate_mem_unitaryGroup layout _).2
    (Matrix.kronecker_mem_unitary (directionalCompletion_unitary χ side)
      (Submonoid.one_mem _))

/-- No factor depending on the workspace dimension enters the hard-pair distance. -/
theorem workspaceCompletion_distance {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    {d : ℕ} (layout : (Fin 2 × Bool) × A ≃ Fin d) {χ : ℝ} (hχ : 0 < χ) :
    ‖workspaceCompletion layout χ true - workspaceCompletion layout χ false‖ ≤ 2 / χ := by
  rw [workspaceCompletion, workspaceCompletion, l2_norm_relabelGate_sub,
    kronecker_sub_left, l2_norm_kronecker, l2_norm_one_eq, mul_one]
  exact directionalCompletion_distance hχ

/-- The paid statistic of a finite adaptive tree changes by at most the oracle distance
times the expected number of queries, including histories that halt before any query. -/
theorem g14AdaptiveRecordHybrid {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    {d : ℕ} (layout : (Fin 2 × Bool) × A ≃ Fin d) {χ : ℝ} (hχ : 0 < χ)
    (P : ObservedCircuit (Fin d)) (hP : observedWellFormed P)
    (ρ : Operator d) (hρ : ρ.PosSemidef)
    (f : List (ℕ × ℕ) → ℝ) (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) :
    |observedRecordExpectation (workspaceCompletion layout χ true) P ρ f -
      observedRecordExpectation (workspaceCompletion layout χ false) P ρ f| ≤
      (2 / χ) * mixedExpectedQueries (workspaceCompletion layout χ true) P ρ := by
  have h := amplitude_record_expected_hybrid
    _ _ (workspaceCompletion_unitary layout χ true) (workspaceCompletion_unitary layout χ false)
    P hP ρ hρ f hf
  have hn := amplitude_expected_queries_nonneg (workspaceCompletion layout χ true) P ρ hρ
  exact h.trans (mul_le_mul_of_nonneg_right (workspaceCompletion_distance layout hχ) hn)

/-- In the finite adaptive model the signed-readout lower bound is already linear in the
measured expected query count under the first oracle. -/
theorem g14AdaptiveRecordLower {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    {d : ℕ} (layout : (Fin 2 × Bool) × A ≃ Fin d) {χ gap : ℝ} (hχ : 0 < χ)
    (P : ObservedCircuit (Fin d)) (hP : observedWellFormed P)
    (ρ : Operator d) (hρ : ρ.PosSemidef)
    (f : List (ℕ × ℕ) → ℝ) (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1)
    (hgap : gap ≤ observedRecordExpectation (workspaceCompletion layout χ true) P ρ f -
      observedRecordExpectation (workspaceCompletion layout χ false) P ρ f) :
    gap * χ / 2 ≤ mixedExpectedQueries (workspaceCompletion layout χ true) P ρ := by
  have h := (hgap.trans (le_abs_self _)).trans (g14AdaptiveRecordHybrid layout hχ P hP ρ hρ f hf)
  rw [div_mul_eq_mul_div] at h
  have hq := (le_div_iff₀ hχ).mp h
  linarith

/-- A finite measurement statistic with unit input trace and scores in the unit interval
has expectation in the unit interval. -/
theorem g14RecordExpectation_unitInterval {d : ℕ} (O : Operator d)
    (hO : O ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (P : ObservedCircuit (Fin d)) (hP : observedWellFormed P)
    (ρ : Operator d) (hρ : ρ.PosSemidef) (htrace : (Matrix.trace ρ).re = 1)
    (f : List (ℕ × ℕ) → ℝ) (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) :
    0 ≤ observedRecordExpectation O P ρ f ∧ observedRecordExpectation O P ρ f ≤ 1 := by
  rw [observedRecordExpectation_eq_instrument O hO P hP]
  let J := observedInstrument O hO P hP
  change (0 ≤ ∑ o, instrumentProb J ρ o * f (observedLeaf O P o).outcomes) ∧
    (∑ o, instrumentProb J ρ o * f (observedLeaf O P o).outcomes) ≤ 1
  constructor
  · exact Finset.sum_nonneg fun o _ =>
      mul_nonneg (instrumentProb_nonneg J hρ o) (hf _).1
  · calc
      _ ≤ ∑ o, instrumentProb J ρ o := Finset.sum_le_sum fun o _ => by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (hf (observedLeaf O P o).outcomes).2
            (instrumentProb_nonneg J hρ o)
      _ = 1 := (sum_instrumentProb J ρ).trans htrace

/-- The floor-cap inequality follows from the exact expected hybrid and unit trace.
For caps below the expected budget either the tail allowance already exceeds one
or the cap is zero, where unitary distance is at most two. -/
theorem g14AdaptiveRecordPrefix {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    {d : ℕ} (layout : (Fin 2 × Bool) × A ≃ Fin d) {χ gap Q : ℝ} (hχ : 1 ≤ χ)
    (P : ObservedCircuit (Fin d)) (hP : observedWellFormed P)
    (ρ : Operator d) (hρ : ρ.PosSemidef) (htrace : (Matrix.trace ρ).re = 1)
    (f : List (ℕ × ℕ) → ℝ) (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1)
    (hgap : gap ≤ observedRecordExpectation (workspaceCompletion layout χ true) P ρ f -
      observedRecordExpectation (workspaceCompletion layout χ false) P ρ f)
    (hQ : mixedExpectedQueries (workspaceCompletion layout χ true) P ρ ≤ Q) (cap : ℕ) :
    gap ≤ 2 / χ * (cap : ℝ) + 2 * Q / ((cap : ℝ) + 1) := by
  have hp : 0 < χ := by linarith
  have hnonneg := (amplitude_expected_queries_nonneg _ P ρ hρ).trans hQ
  have hδ : 0 ≤ 2 / χ := by positivity
  have hdist : gap ≤ (2 / χ) * Q :=
    ((hgap.trans (le_abs_self _)).trans
      (g14AdaptiveRecordHybrid layout hp P hP ρ hρ f hf)).trans
        (mul_le_mul_of_nonneg_left hQ hδ)
  have hg1 : gap ≤ 1 := by
    have hu := (g14RecordExpectation_unitInterval _ (workspaceCompletion_unitary layout χ true)
      P hP ρ hρ htrace f hf).2
    have hv := (g14RecordExpectation_unitInterval _ (workspaceCompletion_unitary layout χ false)
      P hP ρ hρ htrace f hf).1
    linarith
  have hc : 0 ≤ (cap : ℝ) := by positivity
  have hd : 0 < (cap : ℝ) + 1 := by positivity
  by_cases hcap : Q ≤ (cap : ℝ)
  · exact (hdist.trans (mul_le_mul_of_nonneg_left hcap hδ)).trans
      (le_add_of_nonneg_right (by positivity))
  by_cases htail : (cap : ℝ) + 1 ≤ 2 * Q
  · have h1 : (1 : ℝ) ≤ 2 * Q / ((cap : ℝ) + 1) :=
      (le_div_iff₀ hd).mpr (by simpa using htail)
    exact (hg1.trans h1).trans (le_add_of_nonneg_left (by positivity))
  have hz : cap = 0 := by
    by_contra hn
    have hnp : 0 < cap := Nat.pos_of_ne_zero hn
    have h1 : (1 : ℝ) ≤ (cap : ℝ) := by exact_mod_cast hnp
    linarith [lt_of_not_ge hcap, lt_of_not_ge htail]
  have h2 : 2 / χ ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  simpa [hz] using hdist.trans (mul_le_mul_of_nonneg_right h2 hnonneg)

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLower
