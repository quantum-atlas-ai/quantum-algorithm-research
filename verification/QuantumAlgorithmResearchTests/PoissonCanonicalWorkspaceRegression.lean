import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonCanonicalWorkspace
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! # Strict consumers of canonical amplitude estimation with identity workspace

The complete independent types retain the original data target and the actual
ordinary-oracle lift. Concrete two-dimensional auxiliary registers preserve
nonreal diagonal phases and do not mix auxiliary labels. The normalized input
below has amplitudes `3/5` at `(0,0)` and `4i/5` at `(1,1)` and is proved not to
be a product state. Its large-data instance consumes the lower-bound endpoint
at the exact concentration-size boundary. Empty auxiliary registers have no
normalized input, while both algebraic transport identities still apply.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.PoissonCanonicalWorkspaceRegression

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped BigOperators Classical

-- Independently bind every public helper, including the selector's complete type.
example : ∀ {d : ℕ} (k : ℕ) (A B : Operator d),
    amplitudeOracleLift k (A * B) = amplitudeOracleLift k A * amplitudeOracleLift k B :=
  @poisson_amplitude_lift_mul

example : (n k : ℕ) → Fin ((n + 1) * k) → Option (Fin n) :=
  poissonWorkspaceSelector

example (n k : ℕ) (i : Fin ((n + 1) * k)) :
    poissonWorkspaceSelector n k i =
      poissonOffsetSelector n (finProdFinEquiv.symm i).1 := rfl

example : ∀ {n k m : ℕ} (z : Fin m → ℂ) (omega : Fin n → Fin m),
    amplitudeOracleLift k (poissonSelectedPhase (poissonOffsetSelector n) z omega) =
      poissonSelectedPhase (poissonWorkspaceSelector n k) z omega :=
  @poisson_workspace_selected_phase

-- The target is the canonical DATA Hilbert amplitude, regardless of k and psi.
example {n : ℕ} (m : ℝ) (v : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) (U : Operator (n + 1)) :
    poissonCanonicalAmplitude m v U =
      Real.sqrt (branchMass (ApplyGate (poissonOffsetProjector n m) (ApplyGate U v))) := rfl

-- Independently copied complete frozen endpoint: no product or target certificate.
example (n : ℕ) (hn : 0 < n)
    (alpha beta epsilon rho : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hr : 0 < rho) (hr1 : rho ≤ 1)
    (hsep : 2 * epsilon ≤ (1 - (alpha + beta) / 2) * rho)
    (hwidth : 5 * ((1 - (alpha + beta) / 2) * rho) ≤ 2 * (beta - alpha))
    (hsize : 384 ≤ (n : ℝ) * rho ^ 2)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : ℕ)
    (P : ObservedCircuit (Fin ((n + 1) * k))) (hP : observedWellFormed P)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin ((n + 1) * k))) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (decode : List (ℕ × ℕ) → ℝ)
    (hsuccess : ∀ U : Operator (n + 1), U ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ →
      alpha ≤ poissonCanonicalAmplitude ((alpha + beta) / 2) v U →
      poissonCanonicalAmplitude ((alpha + beta) / 2) v U ≤ beta →
      (2 / 3 : ℝ) ≤ observedEventMass (amplitudeOracleLift k U) P psi (fun t => decide
        (|decode t.outcomes - poissonCanonicalAmplitude ((alpha + beta) / 2) v U| ≤ epsilon))) :
    (25 : ℝ) / (1296 * rho ^ 2) ≤ observedQueryBudget P :=
  poisson_canonical_workspace_lower n hn alpha beta epsilon rho ha hab hb he hr hr1
    hsep hwidth hsize v hv k P hP psi hpsi decode hsuccess

-- A nonreal phase repeats on both auxiliary labels, and the reference repeats too.
example : poissonWorkspaceSelector 1 2 0 = none ∧
    poissonWorkspaceSelector 1 2 1 = none ∧
    poissonWorkspaceSelector 1 2 2 = some 0 ∧
    poissonWorkspaceSelector 1 2 3 = some 0 := by decide

example (a b : Fin 2) :
    amplitudeOracleLift 2 (poissonOffsetDiagonal (fun _ : Fin 1 => Complex.I))
        (finProdFinEquiv ((1 : Fin 2), a)) (finProdFinEquiv ((1 : Fin 2), b)) =
      if a = b then Complex.I else 0 := by
  simp only [amplitudeOracleLift, relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, tensorGate_apply]
  change Complex.I * (if a = b then (1 : ℂ) else 0) =
    if a = b then Complex.I else 0
  split_ifs <;> simp

example (a b : Fin 2) :
    amplitudeOracleLift 2 (poissonOffsetDiagonal (fun _ : Fin 1 => Complex.I))
        (finProdFinEquiv ((0 : Fin 2), a)) (finProdFinEquiv ((0 : Fin 2), b)) =
      if a = b then (1 : ℂ) else 0 := by
  simp only [amplitudeOracleLift, relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, tensorGate_apply]
  change (1 : ℂ) * (if a = b then (1 : ℂ) else 0) = _
  simp

example (a b : Fin 2) :
    amplitudeOracleLift 2 (poissonOffsetDiagonal (fun _ : Fin 1 => Complex.I))
        (finProdFinEquiv ((0 : Fin 2), a)) (finProdFinEquiv ((1 : Fin 2), b)) = 0 := by
  simp [amplitudeOracleLift, relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply,
    TensorGate, Matrix.kroneckerMap_apply, poissonOffsetDiagonal]

example : amplitudeOracleLift 2 (poissonOffsetDiagonal (fun _ : Fin 1 => Complex.I)) 2 2 =
      Complex.I ∧
    amplitudeOracleLift 2 (poissonOffsetDiagonal (fun _ : Fin 1 => Complex.I)) 3 3 =
      Complex.I ∧
    amplitudeOracleLift 2 (poissonOffsetDiagonal (fun _ : Fin 1 => Complex.I)) 2 3 = 0 ∧
    amplitudeOracleLift 2 (poissonOffsetDiagonal (fun _ : Fin 1 => Complex.I)) 3 2 = 0 := by
  change Complex.I * (1:ℂ) = Complex.I ∧ Complex.I * (1:ℂ) = Complex.I ∧
    Complex.I * (0:ℂ) = 0 ∧ Complex.I * (0:ℂ) = 0
  simp

-- These identities concern the same actual lift, not a replacement workspace oracle.
example (K : Operator 2) :
    amplitudeOracleLift 2 (poissonOffsetDiagonal (fun _ : Fin 1 => Complex.I) * K) =
      poissonSelectedPhase (poissonWorkspaceSelector 1 2)
        (fun _ : Fin 1 => Complex.I) (fun _ : Fin 1 => 0) * amplitudeOracleLift 2 K := by
  rw [poisson_amplitude_lift_mul,
    poisson_offset_diagonal_selected_phase (fun _ : Fin 1 => Complex.I) (fun _ : Fin 1 => 0),
    poisson_workspace_selected_phase]

private def entangledCorner (n : ℕ) (hn : 0 < n) : Fin ((n + 1) * 2) :=
  ⟨3, by omega⟩

private theorem entangled_corner_ne_zero (n : ℕ) (hn : 0 < n) :
    entangledCorner n hn ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  norm_num [entangledCorner] at hv

/-- A pure entangled state, in the same flat Fin register used by the endpoint. -/
private noncomputable def entangledInput (n : ℕ) (hn : 0 < n) :
    Qatlib.Foundations.PureStateMath.QState (Fin ((n + 1) * 2)) :=
  fun i => if i = 0 then (3 / 5 : ℂ)
    else if i = entangledCorner n hn then 4 * Complex.I / 5 else 0

private theorem entangled_input_normalized (n : ℕ) (hn : 0 < n) :
    Qatlib.Foundations.PureStateMath.Normalized (entangledInput n hn) := by
  rw [normalized_iff_inner_self, inner_apply]
  have hsum :
      (∑ i, (starRingEnd ℂ) (entangledInput n hn i) * entangledInput n hn i) =
        (starRingEnd ℂ) (entangledInput n hn 0) * entangledInput n hn 0 +
        (starRingEnd ℂ) (entangledInput n hn (entangledCorner n hn)) *
          entangledInput n hn (entangledCorner n hn) := by
    apply Finset.sum_eq_add_of_mem (0 : Fin ((n + 1) * 2)) (entangledCorner n hn)
      (Finset.mem_univ _) (Finset.mem_univ _) (Ne.symm (entangled_corner_ne_zero n hn))
    intro i _ hi
    simp [entangledInput, hi.1, hi.2]
  rw [hsum]
  norm_num [entangledInput, entangled_corner_ne_zero, Complex.star_def, map_ofNat]
    ; ring_nf; norm_num [Complex.I_sq]

example (n : ℕ) (hn : 0 < n) : Qatlib.Foundations.PureStateMath.Normalized (entangledInput n hn) :=
  entangled_input_normalized n hn

-- The two nonzero amplitudes are on different DATA and auxiliary coordinates.
-- A product vector would force its 2 by 2 minor to vanish, which this one does not.
example (n : ℕ) (hn : 0 < n) :
    ¬ ∃ (a : Qatlib.Foundations.PureStateMath.QState (Fin (n + 1))) (b : Qatlib.Foundations.PureStateMath.QState (Fin 2)),
      entangledInput n hn = relabelState finProdFinEquiv (TensorState a b) := by
  rintro ⟨a, b, h⟩
  let oneData : Fin (n + 1) := ⟨1, by omega⟩
  have hminor :
      entangledInput n hn (finProdFinEquiv ((0 : Fin (n + 1)), (0 : Fin 2))) *
          entangledInput n hn (finProdFinEquiv (oneData, (1 : Fin 2))) =
        entangledInput n hn (finProdFinEquiv ((0 : Fin (n + 1)), (1 : Fin 2))) *
          entangledInput n hn (finProdFinEquiv (oneData, (0 : Fin 2))) := by
    rw [h]
    simp only [relabelState, Function.comp_apply, Equiv.symm_apply_apply, tensorState_apply]
    ring
  have him := congrArg Complex.im hminor
  norm_num [entangledInput, entangledCorner, oneData, finProdFinEquiv, Fin.ext_iff] at him

example : entangledInput 1 (by norm_num) 0 = (3 / 5 : ℂ) ∧
    entangledInput 1 (by norm_num) 1 = 0 ∧
    entangledInput 1 (by norm_num) 2 = 0 ∧
    entangledInput 1 (by norm_num) 3 = 4 * Complex.I / 5 ∧
    (entangledInput 1 (by norm_num) 3).im = (4 / 5 : ℝ) := by
  norm_num [entangledInput, entangledCorner, Fin.ext_iff]

-- The real oracle acts on that entangled input; the relative i phase becomes -1.
example : ApplyGate
      (amplitudeOracleLift 2 (poissonOffsetDiagonal (fun _ : Fin 1 => Complex.I)))
      (entangledInput 1 (by norm_num)) 3 = (-4 / 5 : ℂ) := by
  rw [poisson_offset_diagonal_selected_phase
      (fun _ : Fin 1 => Complex.I) (fun _ : Fin 1 => 0),
    poisson_workspace_selected_phase]
  simp only [ApplyGate, poissonSelectedPhase, Matrix.mulVec_diagonal]
  change Complex.I * (4 * Complex.I / 5) = (-4/5:ℂ)
  ring_nf
  norm_num [Complex.I_sq]

-- A nonvacuous numerical parameter domain, at the exact size boundary, with
-- the actual entangled input and the original data-only canonical target.
example (P : ObservedCircuit (Fin ((24576 + 1) * 2))) (hP : observedWellFormed P)
    (decode : List (ℕ × ℕ) → ℝ)
    (hsuccess : ∀ U : Operator (24576 + 1),
      U ∈ Matrix.unitaryGroup (Fin (24576 + 1)) ℂ →
      (1 / 4 : ℝ) ≤ poissonCanonicalAmplitude (1 / 2) (Qatlib.Foundations.PureStateMath.Ket 0) U →
      poissonCanonicalAmplitude (1 / 2) (Qatlib.Foundations.PureStateMath.Ket 0) U ≤ (3 / 4 : ℝ) →
      (2 / 3 : ℝ) ≤ observedEventMass (amplitudeOracleLift 2 U) P
        (entangledInput 24576 (by norm_num)) (fun t => decide
          (|decode t.outcomes - poissonCanonicalAmplitude (1 / 2) (Qatlib.Foundations.PureStateMath.Ket 0) U| ≤ (1 / 32 : ℝ)))) :
    (100 / 81 : ℝ) ≤ observedQueryBudget P := by
  have hs : ∀ U : Operator (24576 + 1),
      U ∈ Matrix.unitaryGroup (Fin (24576 + 1)) ℂ →
      (1 / 4 : ℝ) ≤ poissonCanonicalAmplitude (((1 / 4 : ℝ) + 3 / 4) / 2) (Qatlib.Foundations.PureStateMath.Ket 0) U →
      poissonCanonicalAmplitude (((1 / 4 : ℝ) + 3 / 4) / 2) (Qatlib.Foundations.PureStateMath.Ket 0) U ≤ (3 / 4 : ℝ) →
      (2 / 3 : ℝ) ≤ observedEventMass (amplitudeOracleLift 2 U) P
        (entangledInput 24576 (by norm_num)) (fun t => decide
          (|decode t.outcomes -
            poissonCanonicalAmplitude (((1 / 4 : ℝ) + 3 / 4) / 2) (Qatlib.Foundations.PureStateMath.Ket 0) U| ≤ (1 / 32 : ℝ))) := by
    norm_num
    exact hsuccess
  have hl := poisson_canonical_workspace_lower 24576 (by norm_num)
    (1 / 4) (3 / 4) (1 / 32) (1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (Qatlib.Foundations.PureStateMath.Ket 0) (normalized_ket 0) 2 P hP
    (entangledInput 24576 (by norm_num))
    (entangled_input_normalized 24576 (by norm_num)) decode hs
  convert hl using 1; norm_num

-- k = 0 preserves both full algebraic identities without a positivity hypothesis.
example {d : ℕ} (A B : Operator d) :
    amplitudeOracleLift 0 (A * B) = amplitudeOracleLift 0 A * amplitudeOracleLift 0 B :=
  poisson_amplitude_lift_mul 0 A B

example {n m : ℕ} (z : Fin m → ℂ) (omega : Fin n → Fin m) :
    amplitudeOracleLift 0 (poissonSelectedPhase (poissonOffsetSelector n) z omega) =
      poissonSelectedPhase (poissonWorkspaceSelector n 0) z omega :=
  poisson_workspace_selected_phase z omega

example (n : ℕ) : IsEmpty (Fin ((n + 1) * 0)) := by
  simp only [Nat.mul_zero]
  infer_instance

example {n m : ℕ} (z : Fin m → ℂ) (omega : Fin n → Fin m) :
    poissonSelectedPhase (poissonWorkspaceSelector n 0) z omega =
      (1 : Operator ((n + 1) * 0)) := by
  have : IsEmpty (Fin ((n + 1) * 0)) := by
    simp only [Nat.mul_zero]
    infer_instance
  exact Subsingleton.elim _ _

example (n : ℕ) (psi : Qatlib.Foundations.PureStateMath.QState (Fin ((n + 1) * 0))) : ¬ Qatlib.Foundations.PureStateMath.Normalized psi := by
  have : IsEmpty (Fin ((n + 1) * 0)) := by
    simp only [Nat.mul_zero]
    infer_instance
  simp [Qatlib.Foundations.PureStateMath.Normalized]

#print axioms poisson_amplitude_lift_mul
#print axioms poissonWorkspaceSelector
#print axioms poisson_workspace_selected_phase
#print axioms poisson_canonical_workspace_lower
#print axioms entangled_input_normalized

end Qatlib.Tests.PoissonCanonicalWorkspaceRegression
