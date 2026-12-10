import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialGateAccuracy
import QuantumAlgorithmResearch.MultivarNorm.QuadraticBinomialNorm
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Concepts.MatrixAccess.RitzPipeline.KnownGatePerturbation
import Qatlib.Concepts.MatrixAccess.RitzPipeline.KnownGateApproximationData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.Postselection

/-! Full G70, nonidentity gate replacements, and the real kernel-leakage boundary. -/
namespace Tests.MultivarNormGateAccuracy
open Matrix QuantumAlgorithmResearch.MultivarNorm

open scoped Matrix.Norms.L2Operator

example : ∀ (d z : ℚ × ℚ) (τ : ℚ), 0 < τ →
  0 < rationalBinomialComplexSize d + rationalBinomialComplexSize z →
  ∃ D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ,
  ∀ (S : Type) [Fintype S] [DecidableEq S] (η : ℝ)
    (f : Matrix (QuadraticWorkspace × S) (QuadraticWorkspace × S) ℂ →
      Matrix (QuadraticWorkspace × S) (QuadraticWorkspace × S) ℂ),
  0 ≤ η →
  let cs := rationalBinomialComplexWord (S := S) d z τ D P
  KnownGateApproximation cs f η →
  ∀ (A : Bool → Matrix S S ℂ) (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ),
  U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ →
  (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
    Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A →
  let ds := replaceKnownGates f cs
  let W := evaluate (quadraticRaw U) ds
  let E := quadraticExternal (S := S)
  let Q := (rationalBinomialComplexScale d z τ : ℂ)⁻¹ •
    reenteredQuadraticTarget (rationalBinomialComplex d) (rationalBinomialComplex z) A
  WellFormedAdjointCircuit ds ∧ adjointQueryCount ds = 5 ∧ adjointGateCount ds = 16 ∧
  BlockEncoding Q W E E 1 (16*η) ∧
  ∀ ψ : Qatlib.Foundations.PureStateMath.QState S, Qatlib.Foundations.PureStateMath.Normalized ψ →
    ‖stateVector (postselectionVector W E E ψ) - stateVector (Q *ᵥ ψ)‖ ≤ 16*η ∧
    |postselectionProbability W E E ψ - ‖stateVector (Q *ᵥ ψ)‖^2| ≤
      (16*η)*(2*‖stateVector (Q *ᵥ ψ)‖+16*η) ∧
    (Q *ᵥ ψ = 0 → postselectionProbability W E E ψ ≤ (16*η)^2) ∧
    (16*η < ‖stateVector (Q *ᵥ ψ)‖ →
      0 < postselectionProbability W E E ψ ∧
      ∃ φ : Qatlib.Foundations.PureStateMath.QState S, postselectionOutput W E E ψ = some φ ∧
        IsNormalizedApplication Q ψ φ (2*(16*η)/‖stateVector (Q *ᵥ ψ)‖)) :=
  rational_binomial_gate_accuracy

#print axioms QuantumAlgorithmResearch.MultivarNorm.rational_binomial_gate_accuracy
#print axioms Qatlib.Concepts.MatrixAccess.RitzPipeline.evaluate_known_gate_error

example {H : Type} [Fintype H] [DecidableEq H] (U : Matrix H H ℂ)
    (f : Matrix H H ℂ → Matrix H H ℂ) :
    ‖evaluate U (replaceKnownGates f [.forward,.backward]) -
      evaluate U [.forward,.backward]‖ ≤ 0 := by simp [replaceKnownGates, replaceKnownInstruction]

private noncomputable def s : ℂ := (9999 + 200*Complex.I)/10001

private theorem s_unitary : s ∈ unitary ℂ := by
  constructor <;> apply Complex.ext <;> norm_num [s]

private theorem s_close : ‖s-1‖ ≤ 1/40 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1
  rw [Complex.sq_norm]
  norm_num [s, Complex.normSq_apply]

private theorem phase_approximation {H : Type} [Fintype H] [DecidableEq H]
    (cs : List (AdjointStep H)) (hw : WellFormedAdjointCircuit cs) :
    KnownGateApproximation cs (fun A => s • A) (1/40) := by
  intro A hA
  have hu := hw A hA
  refine ⟨Unitary.smul_mem_of_mem s_unitary hu,?_⟩
  rw [show s • A - A = (s-1) • A by simp [sub_smul], norm_smul]
  exact (mul_le_mul s_close (unitary_norm_le_one hu) (norm_nonneg A) (by norm_num)).trans
    (by norm_num)

-- Nonidentity replacement gates in the actual generated circuit still have a positive branch.
example : ∃ (D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ)
    (U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ),
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    let cs := rationalBinomialComplexWord (S := Fin 2) (0,0) (2,0) (1/10) D P
    let W := evaluate (quadraticRaw U) (replaceKnownGates (fun A => s • A) cs)
    let E := quadraticExternal (S := Fin 2)
    let Q := (rationalBinomialComplexScale (0,0) (2,0) (1/10) : ℂ)⁻¹ •
      reenteredQuadraticTarget 0 2 quadraticSharpTuple
    BlockEncoding Q W E E 1 (2/5) ∧
    0 < postselectionProbability W E E (Pi.single 0 1) := by
  obtain ⟨hβ,_,hupper,_,D,P,h⟩ := rational_binomial_complex_filter (0,0) (2,0) (1/10)
    (by norm_num) (by norm_num [rationalBinomialComplexSize])
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction quadraticSharpTuple quadratic_sharp_block_contraction
  obtain ⟨he,hw,_,hg,_,_⟩ := h (Fin 2) quadraticSharpTuple U hU hs
  let cs := rationalBinomialComplexWord (S := Fin 2) (0,0) (2,0) (1/10) D P
  let E := quadraticExternal (S := Fin 2)
  let β := rationalBinomialComplexScale (0,0) (2,0) (1/10)
  let Q := (β : ℂ)⁻¹ • reenteredQuadraticTarget 0 2 quadraticSharpTuple
  have hraw : quadraticRaw U ∈ Matrix.unitaryGroup (QuadraticWorkspace × Fin 2) ℂ :=
    oneQuerySignalRaw_unitary (packing_memory_raw_unitary hU)
  have hb : BlockEncoding Q (evaluate (quadraticRaw U) (replaceKnownGates (fun A => s • A) cs))
      E E 1 (2/5) := by
    have hh := known_gate_block_encoding cs (fun A => s • A) (1/40) (quadraticRaw U)
      hw hraw (phase_approximation cs hw) (by norm_num) he
    change adjointGateCount cs = 16 at hg
    have herror : (adjointGateCount cs : ℝ)*(1/40) = 2/5 := by rw [hg]; norm_num
    rw [herror] at hh
    simpa only [Q, E, β, rationalBinomialComplex, Rat.cast_zero, Rat.cast_ofNat,
      zero_mul, add_zero] using hh
  refine ⟨D,P,U,hU,hb,?_⟩
  have hψ : Qatlib.Foundations.PureStateMath.Normalized (Pi.single (0 : Fin 2) (1 : ℂ)) := by
    norm_num [Qatlib.Foundations.PureStateMath.Normalized, Fin.sum_univ_succ, Pi.single_apply]
  have hβr : (0 : ℝ) < β := by exact_mod_cast hβ
  have hmax : (β : ℝ) ≤ 11/10 := by
    norm_num [rationalBinomialComplex, quadraticBinomialScale] at hupper
    exact hupper
  have hx : reenteredQuadraticTarget 0 2 quadraticSharpTuple *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
    ext i
    fin_cases i <;> norm_num [reenteredQuadraticTarget, quadraticSharpTuple, Matrix.mulVec,
      Matrix.mul_apply, dotProduct, Fin.sum_univ_succ, Pi.single_apply]
  have hn : ‖stateVector (Q *ᵥ Pi.single 0 1)‖ = (β : ℝ)⁻¹ := by
    dsimp only [Q]
    rw [Matrix.smul_mulVec, hx]
    change ‖(β : ℂ)⁻¹ • stateVector (Pi.single 0 1)‖ = (β : ℝ)⁻¹
    rw [norm_smul, (normalized_iff_stateVector_norm _).mp hψ, mul_one, norm_inv,
      Complex.norm_ratCast, abs_of_pos hβr]
  have hgap : 2/5 < ‖stateVector (Q *ᵥ Pi.single 0 1)‖ := by
    rw [hn, inv_eq_one_div]
    apply (lt_div_iff₀ hβr).2
    nlinarith only [hmax]
  exact ((Qatlib.Concepts.BlockEncoding.Postselection.Encoding.BlockEncoding.postselection_output_of_gap hb) hψ hgap).1

private def L : Matrix (Fin 2) Unit ℂ := fun i _ => if i = 0 then 1 else 0
private def R : Matrix (Fin 2) Unit ℂ := fun i _ => if i = 1 then 1 else 0
private noncomputable def rotation : Matrix (Fin 2) (Fin 2) ℂ := !![3/5,-4/5; 4/5,3/5]

private theorem rotation_unitary : rotation ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [rotation, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Fin.sum_univ_succ, map_ofNat]

private theorem L_isometry : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry L := by
  ext i j
  cases i; cases j
  norm_num [L, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]

private theorem R_isometry : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry R := by
  ext i j
  cases i; cases j
  norm_num [R, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]

private noncomputable def leakyWord : Matrix (Fin 2) (Fin 2) ℂ :=
  evaluate 1 (replaceKnownGates (fun _ => rotation) [.gate 1])
-- A genuinely impossible ideal branch can become possible after gate approximation.
example : ProjectedUnitaryEncoding (0 : Matrix Unit Unit ℂ) (evaluate 1 [.gate 1]) L R ∧
    KnownGateApproximation [.gate (1 : Matrix (Fin 2) (Fin 2) ℂ)] (fun _ => rotation) 2 ∧
    postselectionProbability leakyWord L R (fun _ => 1) = 16/25 ∧
    postselectionOutput leakyWord L R (fun _ => 1) ≠ none := by
  have hv : postselectionVector leakyWord L R (fun _ => 1) = (fun _ => (-4/5 : ℂ)) := by
    ext i
    cases i
    norm_num [postselectionVector, compress, leakyWord, replaceKnownGates, replaceKnownInstruction,
      evaluate, instructionMatrix, L, R, rotation, Matrix.mulVec, Matrix.mul_apply,
      dotProduct, Fin.sum_univ_succ, Matrix.conjTranspose_apply]
  refine ⟨⟨by simp [evaluate, instructionMatrix],L_isometry,R_isometry,?_⟩,?_,?_,?_⟩
  · ext i j
    cases i; cases j
    norm_num [compress, L, R, evaluate, instructionMatrix, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_succ]
  · intro A hA
    simp only [List.mem_singleton, Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate.injEq] at hA
    subst A
    refine ⟨rotation_unitary,?_⟩
    have hr := unitary_norm_le_one rotation_unitary
    have hI := matrix_one_norm_le (I := Fin 2)
    exact (norm_sub_le _ _).trans (by linarith only [hr,hI])
  · rw [postselectionProbability_eq_norm_sq L_isometry, hv]
    norm_num [stateVector, EuclideanSpace.norm_sq_eq]
  · rw [postselectionOutput, hv]
    intro hnone
    have hz := (conditionalState_eq_none_iff (fun _ : Unit => (-4/5 : ℂ))).1 hnone
    have hh := congrFun hz ()
    norm_num at hh

end Tests.MultivarNormGateAccuracy
