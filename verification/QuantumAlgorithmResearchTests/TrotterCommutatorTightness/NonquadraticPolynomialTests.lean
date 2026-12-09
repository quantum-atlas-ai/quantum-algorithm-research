import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticPolynomial
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Literal coefficient positions and actual signed-stage consumers for the
joint parameters. The nonzero commutator example rules out a vacuous
epsilon factor obtained by replacing the entire input by zero. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNonquadraticPolynomialTests
open Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open TrotterNonquadraticResearch
open TrotterConnectedIsingResearch (edgeLeft edgeRight)
open scoped Classical BigOperators Matrix.Norms.L2Operator

private abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Spin (N : ℕ) := Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ
private def physicalZ : Qubit := !![1,0;0,-1]
private def physicalIZ : Qubit := !![Complex.I,0;0,-Complex.I]
private def physicalIX : Qubit := !![0,Complex.I;Complex.I,0]

private def A (ε g : ℝ) : Qubit :=
  (1/2 : ℝ) • ((1+g) • physicalIZ + ε • physicalIX)

private def B (ε g : ℝ) : Qubit :=
  (1/2 : ℝ) • ((g-1) • physicalIZ + ε • physicalIX)

private def physicalSource (N : ℕ) (ε g : ℝ) : List (Spin N) :=
  interleaved N (A ε g) (B ε g) ++
    List.ofFn (fun e : Fin (N-1) =>
      g • (Complex.I • (slot (edgeLeft e) physicalZ * slot (edgeRight e) physicalZ)))

private theorem axisX_literal : TrotterNearOppositeResearch.axisX = physicalIZ := rfl
private theorem axisY_literal : TrotterNearOppositeResearch.axisY = physicalIX := rfl

private theorem A_literal (ε g : ℝ) : localA ε g = A ε g := by
  rw [localA_formula]
  rfl

private theorem B_literal (ε g : ℝ) : localB ε g = B ε g := by
  rw [localB_formula]
  rfl

private theorem input_literal (N : ℕ) (ε g : ℝ) :
    input N ε g = physicalSource N ε g := by
  simp only [input, physicalSource, A_literal, B_literal]
  rfl

/-- Inner degree one is the transverse iX perturbation. -/
theorem jointA_epsilon_coefficient {N : ℕ} (j : Fin N) :
    ((jointA j).coeff 0).coeff 1 = (1/2 : ℝ) • slot j physicalIX := by
  simp [jointA, axisY_literal]

/-- Outer degree one is the longitudinal iZ perturbation. -/
theorem jointA_coupling_coefficient {N : ℕ} (j : Fin N) :
    ((jointA j).coeff 1).coeff 0 = (1/2 : ℝ) • slot j physicalIZ := by
  simp [jointA, axisX_literal]

theorem jointA_mixed_coefficient_zero {N : ℕ} (j : Fin N) :
    ((jointA j).coeff 1).coeff 1 = (0 : Spin N) := by
  simp [jointA]

theorem jointB_signed_coefficients {N : ℕ} (j : Fin N) :
    ((jointB j).coeff 0).coeff 0 = (-1/2 : ℝ) • slot j physicalIZ ∧
      ((jointB j).coeff 0).coeff 1 = (1/2 : ℝ) • slot j physicalIX ∧
      ((jointB j).coeff 1).coeff 0 = (1/2 : ℝ) • slot j physicalIZ ∧
      ((jointB j).coeff 1).coeff 1 = (0 : Spin N) := by
  simp [jointB, axisX_literal, axisY_literal]

/-- The bond has one coupling power and no transverse power. -/
theorem jointC_parameter_coefficients {N : ℕ} (e : Fin (N-1)) :
    ((jointC e).coeff 0).coeff 0 = (0 : Spin N) ∧
      ((jointC e).coeff 1).coeff 1 = (0 : Spin N) ∧
      ((jointC e).coeff 1).coeff 0 = bond 1 e := by
  simp [jointC]

theorem literal_joint_source (N : ℕ) (ε g : ℝ) :
    (jointInput N).map (jointEval ε g) = physicalSource N ε g := by
  rw [jointInput_eval, input_literal]

/-- The correspondence preserves the exact original stage list at every
level, rather than only an exponential product. -/
theorem literal_joint_stages (N k : ℕ) (ε g : ℝ) :
    (jointSuzuki (jointInput N) k).map (jointEval ε g) =
      recursiveSuzukiGenerators (physicalSource N ε g) k := by
  rw [original_joint_stages, input_literal]

theorem actual_joint_letter_mass_bounds {N : ℕ} (j : Fin N) (e : Fin (N-1)) :
    jointMass (jointA j) ≤ 3/2 ∧ jointMass (jointB j) ≤ 3/2 ∧
      jointMass (jointC e) ≤ 1 :=
  ⟨jointA_mass j, jointB_mass j, jointC_mass e⟩

/-- No commutation premise is supplied: the original zero-epsilon input
and every signed stage provide the vanishing constant coefficient. -/
theorem actual_stage_commutator_constant_zero {N : ℕ} (k : ℕ) (g : ℝ)
    (p q : Joint (Spin N))
    (hp : p ∈ jointSuzuki (jointInput N) k) (hq : q ∈ jointSuzuki (jointInput N) k) :
    (jointAtCoupling g (p*q-q*p)).coeff 0 = 0 :=
  original_joint_commutator_constant k g p q hp hq

theorem actual_stage_epsilon_commutator_bound {N : ℕ} (k : ℕ) (ε g : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) (p q : Joint (Spin N))
    (hp : p ∈ jointSuzuki (jointInput N) k) (hq : q ∈ jointSuzuki (jointInput N) k) :
    ‖pfComm (jointEval ε g p) (jointEval ε g q)‖ ≤
      |ε| * (2 * jointMass p * jointMass q) :=
  original_joint_stage_commutator_bound k ε g hε hg p q hp hq

private def halfA : Joint (Spin 1) := (1/2 : ℝ) • jointA (0 : Fin 1)
private def halfB : Joint (Spin 1) := (1/2 : ℝ) • jointB (0 : Fin 1)
private def row0 : Fin 1 → Fin 2 := fun _ => 0
private def col1 : Fin 1 → Fin 2 := fun _ => 1

theorem actual_half_stage_members :
    halfA ∈ jointSuzuki (jointInput 1) 0 ∧ halfB ∈ jointSuzuki (jointInput 1) 0 := by
  simp [halfA, halfB, jointSuzuki, jointInput, List.finRange, List.ofFn_succ]

private theorem one_site_slot_entry (M : Qubit) :
    slot (0 : Fin 1) M row0 col1 = M 0 1 := by
  unfold slot
  simp [Qatlib.Concepts.TensorRegisters.RegisterModel.productMatrix, row0, col1]

private theorem literal_half_commutator_entry :
    pfComm ((1/2 : ℝ) • A (1/2) (1/2))
      ((1/2 : ℝ) • B (1/2) (1/2)) 0 1 = (-1/8 : ℂ) := by
  apply Complex.ext <;>
    norm_num [pfComm, A, B, physicalIZ, physicalIX, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
      Complex.mul_re, Complex.mul_im]

/-- This actual nonzero stage commutator excludes the false explanation
that every evaluated input vanished before extracting epsilon. -/
theorem actual_nonzero_half_stage_entry :
    pfComm (jointEval (1/2) (1/2) halfA) (jointEval (1/2) (1/2) halfB)
      row0 col1 = (-1/8 : ℂ) := by
  rw [halfA, halfB, map_smul, map_smul, jointA_eval, jointB_eval,
    ← slot_smul, ← slot_smul, ← TrotterOrderedBlockResearch.slot_comm,
    one_site_slot_entry, A_literal, B_literal]
  exact literal_half_commutator_entry

theorem actual_half_stages_not_commuting :
    pfComm (jointEval (1/2) (1/2) halfA) (jointEval (1/2) (1/2) halfB) ≠ 0 := by
  intro hz
  have he := actual_nonzero_half_stage_entry
  rw [hz] at he
  norm_num at he

theorem actual_half_stage_epsilon_bound :
    ‖pfComm (jointEval (1/2) (1/2) halfA) (jointEval (1/2) (1/2) halfB)‖ ≤
      (1/2 : ℝ) * (2 * jointMass halfA * jointMass halfB) := by
  simpa using! original_joint_stage_commutator_bound 0 (1/2) (1/2)
    (by norm_num) (by norm_num) halfA halfB
    actual_half_stage_members.1 actual_half_stage_members.2

#print axioms jointA_epsilon_coefficient
#print axioms jointA_coupling_coefficient
#print axioms jointA_mixed_coefficient_zero
#print axioms jointB_signed_coefficients
#print axioms jointC_parameter_coefficients
#print axioms literal_joint_source
#print axioms literal_joint_stages
#print axioms actual_joint_letter_mass_bounds
#print axioms actual_stage_commutator_constant_zero
#print axioms actual_stage_epsilon_commutator_bound
#print axioms actual_half_stage_members
#print axioms actual_nonzero_half_stage_entry
#print axioms actual_half_stages_not_commuting
#print axioms actual_half_stage_epsilon_bound
end TrotterNonquadraticPolynomialTests
