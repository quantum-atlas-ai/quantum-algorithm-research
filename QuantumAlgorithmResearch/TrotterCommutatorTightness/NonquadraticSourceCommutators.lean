import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticPolynomial
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Formal source commutators retain their epsilon and coupling monomials.
The matrix cores use the original register and actual bond endpoints. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNonquadraticResearch
open Matrix Polynomial Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open TrotterNearOppositeResearch
open TrotterConnectedIsingResearch (edgeLeft edgeRight Z)
open scoped Classical BigOperators Matrix.Norms.L2Operator

def sourceCoreAB {N : ℕ} (j : Fin N) : RegisterMatrix N :=
  pfComm (slot j axisX) ((1/2 : ℝ) • slot j axisY)

def sourceCoreOnsiteBond {N : ℕ} (j : Fin N) (e : Fin (N-1)) : RegisterMatrix N :=
  pfComm ((1/2 : ℝ) • slot j axisY) (bond 1 e)

theorem sourceCoreAB_norm {N : ℕ} (j : Fin N) : ‖sourceCoreAB j‖ ≤ 1 := by
  have hx : ‖slot j axisX‖ = (1 : ℝ) := by
    rw [TrotterOrderedBlockResearch.slot_norm]
    exact TrotterPauliResearch.pauli_generator_norms.2
  have hy : ‖slot j axisY‖ = (1 : ℝ) := by
    rw [TrotterOrderedBlockResearch.slot_norm]
    exact TrotterPauliResearch.pauli_generator_norms.1
  have h := TrotterBudgetConstantsResearch.comm_norm_le
    (slot j axisX) ((1/2 : ℝ) • slot j axisY)
  simpa only [sourceCoreAB, norm_smul, Real.norm_eq_abs, hx, hy,
    abs_of_pos (by norm_num : (0 : ℝ) < 1/2), mul_one,
    show (2 : ℝ)*(1/2)=1 by norm_num] using h

theorem sourceCoreOnsiteBond_norm {N : ℕ} (j : Fin N) (e : Fin (N-1)) :
    ‖sourceCoreOnsiteBond j e‖ ≤ 1 := by
  have hy : ‖slot j axisY‖ = (1 : ℝ) := by
    rw [TrotterOrderedBlockResearch.slot_norm]
    exact TrotterPauliResearch.pauli_generator_norms.1
  have hb : ‖bond 1 e‖ ≤ 1 := by simpa using bond_norm_le_abs (1 : ℝ) e
  have h := TrotterBudgetConstantsResearch.comm_norm_le
    ((1/2 : ℝ) • slot j axisY) (bond 1 e)
  have hh : ‖(1/2 : ℝ) • slot j axisY‖ = (1/2 : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, hy]
    norm_num
  exact h.trans (by rw [hh]; nlinarith)

theorem jointAB_source_commutator {N : ℕ} (j : Fin N) :
    jointA j * jointB j - jointB j * jointA j =
      Polynomial.C (Polynomial.monomial 1 (sourceCoreAB j)) := by
  simp only [jointA, jointB, sourceCoreAB, pfComm, map_add, add_mul, mul_add,
    Polynomial.C_mul_monomial, Polynomial.monomial_mul_C,
    Polynomial.monomial_mul_monomial, ← Polynomial.C_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [map_sub, ← Polynomial.smul_monomial, ← Polynomial.smul_C]
  norm_num
  simp only [← Polynomial.smul_C]
  module

private theorem onsite_mem_input {N : ℕ} (j : Fin N) (ε g : ℝ) :
    slot j (localA ε g) ∈ input N ε g := by
  apply List.mem_append_left
  change slot j (localA ε g) ∈
    (interleavedTags N (localA ε g) (localB ε g)).map (fun z => slot z.1 z.2)
  apply List.mem_map.mpr
  refine ⟨(j, localA ε g), ?_, rfl⟩
  exact List.mem_flatMap.mpr ⟨j, by simp, by simp⟩

private theorem bond_mem_input {N : ℕ} (e : Fin (N-1)) (ε g : ℝ) :
    bond g e ∈ input N ε g := by
  apply List.mem_append_right
  exact List.mem_ofFn.mpr ⟨e, rfl⟩

private theorem axisX_bond_commute {N : ℕ} (j : Fin N) (e : Fin (N-1)) :
    Commute (slot j axisX) (bond 1 e) := by
  have hlocal : localA 0 1 = axisX := by
    rw [localA_formula]
    norm_num [smul_smul]
  exact input_zero_epsilon_commute N 1 _ _
    (by simpa only [hlocal] using onsite_mem_input j 0 1)
    (bond_mem_input e 0 1)

theorem sourceCoreOnsiteBond_disjoint {N : ℕ} (j : Fin N) (e : Fin (N-1))
    (hleft : j ≠ edgeLeft e) (hright : j ≠ edgeRight e) :
    sourceCoreOnsiteBond j e = 0 := by
  have h := ((slot_commute j (edgeLeft e) hleft axisY Z).mul_right
    (slot_commute j (edgeRight e) hright axisY Z)).smul_right Complex.I
  have hh := h.smul_left (1/2 : ℝ)
  simpa only [sourceCoreOnsiteBond, pfComm, bond, one_smul] using
    sub_eq_zero.mpr hh.eq

theorem jointCC_source_commutator {N : ℕ} (e f : Fin (N-1)) :
    jointC e * jointC f - jointC f * jointC e = 0 := by
  have h := input_zero_epsilon_commute N 1 _ _
    (bond_mem_input e 0 1) (bond_mem_input f 0 1)
  simp only [jointC, Polynomial.monomial_mul_monomial, ← Polynomial.C_mul, h.eq]
  abel

theorem jointAC_source_commutator {N : ℕ} (j : Fin N) (e : Fin (N-1)) :
    jointA j * jointC e - jointC e * jointA j =
      Polynomial.monomial 1 (Polynomial.monomial 1 (sourceCoreOnsiteBond j e)) := by
  have h := (axisX_bond_commute j e).eq
  simp only [jointA, jointC, sourceCoreOnsiteBond, pfComm, map_add, add_mul, mul_add,
    Polynomial.C_mul_monomial, Polynomial.monomial_mul_C,
    Polynomial.monomial_mul_monomial, ← Polynomial.C_mul,
    Matrix.smul_mul, Matrix.mul_smul, h]
  simp only [map_sub, ← Polynomial.smul_monomial, ← Polynomial.smul_C]
  module

theorem jointBC_source_commutator {N : ℕ} (j : Fin N) (e : Fin (N-1)) :
    jointB j * jointC e - jointC e * jointB j =
      Polynomial.monomial 1 (Polynomial.monomial 1 (sourceCoreOnsiteBond j e)) := by
  have h := (axisX_bond_commute j e).eq
  simp only [jointB, jointC, sourceCoreOnsiteBond, pfComm, map_add, add_mul, mul_add,
    Polynomial.C_mul_monomial, Polynomial.monomial_mul_C,
    Polynomial.monomial_mul_monomial, ← Polynomial.C_mul,
    Matrix.smul_mul, Matrix.mul_smul, h]
  simp only [map_sub, ← Polynomial.smul_monomial, ← Polynomial.smul_C]
  module

theorem jointAA_source_commutator_disjoint {N : ℕ} (j k : Fin N) (hjk : j ≠ k) :
    jointA j * jointA k - jointA k * jointA j = 0 := by
  have hxx := (slot_commute j k hjk axisX axisX).eq
  have hxy := (slot_commute j k hjk axisX axisY).eq
  have hyx := (slot_commute j k hjk axisY axisX).eq
  have hyy := (slot_commute j k hjk axisY axisY).eq
  simp only [jointA, map_add, add_mul, mul_add,
    Polynomial.C_mul_monomial, Polynomial.monomial_mul_C,
    Polynomial.monomial_mul_monomial, ← Polynomial.C_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hxx, hxy, hyx, hyy]
  norm_num
  abel

theorem jointAB_source_commutator_disjoint {N : ℕ} (j k : Fin N) (hjk : j ≠ k) :
    jointA j * jointB k - jointB k * jointA j = 0 := by
  have hxx := (slot_commute j k hjk axisX axisX).eq
  have hxy := (slot_commute j k hjk axisX axisY).eq
  have hyx := (slot_commute j k hjk axisY axisX).eq
  have hyy := (slot_commute j k hjk axisY axisY).eq
  simp only [jointA, jointB, map_add, add_mul, mul_add,
    Polynomial.C_mul_monomial, Polynomial.monomial_mul_C,
    Polynomial.monomial_mul_monomial, ← Polynomial.C_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hxx, hxy, hyx, hyy]
  norm_num
  abel

theorem jointBB_source_commutator_disjoint {N : ℕ} (j k : Fin N) (hjk : j ≠ k) :
    jointB j * jointB k - jointB k * jointB j = 0 := by
  have hxx := (slot_commute j k hjk axisX axisX).eq
  have hxy := (slot_commute j k hjk axisX axisY).eq
  have hyx := (slot_commute j k hjk axisY axisX).eq
  have hyy := (slot_commute j k hjk axisY axisY).eq
  simp only [jointB, map_add, add_mul, mul_add,
    Polynomial.C_mul_monomial, Polynomial.monomial_mul_C,
    Polynomial.monomial_mul_monomial, ← Polynomial.C_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hxx, hxy, hyx, hyy]
  norm_num
  abel

theorem jointBA_source_commutator {N : ℕ} (j : Fin N) :
    jointB j * jointA j - jointA j * jointB j =
      -Polynomial.C (Polynomial.monomial 1 (sourceCoreAB j)) := by
  rw [← jointAB_source_commutator]
  abel

theorem jointCA_source_commutator {N : ℕ} (j : Fin N) (e : Fin (N-1)) :
    jointC e * jointA j - jointA j * jointC e =
      -Polynomial.monomial 1 (Polynomial.monomial 1 (sourceCoreOnsiteBond j e)) := by
  rw [← jointAC_source_commutator]
  abel

theorem jointCB_source_commutator {N : ℕ} (j : Fin N) (e : Fin (N-1)) :
    jointC e * jointB j - jointB j * jointC e =
      -Polynomial.monomial 1 (Polynomial.monomial 1 (sourceCoreOnsiteBond j e)) := by
  rw [← jointBC_source_commutator]
  abel

theorem jointBA_source_commutator_disjoint {N : ℕ} (j k : Fin N) (hjk : j ≠ k) :
    jointB j * jointA k - jointA k * jointB j = 0 := by
  have h := jointAB_source_commutator_disjoint k j (Ne.symm hjk)
  calc
    _ = -(jointA k * jointB j - jointB j * jointA k) := by abel
    _ = 0 := by rw [h]; abel

theorem jointAC_source_commutator_disjoint {N : ℕ} (j : Fin N) (e : Fin (N-1))
    (hleft : j ≠ edgeLeft e) (hright : j ≠ edgeRight e) :
    jointA j * jointC e - jointC e * jointA j = 0 := by
  rw [jointAC_source_commutator, sourceCoreOnsiteBond_disjoint j e hleft hright]
  simp

theorem jointBC_source_commutator_disjoint {N : ℕ} (j : Fin N) (e : Fin (N-1))
    (hleft : j ≠ edgeLeft e) (hright : j ≠ edgeRight e) :
    jointB j * jointC e - jointC e * jointB j = 0 := by
  rw [jointBC_source_commutator, sourceCoreOnsiteBond_disjoint j e hleft hright]
  simp

theorem jointCA_source_commutator_disjoint {N : ℕ} (j : Fin N) (e : Fin (N-1))
    (hleft : j ≠ edgeLeft e) (hright : j ≠ edgeRight e) :
    jointC e * jointA j - jointA j * jointC e = 0 := by
  rw [jointCA_source_commutator, sourceCoreOnsiteBond_disjoint j e hleft hright]
  simp only [map_zero]
  abel

theorem jointCB_source_commutator_disjoint {N : ℕ} (j : Fin N) (e : Fin (N-1))
    (hleft : j ≠ edgeLeft e) (hright : j ≠ edgeRight e) :
    jointC e * jointB j - jointB j * jointC e = 0 := by
  rw [jointCB_source_commutator, sourceCoreOnsiteBond_disjoint j e hleft hright]
  simp only [map_zero]
  abel

#print axioms sourceCoreAB
#print axioms sourceCoreOnsiteBond
#print axioms sourceCoreAB_norm
#print axioms sourceCoreOnsiteBond_norm
#print axioms jointAB_source_commutator
#print axioms sourceCoreOnsiteBond_disjoint
#print axioms jointCC_source_commutator
#print axioms jointAC_source_commutator
#print axioms jointBC_source_commutator
#print axioms jointAA_source_commutator_disjoint
#print axioms jointAB_source_commutator_disjoint
#print axioms jointBB_source_commutator_disjoint
#print axioms jointBA_source_commutator
#print axioms jointCA_source_commutator
#print axioms jointCB_source_commutator
#print axioms jointBA_source_commutator_disjoint
#print axioms jointAC_source_commutator_disjoint
#print axioms jointBC_source_commutator_disjoint
#print axioms jointCA_source_commutator_disjoint
#print axioms jointCB_source_commutator_disjoint
end TrotterNonquadraticResearch
