import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.NonquadraticJointMass
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticDiagonal
import QuantumAlgorithmResearch.TrotterCommutatorTightness.OrderedBudgetConstants
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Joint epsilon/coupling polynomials for the actual register input and
every original Suzuki position. No polynomial normed-ring instance is used. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNonquadraticResearch
open Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open TrotterNearOppositeResearch
open scoped Classical BigOperators Matrix.Norms.L2Operator

def jointA {N : ℕ} (j : Fin N) : Joint (RegisterMatrix N) :=
  Polynomial.C (Polynomial.C ((1/2 : ℝ) • slot j axisX) +
    Polynomial.monomial 1 ((1/2 : ℝ) • slot j axisY)) +
  Polynomial.monomial 1 (Polynomial.C ((1/2 : ℝ) • slot j axisX))

def jointB {N : ℕ} (j : Fin N) : Joint (RegisterMatrix N) :=
  Polynomial.C (Polynomial.C ((-1/2 : ℝ) • slot j axisX) +
    Polynomial.monomial 1 ((1/2 : ℝ) • slot j axisY)) +
  Polynomial.monomial 1 (Polynomial.C ((1/2 : ℝ) • slot j axisX))

def jointC {N : ℕ} (e : Fin (N-1)) : Joint (RegisterMatrix N) :=
  Polynomial.monomial 1 (Polynomial.C (bond 1 e))

def jointInput (N : ℕ) : List (Joint (RegisterMatrix N)) :=
  (List.finRange N).flatMap (fun j => [jointA j, jointB j]) ++ List.ofFn jointC

def jointSuzuki {N : ℕ} (hs : List (Joint (RegisterMatrix N))) :
    ℕ → List (Joint (RegisterMatrix N))
  | 0 => hs.map (fun p => (1/2 : ℝ) • p) ++
      hs.reverse.map (fun p => (1/2 : ℝ) • p)
  | k+1 =>
    let xs := jointSuzuki hs k
    let a := recursiveSuzukiScale k
    let outer := xs.map (fun p => a • p)
    let middle := xs.map (fun p => (1-4*a) • p)
    outer ++ outer ++ middle ++ outer ++ outer

@[simp] theorem jointA_eval {N : ℕ} (j : Fin N) (ε g : ℝ) :
    jointEval ε g (jointA j) = slot j (localA ε g) := by
  simp only [jointA, jointEval, AlgHom.comp_apply, map_add,
    jointAtCoupling_C, jointAtCoupling_monomial, pow_one, map_smul,
    polynomialEval_C, polynomialEval_monomial, localA, nearA_eq, slot_add, slot_smul]
  module

@[simp] theorem jointB_eval {N : ℕ} (j : Fin N) (ε g : ℝ) :
    jointEval ε g (jointB j) = slot j (localB ε g) := by
  have hneg : slot j (-axisX) = -slot j axisX := map_neg (slotHom j) axisX
  simp only [jointB, jointEval, AlgHom.comp_apply, map_add,
    jointAtCoupling_C, jointAtCoupling_monomial, pow_one, map_smul,
    polynomialEval_C, polynomialEval_monomial, localB, nearB_eq, slot_add, slot_smul, hneg]
  module

@[simp] theorem jointC_eval {N : ℕ} (e : Fin (N-1)) (ε g : ℝ) :
    jointEval ε g (jointC e) = bond g e := by
  simp only [jointC, jointEval, AlgHom.comp_apply, jointAtCoupling_monomial,
    pow_one, map_smul, polynomialEval_C, bond, one_smul]

theorem jointInput_eval (N : ℕ) (ε g : ℝ) :
    (jointInput N).map (jointEval ε g) = input N ε g := by
  simp only [jointInput, input, interleaved, interleavedTags, liftTags,
    List.map_append, List.map_flatMap, List.map_cons, List.map_nil,
    List.map_ofFn, Function.comp_def, jointA_eval, jointB_eval, jointC_eval]

theorem jointSuzuki_eval {N : ℕ} (hs : List (Joint (RegisterMatrix N)))
    (k : ℕ) (ε g : ℝ) :
    (jointSuzuki hs k).map (jointEval ε g) =
      recursiveSuzukiGenerators (hs.map (jointEval ε g)) k := by
  induction k with
  | zero =>
    simp only [jointSuzuki, recursiveSuzukiGenerators, List.map_append,
      List.map_map, List.map_reverse, Function.comp_def, map_smul]
  | succ k ih =>
    simp only [jointSuzuki, recursiveSuzukiGenerators, List.map_append, List.map_map]
    have hscale (a : ℝ) :
        (jointSuzuki hs k).map (fun p => jointEval ε g (a • p)) =
          (recursiveSuzukiGenerators (hs.map (jointEval ε g)) k).map (fun X => a • X) := by
      rw [← ih, List.map_map]
      simp only [Function.comp_def, map_smul]
    simp only [Function.comp_def, hscale]

theorem original_joint_stages (N k : ℕ) (ε g : ℝ) :
    (jointSuzuki (jointInput N) k).map (jointEval ε g) =
      recursiveSuzukiGenerators (input N ε g) k := by
  rw [jointSuzuki_eval, jointInput_eval]

theorem jointA_mass {N : ℕ} (j : Fin N) : jointMass (jointA j) ≤ 3/2 := by
  have hX : ‖slot j axisX‖ = (1 : ℝ) := by
    rw [TrotterOrderedBlockResearch.slot_norm]
    exact TrotterPauliResearch.pauli_generator_norms.2
  have hY : ‖slot j axisY‖ = (1 : ℝ) := by
    rw [TrotterOrderedBlockResearch.slot_norm]
    exact TrotterPauliResearch.pauli_generator_norms.1
  have h := jointMass_add
    (Polynomial.C (Polynomial.C ((1/2 : ℝ) • slot j axisX) +
      Polynomial.monomial 1 ((1/2 : ℝ) • slot j axisY)))
    (Polynomial.monomial 1 (Polynomial.C ((1/2 : ℝ) • slot j axisX)))
  have hinner := polynomialMass_add (Polynomial.C ((1/2 : ℝ) • slot j axisX))
    (Polynomial.monomial 1 ((1/2 : ℝ) • slot j axisY))
  simp only [jointMass_C, jointMass_monomial, polynomialMass_C,
    polynomialMass_monomial, norm_smul, Real.norm_eq_abs, hX, hY, mul_one] at h hinner
  change jointMass (jointA j) ≤ 3/2
  change jointMass (jointA j) ≤ _ at h
  norm_num at h hinner ⊢
  linarith

theorem jointB_mass {N : ℕ} (j : Fin N) : jointMass (jointB j) ≤ 3/2 := by
  have hX : ‖slot j axisX‖ = (1 : ℝ) := by
    rw [TrotterOrderedBlockResearch.slot_norm]
    exact TrotterPauliResearch.pauli_generator_norms.2
  have hY : ‖slot j axisY‖ = (1 : ℝ) := by
    rw [TrotterOrderedBlockResearch.slot_norm]
    exact TrotterPauliResearch.pauli_generator_norms.1
  have h := jointMass_add
    (Polynomial.C (Polynomial.C ((-1/2 : ℝ) • slot j axisX) +
      Polynomial.monomial 1 ((1/2 : ℝ) • slot j axisY)))
    (Polynomial.monomial 1 (Polynomial.C ((1/2 : ℝ) • slot j axisX)))
  have hinner := polynomialMass_add (Polynomial.C ((-1/2 : ℝ) • slot j axisX))
    (Polynomial.monomial 1 ((1/2 : ℝ) • slot j axisY))
  simp only [jointMass_C, jointMass_monomial, polynomialMass_C,
    polynomialMass_monomial, norm_smul, Real.norm_eq_abs, hX, hY, mul_one] at h hinner
  change jointMass (jointB j) ≤ _ at h
  norm_num at h hinner ⊢
  linarith

theorem jointC_mass {N : ℕ} (e : Fin (N-1)) : jointMass (jointC e) ≤ 1 := by
  simp only [jointC, jointMass_monomial, polynomialMass_C]
  simpa using bond_norm_le_abs (1 : ℝ) e

private theorem original_joint_zero_member {N : ℕ} (k : ℕ) (g : ℝ)
    (p : Joint (RegisterMatrix N)) (hp : p ∈ jointSuzuki (jointInput N) k) :
    jointEval 0 g p ∈ recursiveSuzukiGenerators (input N 0 g) k := by
  rw [← original_joint_stages N k 0 g]
  exact List.mem_map.mpr ⟨p, hp, rfl⟩

theorem original_joint_commutator_constant {N : ℕ} (k : ℕ) (g : ℝ)
    (p q : Joint (RegisterMatrix N))
    (hp : p ∈ jointSuzuki (jointInput N) k) (hq : q ∈ jointSuzuki (jointInput N) k) :
    (jointAtCoupling g (p*q-q*p)).coeff 0 = 0 := by
  have hc := stage_zero_epsilon_commute N k g
    (jointEval 0 g p) (jointEval 0 g q)
    (original_joint_zero_member k g p hp) (original_joint_zero_member k g q hq)
  have he : jointEval 0 g (p*q-q*p) = 0 := by
    rw [map_sub, map_mul, map_mul, hc.eq, sub_self]
  simpa only [jointEval, AlgHom.comp_apply, polynomialEval_zero] using he

/-- The epsilon factor is proved for every pair of actual signed stages;
the zero-constant premise is derived from the physical source, not assumed. -/
theorem original_joint_stage_commutator_bound {N : ℕ} (k : ℕ) (ε g : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) (p q : Joint (RegisterMatrix N))
    (hp : p ∈ jointSuzuki (jointInput N) k) (hq : q ∈ jointSuzuki (jointInput N) k) :
    ‖pfComm (jointEval ε g p) (jointEval ε g q)‖ ≤
      |ε| * (2 * jointMass p * jointMass q) := by
  have he : jointEval ε g (p*q-q*p) = pfComm (jointEval ε g p) (jointEval ε g q) := by
    simp only [map_sub, map_mul, pfComm]
  rw [← he]
  exact (jointEval_epsilon_bound (p*q-q*p) ε g hε hg
    (original_joint_commutator_constant k g p q hp hq)).trans
      (mul_le_mul_of_nonneg_left (jointMass_comm p q) (abs_nonneg ε))

/-- Coupling perturbations of an actual stage commutator retain both
parameters. The zero-epsilon identities are derived at g and at zero. -/
theorem original_joint_commutator_coupling_bound {N : ℕ} (k : ℕ) (ε g : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) (p q : Joint (RegisterMatrix N))
    (hp : p ∈ jointSuzuki (jointInput N) k) (hq : q ∈ jointSuzuki (jointInput N) k) :
    ‖pfComm (jointEval ε g p) (jointEval ε g q) -
        pfComm (jointEval ε 0 p) (jointEval ε 0 q)‖ ≤
      |ε*g| * (2 * jointMass p * jointMass q) := by
  let r := p*q-q*p
  let D := jointAtCoupling g r - jointAtCoupling 0 r
  have hz : D.coeff 0 = 0 := by
    simp only [D, r, Polynomial.coeff_sub,
      original_joint_commutator_constant k g p q hp hq,
      original_joint_commutator_constant k 0 p q hp hq, sub_self]
  have h := polynomialEval_order_bound D 1 ε hε (by
    intro n hn
    have he : n=0 := by omega
    subst n
    exact hz)
  simp only [pow_one] at h
  have hd := jointAtCoupling_difference_mass_le r g hg
  have he : polynomialEval ε D =
      pfComm (jointEval ε g p) (jointEval ε g q) -
        pfComm (jointEval ε 0 p) (jointEval ε 0 q) := by
    simp only [D, r, map_sub, map_mul, jointEval, AlgHom.comp_apply, pfComm]
  rw [← he]
  calc
    _ ≤ |ε| * (|g| * jointMass r) :=
      h.trans (mul_le_mul_of_nonneg_left hd (abs_nonneg ε))
    _ ≤ |ε| * (|g| * (2 * jointMass p * jointMass q)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (jointMass_comm p q) (abs_nonneg g)) (abs_nonneg ε)
    _ = _ := by rw [abs_mul]; ring

def jointMassProduct {N : ℕ} (ps : List (Joint (RegisterMatrix N))) : ℝ :=
  (ps.map jointMass).prod

private theorem jointMassProduct_nonneg {N : ℕ} (ps : List (Joint (RegisterMatrix N))) :
    0 ≤ jointMassProduct ps := by
  unfold jointMassProduct
  exact List.prod_nonneg (by
    intro a ha
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
    exact jointMass_nonneg p)

private theorem joint_eval_norm_le_mass {N : ℕ} (p : Joint (RegisterMatrix N))
    (ε g : ℝ) (hε : |ε| ≤ 1) (hg : |g| ≤ 1) :
    ‖jointEval ε g p‖ ≤ jointMass p := by
  have h := polynomialEval_order_bound (jointAtCoupling g p) 0 ε hε
    (by intro n hn; omega)
  simp only [pow_zero, one_mul] at h
  simpa only [jointEval, AlgHom.comp_apply] using
    h.trans (jointAtCoupling_mass_le p g hg)

private theorem joint_fold_bound {N : ℕ} (ps : List (Joint (RegisterMatrix N)))
    (B : RegisterMatrix N) (ε g : ℝ) (hε : |ε| ≤ 1) (hg : |g| ≤ 1) :
    ‖(ps.map (jointEval ε g)).foldl (fun D X => pfComm X D) B‖ ≤
      (2 : ℝ)^ps.length * jointMassProduct ps * ‖B‖ := by
  induction ps generalizing B with
  | nil => simp [jointMassProduct]
  | cons p ps ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hc : ‖pfComm (jointEval ε g p) B‖ ≤ 2*jointMass p*‖B‖ :=
      (TrotterBudgetConstantsResearch.comm_norm_le _ _).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (joint_eval_norm_le_mass p ε g hε hg)
            (by norm_num)) (norm_nonneg B))
    calc
      _ ≤ (2 : ℝ)^ps.length * jointMassProduct ps * ‖pfComm (jointEval ε g p) B‖ := ih _
      _ ≤ (2 : ℝ)^ps.length * jointMassProduct ps * (2*jointMass p*‖B‖) :=
        mul_le_mul_of_nonneg_left hc
          (mul_nonneg (by positivity) (jointMassProduct_nonneg ps))
      _ = _ := by
        simp only [List.length_cons, jointMassProduct, List.map_cons, List.prod_cons, pow_succ]
        ring

/-- Epsilon-sensitive nested bounds on the actual signed stage positions.
No sum over roots or spatial support count is hidden in this statement. -/
theorem original_joint_nested_bound {N : ℕ} (k : ℕ) (ε g : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) (ps : List (Joint (RegisterMatrix N)))
    (hp : ∀ p ∈ ps, p ∈ jointSuzuki (jointInput N) k) (m : ℕ) (hm : ps.length=m+2) :
    ‖pfNestedCommList (ps.map (jointEval ε g))‖ ≤
      |ε| * (2 : ℝ)^(m+1) * jointMassProduct ps := by
  cases ps with
  | nil => simp at hm
  | cons p ps =>
    cases ps with
    | nil => simp at hm
    | cons q ps =>
      have hlen : ps.length=m := by simp only [List.length_cons] at hm; omega
      simp only [List.map_cons, pfNestedCommList, List.foldl_cons]
      calc
        _ ≤ (2 : ℝ)^ps.length * jointMassProduct ps *
            ‖pfComm (jointEval ε g q) (jointEval ε g p)‖ := joint_fold_bound ps _ ε g hε hg
        _ ≤ (2 : ℝ)^ps.length * jointMassProduct ps *
            (|ε| * (2*jointMass q*jointMass p)) :=
          mul_le_mul_of_nonneg_left
            (original_joint_stage_commutator_bound k ε g hε hg q p
              (hp q (by simp)) (hp p (by simp)))
            (mul_nonneg (by positivity) (jointMassProduct_nonneg ps))
        _ = _ := by
          simp only [hlen, jointMassProduct, List.map_cons, List.prod_cons, pow_succ]
          ring

#print axioms jointA_eval
#print axioms jointB_eval
#print axioms jointC_eval
#print axioms jointInput_eval
#print axioms jointSuzuki_eval
#print axioms original_joint_stages
#print axioms jointA_mass
#print axioms jointB_mass
#print axioms jointC_mass
#print axioms original_joint_commutator_constant
#print axioms original_joint_stage_commutator_bound
#print axioms original_joint_commutator_coupling_bound
#print axioms original_joint_nested_bound
end TrotterNonquadraticResearch
