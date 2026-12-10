import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingMajorana
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositeConsumer
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.NearOppositePolynomialWord
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! The actual longitudinal-field A/B/C chain on the full spin register.
Zero bonds remain source positions and are charged in the original word.
This module does not assert the new chain's matching error lower bound. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNonquadraticResearch
open Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization TrotterNearOppositeResearch
open TrotterIntegralResearch
open TrotterConnectedIsingResearch (edgeLeft edgeRight Z)
open scoped Classical BigOperators Matrix.Norms.L2Operator

def localA (ε g : ℝ) : Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization.LocalMatrix := nearA ε + (g/2) • axisX
def localB (ε g : ℝ) : Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization.LocalMatrix := nearB ε + (g/2) • axisX

def bond {N : ℕ} (g : ℝ) (e : Fin (N-1)) : RegisterMatrix N :=
  g • (Complex.I • (slot (edgeLeft e) Z * slot (edgeRight e) Z))

def input (N : ℕ) (ε g : ℝ) : List (RegisterMatrix N) :=
  interleaved N (localA ε g) (localB ε g) ++ List.ofFn (bond g)

def hamiltonian (N : ℕ) (ε g : ℝ) : RegisterMatrix N :=
  (∑ j : Fin N, slot j (g • axisX + ε • axisY)) +
    ∑ e : Fin (N-1), bond g e

def budget (N k : ℕ) (ε g : ℝ) : ℝ :=
  orderedPrefixBudget (recursiveSuzukiGenerators (input N ε g) k) (2*(k+1))

theorem localA_formula (ε g : ℝ) :
    localA ε g = (1/2 : ℝ) • ((1+g) • axisX + ε • axisY) := by
  rw [localA, nearA_eq]
  module

theorem localB_formula (ε g : ℝ) :
    localB ε g = (1/2 : ℝ) • ((g-1) • axisX + ε • axisY) := by
  rw [localB, nearB_eq]
  module

theorem local_sum (ε g : ℝ) : localA ε g + localB ε g = g • axisX + ε • axisY := by
  rw [localA_formula, localB_formula]
  module

theorem local_antiHermitian (ε g : ℝ) :
    (localA ε g)ᴴ = -localA ε g ∧ (localB ε g)ᴴ = -localB ε g := by
  have hX : star axisX = -axisX :=
    TrotterOrderedBlockResearch.pauli_antiHermitian _ (by simp [axisX])
  have hA : star (nearA ε) = -nearA ε := (near_antiHermitian ε).1
  have hB : star (nearB ε) = -nearB ε := (near_antiHermitian ε).2
  constructor
  · change star (localA ε g) = -localA ε g
    simp only [localA, star_add, star_smul, star_trivial, hA, hX, smul_neg, neg_add]
  · change star (localB ε g) = -localB ε g
    simp only [localB, star_add, star_smul, star_trivial, hB, hX, smul_neg, neg_add]

private theorem physicalZ_star : star Z = Z := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> norm_num [Z]

private theorem physicalZ_norm : ‖Z‖ = (1 : ℝ) := by
  have he : Z = (-Complex.I) • axisX := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;>
      norm_num [Z, axisX, TrotterPauliResearch.iZ, Matrix.smul_apply]
  rw [he, norm_smul, norm_neg, Complex.norm_I, one_mul]
  exact TrotterPauliResearch.pauli_generator_norms.2

theorem bond_antiHermitian {N : ℕ} (g : ℝ) (e : Fin (N-1)) :
    (bond g e)ᴴ = -bond g e := by
  have hne : edgeLeft e ≠ edgeRight e := by
    intro h
    have hv := congrArg Fin.val h
    simp only [edgeLeft, edgeRight] at hv
    omega
  have hs (j : Fin N) : star (slot j Z) = slot j Z := by
    rw [← TrotterOrderedBlockResearch.slot_star, physicalZ_star]
  have hc := slot_commute (edgeLeft e) (edgeRight e) hne Z Z
  change star (bond g e) = -bond g e
  simp only [bond, star_smul, star_trivial, star_mul, hs, Complex.star_def,
    Complex.conj_I, neg_smul, smul_neg]
  rw [← hc.eq]

private theorem half_axes_norm (a b : ℝ) :
    ‖(1/2 : ℝ) • (a • axisX + b • axisY)‖ ≤ (|a|+|b|)/2 := by
  rw [norm_smul, Real.norm_eq_abs]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  calc
    _ ≤ (1/2 : ℝ) * (‖a • axisX‖ + ‖b • axisY‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = _ := by
      simp only [norm_smul, Real.norm_eq_abs, axisX, axisY,
        TrotterPauliResearch.pauli_generator_norms.1,
        TrotterPauliResearch.pauli_generator_norms.2, mul_one]
      ring

theorem local_norm_le_one (ε g : ℝ) (hε : |ε| ≤ 1/2) (hg : |g| ≤ 1/2) :
    ‖localA ε g‖ ≤ 1 ∧ ‖localB ε g‖ ≤ 1 := by
  have hA := half_axes_norm (1+g) ε
  have hB := half_axes_norm (g-1) ε
  rw [← localA_formula] at hA
  rw [← localB_formula] at hB
  have ha : |1+g| ≤ 1+|g| := by
    simpa only [Real.norm_eq_abs, abs_one] using! norm_add_le (1 : ℝ) g
  have hb : |g-1| ≤ |g|+1 := by simpa using! abs_sub g (1 : ℝ)
  constructor <;> linarith

theorem bond_norm_le_abs {N : ℕ} (g : ℝ) (e : Fin (N-1)) : ‖bond g e‖ ≤ |g| := by
  rw [bond, norm_smul, Real.norm_eq_abs, norm_smul, Complex.norm_I, one_mul]
  have hn : ‖slot (edgeLeft e) Z * slot (edgeRight e) Z‖ ≤ 1 := by
    have h := norm_mul_le (slot (edgeLeft e) Z) (slot (edgeRight e) Z)
    simpa only [TrotterOrderedBlockResearch.slot_norm, physicalZ_norm, one_mul] using! h
  exact (mul_le_mul_of_nonneg_left hn (abs_nonneg g)).trans_eq (mul_one _)

theorem input_sum (N : ℕ) (ε g : ℝ) : (input N ε g).sum = hamiltonian N ε g := by
  simp only [input, List.sum_append, interleaved_sum, local_sum, List.sum_ofFn, hamiltonian]

theorem input_length (N : ℕ) (ε g : ℝ) : (input N ε g).length = 3*N-1 := by
  simp only [input, List.length_append, interleaved_length, List.length_ofFn]
  omega

theorem input_antiHermitian (N : ℕ) (ε g : ℝ) :
    ∀ X ∈ input N ε g, Xᴴ = -X := by
  intro X hX
  rcases List.mem_append.mp hX with h | h
  · exact TrotterOrderedBlockResearch.interleaved_antiHermitian N _ _
      (local_antiHermitian ε g).1 (local_antiHermitian ε g).2 X h
  · obtain ⟨e, rfl⟩ := List.mem_ofFn.mp h
    exact bond_antiHermitian g e

theorem input_norm_le_one (N : ℕ) (ε g : ℝ) (hε : |ε| ≤ 1/2) (hg : |g| ≤ 1/2) :
    ∀ X ∈ input N ε g, ‖X‖ ≤ 1 := by
  intro X hX
  rcases List.mem_append.mp hX with h | h
  · change X ∈ (interleavedTags N (localA ε g) (localB ε g)).map
      (fun z => slot z.1 z.2) at h
    obtain ⟨⟨j,C⟩, hC, rfl⟩ := List.mem_map.mp h
    change (j,C) ∈ (List.finRange N).flatMap
      (fun i => [(i,localA ε g),(i,localB ε g)]) at hC
    obtain ⟨i, _, hp⟩ := List.mem_flatMap.mp hC
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
    rw [TrotterOrderedBlockResearch.slot_norm]
    rcases hp with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact (local_norm_le_one ε g hε hg).1
    · exact (local_norm_le_one ε g hε hg).2
  · obtain ⟨e, rfl⟩ := List.mem_ofFn.mp h
    exact (bond_norm_le_abs g e).trans (hg.trans (by norm_num))

theorem input_zero_coupling (N : ℕ) (ε : ℝ) :
    input N ε 0 = nearInput N ε ++ List.replicate (N-1) 0 := by
  have hb : bond (N:=N) 0 = fun _ => (0 : RegisterMatrix N) := by
    funext e
    simp [bond]
  simp only [input, localA, localB, zero_div, zero_smul, add_zero, nearInput,
    hb, List.ofFn_const]

private theorem padded_stage_product {I : Type} [Fintype I] [DecidableEq I]
    {M : Type} [Monoid M] (E : ℝ → Matrix I I ℂ → M)
    (hzero : ∀ a, E a 0 = 1)
    (hscale : ∀ a b X, E a (b • X) = E (a*b) X)
    (xs : List (Matrix I I ℂ)) (m k : ℕ) (a : ℝ) :
    ((recursiveSuzukiGenerators (xs ++ List.replicate m 0) k).map (E a)).prod =
      ((recursiveSuzukiGenerators xs k).map (E a)).prod := by
  induction k generalizing a with
  | zero =>
    simp [recursiveSuzukiGenerators, List.reverse_append, List.map_map,
      Function.comp_def, hscale, hzero]
  | succ k ih =>
    simp only [recursiveSuzukiGenerators, List.map_append, List.prod_append,
      List.map_map, Function.comp_def, hscale]
    simp only [ih]

/-- Zero bond exponentials disappear from the product, while the actual
source and exponential lists retain every one of their charged positions. -/
theorem zero_coupling_product (N k r : ℕ) (ε t : ℝ) :
    (recursiveSuzukiWord (input N ε 0) k t r).prod =
      (recursiveSuzukiWord (nearInput N ε) k t r).prod := by
  rw [input_zero_coupling]
  simp only [recursiveSuzukiWord, pf_segment_word_prod]
  congr 1
  exact padded_stage_product (fun a X => NormedSpace.exp (a • X))
    (by intro a; simp) (by intro a b X; simp only [smul_smul])
    (nearInput N ε) (N-1) k (t/r)

private theorem coefficientExp_zero {R : Type} [Ring R] [Algebra ℝ R] (a : ℝ) :
    TrotterConnectedIsingResearch.coefficientExp (0 : R) a = 1 := by
  apply PowerSeries.ext
  intro n
  cases n <;> simp [TrotterConnectedIsingResearch.coefficientExp_coeff]

/-- Exact identity of the full normalized coefficient series, rather than
an inference from finitely many numerical derivatives. -/
theorem zero_coupling_coefficientWord (N k : ℕ) (ε : ℝ) :
    TrotterConnectedIsingResearch.coefficientWord
        (recursiveSuzukiGenerators (input N ε 0) k) =
      TrotterConnectedIsingResearch.coefficientWord
        (recursiveSuzukiGenerators (nearInput N ε) k) := by
  rw [input_zero_coupling]
  exact padded_stage_product
    (fun a X => TrotterConnectedIsingResearch.coefficientExp X a)
    coefficientExp_zero
    (by intro a b X; exact TrotterConnectedIsingResearch.coefficientExp_smul X b a)
    (nearInput N ε) (N-1) k 1

private theorem coefficientWord_actual {I : Type} [Fintype I] [DecidableEq I]
    (xs : List (Matrix I I ℂ)) (n : ℕ) :
    PowerSeries.coeff n (TrotterConnectedIsingResearch.coefficientWord xs) =
      suzukiSeries xs n := by
  simpa using! coefficientWord_matrix_map (AlgHom.id ℝ (Matrix I I ℂ)) xs n

theorem zero_coupling_suzukiSeries (N k n : ℕ) (ε : ℝ) :
    suzukiSeries (recursiveSuzukiGenerators (input N ε 0) k) n =
      suzukiSeries (recursiveSuzukiGenerators (nearInput N ε) k) n := by
  rw [← coefficientWord_actual, ← coefficientWord_actual, zero_coupling_coefficientWord]

private theorem ordered_execution_dictionary {I : Type} [Fintype I] [DecidableEq I]
    (hs : List (Matrix I I ℂ)) (k r : ℕ) (t : ℝ)
    (hhs : ∀ X ∈ hs, Xᴴ = -X) (hr : 0 < r) :
    let w := recursiveSuzukiWord hs k t r
    w.prod ∈ Matrix.unitaryGroup I ℂ ∧ w.length = r*(2*hs.length*5^k) ∧
      ‖w.prod-NormedSpace.exp (t • hs.sum)‖ ≤
        orderedPrefixBudget (recursiveSuzukiGenerators hs k) (2*(k+1)) *
          |t|^(2*(k+1)+1) / (((2*(k+1)+1 : ℕ) : ℝ)*(r : ℝ)^(2*(k+1))) := by
  have h := recursive_suzuki_ordered_simulation_and_cost hs k r t hhs hr
  have hd : (fun a b : I => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq I) := Subsingleton.elim _ _
  rw [hd] at h
  exact h

/-- Original coupled input, full spin matrix, uncompressed visits and the
unchanged ordered budget. No unproved analytic envelope is assumed. -/
theorem original_execution (N k r : ℕ) (ε g t : ℝ) (hr : 0 < r) :
    let w := recursiveSuzukiWord (input N ε g) k t r
    w.prod ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ ∧
      w.length = r*(2*(3*N-1)*5^k) ∧
      ‖w.prod-NormedSpace.exp (t • hamiltonian N ε g)‖ ≤
        budget N k ε g * |t|^(2*k+3) / ((2*k+3 : ℝ)*(r : ℝ)^(2*(k+1))) := by
  obtain ⟨hu,hl,he⟩ := ordered_execution_dictionary (input N ε g) k r t
    (input_antiHermitian N ε g) hr
  refine ⟨hu,?_,?_⟩
  · simpa only [input_length] using! hl
  · simpa only [budget, input_sum, show 2*(k+1)+1=2*k+3 by omega,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using! he

#print axioms localA_formula
#print axioms localB_formula
#print axioms local_sum
#print axioms local_antiHermitian
#print axioms bond_antiHermitian
#print axioms local_norm_le_one
#print axioms bond_norm_le_abs
#print axioms input_sum
#print axioms input_length
#print axioms input_antiHermitian
#print axioms input_norm_le_one
#print axioms input_zero_coupling
#print axioms zero_coupling_product
#print axioms zero_coupling_coefficientWord
#print axioms zero_coupling_suzukiSeries
#print axioms original_execution
end TrotterNonquadraticResearch
