import QuantumAlgorithmResearch.TrotterCommutatorTightness.PauliFourthOrderCoefficient
import Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorSource.TensorPhaseLowerBound
import Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorSource.InterleavedSuzukiFactorization
import Mathlib.Tactic
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath
/-!
# Actual Pauli tensor bounds and original-word consumers

The relative determinant, paired normalized eigenvectors, exact chord and
small phase are supplied by the actual uncompressed local Suzuki word.
The original interleaved 2N-generator list is connected by exact word and ideal
factorizations, retaining all 20Nr visits. Finite-tensor spectral transfer also
supplies a matching linear upper bound. All norms here are L2 operator norms.

-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterPauliTensorResearch
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Matrix
open Qatlib.Concepts.TensorRegisters.RegisterModel TrotterPauliResearch Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem actual_pauli_small_paired_phase (t : ℝ) (r : ℕ)
    (hr : 0 < r) (ht : |t| ≤ 1/5000) :
    ∃ (θ : ℝ) (vplus vminus : QState (Fin 2)),
      0 ≤ θ ∧ θ ≤ 1/8 ∧
      Normalized vplus ∧ Normalized vminus ∧
      pauliRelativeWord t r *ᵥ vplus = Complex.exp (Complex.I * θ) • vplus ∧
      pauliRelativeWord t r *ᵥ vminus = Complex.exp (Complex.I * (-θ)) • vminus ∧
      ‖pauliRelativeWord t r - 1‖ = 2 * Real.sin (θ/2) := by
  obtain ⟨θ, vp, vm, h0, hπ, hp, hm, hAp, hAm, hc⟩ := actual_pauli_paired_phase t r
  have hs : θ ≤ 1/8 := by
    apply principal_phase_small_of_chord θ h0 hπ
    rw [← hc]
    exact (actual_pauli_relative_distance_small t r hr ht).trans (by norm_num)
  exact ⟨θ, vp, vm, h0, hs, hp, hm, hAp, hAm, hc⟩

/-- The paired-phase hypotheses are discharged for tensor powers of the actual Pauli word. -/
theorem actual_pauli_tensor_saturation (N : ℕ) (t : ℝ) (r : ℕ)
    (hN : 0 < N) (hr : 0 < r) (ht : |t| ≤ 1/5000) :
    min (2 * (N : ℝ) * ((9/1000 : ℝ) * |t|^5 / (r : ℝ)^4) / Real.pi) 1 ≤
      ‖productMatrix (fun _ : Fin N => (recursiveSuzukiWord [iX, iZ] 1 t r).prod) -
        productMatrix (fun _ : Fin N => NormedSpace.exp (t • (iX + iZ)))‖ := by
  obtain ⟨θ, vp, vm, h0, hs, hp, hm, hAp, hAm, hc⟩ :=
    actual_pauli_small_paired_phase t r hr ht
  have hU := actual_pauli_ideal_unitary t
  apply paired_relative_tensor_saturation_of_lower
    (NormedSpace.exp (t • (iX + iZ))) _ hU vp vm θ _
    hp hm hAp hAm N hN h0 hs
  rw [← hc]
  exact actual_pauli_relative_distance_lower t r hr ht


/-- Arbitrary real common strength, retaining the actual local 20r-position word. -/
theorem actual_pauli_scaled_tensor_saturation (N : ℕ) (a t : ℝ) (r : ℕ)
    (hN : 0 < N) (hr : 0 < r) (ht : |a*t| ≤ 1/5000) :
    min (2 * (N : ℝ) * ((9/1000 : ℝ) * |a|^5 * |t|^5 / (r : ℝ)^4) / Real.pi) 1 ≤
      ‖productMatrix (fun _ : Fin N => (recursiveSuzukiWord [a • iX, a • iZ] 1 t r).prod) -
        productMatrix (fun _ : Fin N => NormedSpace.exp (t • (a • iX + a • iZ)))‖ := by
  have hw : recursiveSuzukiWord [a • iX, a • iZ] 1 t r =
      recursiveSuzukiWord [iX, iZ] 1 (a*t) r := by
    simpa only [List.map_cons, List.map_nil] using!
      recursiveSuzukiWord_map_smul [iX, iZ] 1 a t r
  have hsum : t • (a • iX + a • iZ) = (a*t) • (iX + iZ) := by
    rw [← smul_add, smul_smul, mul_comm t a]
  rw [hw, hsum]
  simpa only [abs_mul, mul_pow, mul_assoc] using!
    actual_pauli_tensor_saturation N (a*t) r hN hr ht

/-- A certified tensor error below one forces the fourth-power segment threshold. -/
theorem actual_pauli_tensor_necessary_steps
    (N : ℕ) (a t ε : ℝ) (r : ℕ)
    (hN : 0 < N) (hr : 0 < r) (ht : |a*t| ≤ 1/5000)
    (hε : ε < 1)
    (herr :
      ‖productMatrix (fun _ : Fin N => (recursiveSuzukiWord [a • iX, a • iZ] 1 t r).prod) -
        productMatrix (fun _ : Fin N => NormedSpace.exp (t • (a • iX + a • iZ)))‖ ≤ ε) :
    (9/500 : ℝ) * (N : ℝ) * |a|^5 * |t|^5 / Real.pi ≤ ε * (r : ℝ)^4 := by
  have hl := (actual_pauli_scaled_tensor_saturation N a t r hN hr ht).trans herr
  have ha : 2 * (N : ℝ) * ((9/1000 : ℝ) * |a|^5 * |t|^5 / (r : ℝ)^4) /
      Real.pi ≤ ε := by
    rcases min_le_iff.mp hl with h | h
    · exact h
    · linarith
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hd : ((9/500 : ℝ) * (N : ℝ) * |a|^5 * |t|^5 / Real.pi) /
      (r : ℝ)^4 ≤ ε := by
    convert ha using 1
    ring
  exact (div_le_iff₀ (pow_pos hrR 4)).mp hd

#print axioms actual_pauli_small_paired_phase
#print axioms actual_pauli_tensor_saturation
#print axioms actual_pauli_scaled_tensor_saturation
#print axioms actual_pauli_tensor_necessary_steps

open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization

/-- Lower bound for the literal original interleaved 2N-generator Suzuki word. -/
theorem actual_pauli_interleaved_saturation (N : ℕ) (a t : ℝ) (r : ℕ)
    (hN : 0 < N) (hr : 0 < r) (ht : |a*t| ≤ 1/5000) :
    min (2 * (N : ℝ) * ((9/1000 : ℝ) * |a|^5 * |t|^5 / (r : ℝ)^4) / Real.pi) 1 ≤
      ‖(recursiveSuzukiWord (interleaved N (a • iX) (a • iZ)) 1 t r).prod -
        NormedSpace.exp (t • (interleaved N (a • iX) (a • iZ)).sum)‖ := by
  simpa only [interleaved_word, interleaved_ideal] using!
    actual_pauli_scaled_tensor_saturation N a t r hN hr ht

theorem actual_pauli_interleaved_necessary_steps
    (N : ℕ) (a t ε : ℝ) (r : ℕ)
    (hN : 0 < N) (hr : 0 < r) (ht : |a*t| ≤ 1/5000) (hε : ε < 1)
    (herr : ‖(recursiveSuzukiWord (interleaved N (a • iX) (a • iZ)) 1 t r).prod -
      NormedSpace.exp (t • (interleaved N (a • iX) (a • iZ)).sum)‖ ≤ ε) :
    (9/500 : ℝ) * (N : ℝ) * |a|^5 * |t|^5 / Real.pi ≤ ε * (r : ℝ)^4 := by
  apply actual_pauli_tensor_necessary_steps N a t ε r hN hr ht hε
  simpa only [interleaved_word, interleaved_ideal] using! herr

/-- The cost is the length of the original uncompressed word, including zero visits. -/
theorem actual_pauli_interleaved_necessary_visits
    (N : ℕ) (a t ε : ℝ) (r : ℕ)
    (hN : 0 < N) (hr : 0 < r) (ht : |a*t| ≤ 1/5000) (hε : ε < 1)
    (herr : ‖(recursiveSuzukiWord (interleaved N (a • iX) (a • iZ)) 1 t r).prod -
      NormedSpace.exp (t • (interleaved N (a • iX) (a • iZ)).sum)‖ ≤ ε) :
    (2880 : ℝ) * (N : ℝ)^5 * |a|^5 * |t|^5 / Real.pi ≤
      ε * ((recursiveSuzukiWord (interleaved N (a • iX) (a • iZ)) 1 t r).length : ℝ)^4 := by
  have hs := actual_pauli_interleaved_necessary_steps N a t ε r hN hr ht hε herr
  have hm := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ (20*(N : ℝ))^4 by positivity)
  rw [interleaved_fourth_order_visits]
  push_cast
  calc
    _ = (20*(N : ℝ))^4 *
        ((9/500 : ℝ)*(N : ℝ)*|a|^5*|t|^5/Real.pi) := by ring
    _ ≤ (20*(N : ℝ))^4 * (ε*(r : ℝ)^4) := hm
    _ = _ := by ring

#print axioms actual_pauli_interleaved_saturation
#print axioms actual_pauli_interleaved_necessary_steps
#print axioms actual_pauli_interleaved_necessary_visits

theorem productMatrix_diagonal (N : ℕ) (z : Fin 2 → ℂ) :
    productMatrix (fun _ : Fin N => Matrix.diagonal z) =
      Matrix.diagonal (fun x : Fin N → Fin 2 => ∏ i : Fin N, z (x i)) := by
  ext x y
  by_cases hxy : x = y
  · subst y
    simp [productMatrix, Matrix.diagonal]
  · have hcoord : ∃ i : Fin N, x i ≠ y i := by
      by_contra h
      apply hxy
      funext i
      by_contra hi
      exact h ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hcoord
    have hp : (∏ j : Fin N, (Matrix.diagonal z) (x j) (y j)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [Matrix.diagonal, hi]
    simpa [productMatrix, Matrix.diagonal, hxy] using! hp

theorem norm_prod_sub_one_le_card_mul {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (z : ι → ℂ) (d : ℝ)
    (hz : ∀ i ∈ s, ‖z i‖ = 1) (hd : ∀ i ∈ s, ‖z i - 1‖ ≤ d) :
    ‖s.prod z - 1‖ ≤ (s.card : ℝ) * d := by
  revert hz hd
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    intro hz hd
    have hs := ih (fun i hi => hz i (Finset.mem_insert_of_mem hi))
      (fun i hi => hd i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    calc
      ‖z a * s.prod z - 1‖ = ‖z a * (s.prod z - 1) + (z a - 1)‖ := by congr 1; ring
      _ ≤ ‖z a‖ * ‖s.prod z - 1‖ + ‖z a - 1‖ := by
        simpa only [norm_mul] using! norm_add_le (z a * (s.prod z - 1)) (z a - 1)
      _ = ‖s.prod z - 1‖ + ‖z a - 1‖ := by
        rw [hz a (Finset.mem_insert_self a s), one_mul]
      _ ≤ (s.card : ℝ)*d+d := add_le_add hs (hd a (Finset.mem_insert_self a s))
      _ = ((s.card : ℝ)+1)*d := by ring

theorem two_level_tensor_distance_le (N : ℕ) (E : Matrix (Fin 2) (Fin 2) ℂ)
    (hEu : E ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖productMatrix (fun _ : Fin N => E) - 1‖ ≤ (N : ℝ)*‖E-1‖ := by
  obtain ⟨Q,z,hQ,_,hz,hE⟩ := exists_unitary_phase_diagonalization E hEu
  have hQu : Q ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr (by simpa only [Matrix.star_eq_conjTranspose] using! hQ)
  let P := productMatrix (fun _ : Fin N => Q)
  let v := fun x : Fin N → Fin 2 => ∏ i : Fin N, z (x i)
  have hPu := productMatrix_unitary (fun _ : Fin N => Q) (fun _ => hQu)
  have hP : P * Pᴴ = 1 := by
    simpa only [P, Matrix.star_eq_conjTranspose] using! Matrix.mem_unitaryGroup_iff.mp hPu
  have he : productMatrix (fun _ : Fin N => E) = P * Matrix.diagonal v * Pᴴ := by
    try dsimp only [P, v]
    rw [← productMatrix_diagonal, productMatrix_adjoint, productMatrix_mul, productMatrix_mul]
    simp only [hE]
  have hd : Matrix.diagonal (fun x => v x-1) = Matrix.diagonal v-1 := by
    ext x y
    by_cases h : x=y <;> simp [h]
  have he' : productMatrix (fun _ : Fin N => E)-1 =
      P * Matrix.diagonal (fun x => v x-1) * Pᴴ := by
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hP, ← he]
  have hn := CStarRing.norm_mul_mem_unitary
    (P * Matrix.diagonal (fun x => v x-1)) (Unitary.star_mem hPu)
  change ‖P * Matrix.diagonal (fun x => v x-1) * Pᴴ‖ =
    ‖P * Matrix.diagonal (fun x => v x-1)‖ at hn
  rw [he', hn, CStarRing.norm_mem_unitary_mul _ hPu, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro x
  have hlocal (j : Fin 2) : ‖z j-1‖ ≤ ‖E-1‖ := by
    rw [unitary_diagonal_distance E Q z hQ hE]
    exact norm_le_pi_norm (fun j => z j-1) j
  simpa only [v, Finset.card_univ, Fintype.card_fin] using!
    norm_prod_sub_one_le_card_mul Finset.univ (fun i : Fin N => z (x i)) ‖E-1‖
      (fun i _ => hz (x i)) (fun i _ => hlocal (x i))

theorem actual_pauli_tensor_upper (N : ℕ) (t : ℝ) (r : ℕ)
    (hr : 0 < r) (ht : |t| ≤ 1/5000) :
    ‖productMatrix (fun _ : Fin N => (recursiveSuzukiWord [iX,iZ] 1 t r).prod) -
      productMatrix (fun _ : Fin N => NormedSpace.exp (t • (iX+iZ)))‖ ≤
      (N : ℝ)*((5/4 : ℝ)*(‖pauliFifthError‖*|t|^5/(r : ℝ)^4)) := by
  rw [productMatrix_relative_error _ _ (fun _ => actual_pauli_ideal_unitary t)]
  change ‖productMatrix (fun _ : Fin N => pauliRelativeWord t r)-1‖ ≤ _
  have h := two_level_tensor_distance_le N (pauliRelativeWord t r)
    (actual_pauli_relative_unitary t r)
  rw [actual_pauli_relative_distance] at h
  apply h.trans
  have hu := (actual_pauli_scaled_word_two_sided 1 t r hr (by simpa using! ht)).2
  simp only [one_smul, abs_one, one_pow, mul_one] at hu
  exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg N)

theorem actual_pauli_interleaved_upper (N : ℕ) (a t : ℝ) (r : ℕ)
    (hr : 0 < r) (ht : |a*t| ≤ 1/5000) :
    ‖(recursiveSuzukiWord (interleaved N (a • iX) (a • iZ)) 1 t r).prod -
      NormedSpace.exp (t • (interleaved N (a • iX) (a • iZ)).sum)‖ ≤
      (N : ℝ)*((5/4 : ℝ)*(‖pauliFifthError‖*|a|^5*|t|^5/(r : ℝ)^4)) := by
  have hw : recursiveSuzukiWord [a • iX, a • iZ] 1 t r =
      recursiveSuzukiWord [iX,iZ] 1 (a*t) r := by
    simpa only [List.map_cons, List.map_nil] using! recursiveSuzukiWord_map_smul [iX,iZ] 1 a t r
  have hs : t • (a • iX+a • iZ) = (a*t) • (iX+iZ) := by
    rw [← smul_add, smul_smul, mul_comm t a]
  rw [interleaved_word, interleaved_ideal, hw, hs]
  simpa only [abs_mul, mul_pow, mul_assoc] using! actual_pauli_tensor_upper N (a*t) r hr ht

#print axioms productMatrix_diagonal
#print axioms norm_prod_sub_one_le_card_mul
#print axioms two_level_tensor_distance_le
#print axioms actual_pauli_tensor_upper
#print axioms actual_pauli_interleaved_upper
end TrotterPauliTensorResearch
