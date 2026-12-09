import QuantumAlgorithmResearch.GibbsParentHamiltonian.LocalPauliNestedCommutator
import QuantumAlgorithmResearch.GibbsParentHamiltonian.HermitianCommutatorSeries

/-!
# All-order local commutator control for the original Pauli Hamiltonian

The locality parameter counts original input sites, not letters or the
ambient Hilbert-space dimension. A universal-word induction expands only
the first commutator into the two actual concatenated words of each
intersecting interaction. This keeps the support accounting inside the
proved induction hypothesis, never applying a word bound to an arbitrary
dense intermediate matrix. The resulting rising-product estimate uses
neither pairwise commutation nor the extensive norm of the Hamiltonian.
The empty-site, empty-word, zero-locality and order-zero boundaries are
included by the same finite sums and products. Total Hermiticity is not
needed for this algebraic induced-norm estimate.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {D n : ℕ}

theorem hamiltonianCommutatorIterate_add (H A B : Operator D) (m : ℕ) :
    hamiltonianCommutatorIterate H m (A + B) =
      hamiltonianCommutatorIterate H m A + hamiltonianCommutatorIterate H m B := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [hamiltonianCommutatorIterate, ih, Matrix.mul_add, Matrix.add_mul]
      abel

theorem hamiltonianCommutatorIterate_sub (H A B : Operator D) (m : ℕ) :
    hamiltonianCommutatorIterate H m (A - B) =
      hamiltonianCommutatorIterate H m A - hamiltonianCommutatorIterate H m B := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [hamiltonianCommutatorIterate, ih, Matrix.mul_sub, Matrix.sub_mul]
      abel

theorem hamiltonianCommutatorIterate_smul (H A : Operator D) (m : ℕ) (z : ℂ) :
    hamiltonianCommutatorIterate H m (z • A) =
      z • hamiltonianCommutatorIterate H m A := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [hamiltonianCommutatorIterate, ih, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

theorem hamiltonianCommutatorIterate_sum {α : Type*}
    (H : Operator D) (m : ℕ) (s : Finset α) (A : α → Operator D) :
    hamiltonianCommutatorIterate H m (∑ j ∈ s, A j) =
      ∑ j ∈ s, hamiltonianCommutatorIterate H m (A j) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [hamiltonianCommutatorIterate, ih, Matrix.mul_sum, Finset.sum_mul,
        Finset.sum_sub_distrib]

theorem hamiltonianCommutatorIterate_succ_right (H A : Operator D) (m : ℕ) :
    hamiltonianCommutatorIterate H (m + 1) A =
      hamiltonianCommutatorIterate H m (H * A - A * H) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      calc
        _ = H * hamiltonianCommutatorIterate H (m + 1) A -
            hamiltonianCommutatorIterate H (m + 1) A * H := rfl
        _ = H * hamiltonianCommutatorIterate H m (H * A - A * H) -
            hamiltonianCommutatorIterate H m (H * A - A * H) * H := by rw [ih]
        _ = _ := rfl

private theorem pauliProduct_append_local (A B : List (Fin n × Fin 3)) :
    pauliProduct (A ++ B) = pauliProduct A * pauliProduct B := by
  simp [pauliProduct, List.map_append, List.prod_append]

private theorem pauliProductSupport_append_local (A B : List (Fin n × Fin 3)) :
    pauliProductSupport (A ++ B) = pauliProductSupport A ∪ pauliProductSupport B := by
  simp [pauliProductSupport, List.map_append, List.toFinset_append]

variable {ι : Type*} [Fintype ι]
noncomputable def pauliProductOverlapTerms (w : ι → List (Fin n × Fin 3))
    (S : Finset (Fin n)) : Finset ι := by
  classical
  exact Finset.univ.filter (fun j => ¬ Disjoint (pauliProductSupport (w j)) S)

theorem pauliProductOverlapTerms_strength_le (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (K : ℝ) (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) (S : Finset (Fin n)) :
    (∑ j ∈ pauliProductOverlapTerms w S, |J j|) ≤
      (S.card : ℝ) * K := by
  classical
  rw [pauliProductOverlapTerms, Finset.sum_filter]
  calc
    _ ≤ ∑ j, |J j| * ∑ i ∈ pauliProductSupport (w j), (if i ∈ S then (1 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : Disjoint (pauliProductSupport (w j)) S
      · simp only [not_true_eq_false, hj, if_false]
        positivity
      · rw [if_pos hj]
        obtain ⟨i, hi, hiS⟩ := Finset.not_disjoint_iff.mp hj
        have hsum : (1 : ℝ) ≤ ∑ i ∈ pauliProductSupport (w j), if i ∈ S then 1 else 0 := by
          simpa only [if_pos hiS] using Finset.single_le_sum
            (f := fun i => if i ∈ S then (1 : ℝ) else 0)
            (fun i _ => by split_ifs <;> norm_num) hi
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hsum (abs_nonneg (J j))
    _ = ∑ i, pauliProductLocalStrength w J i * (if i ∈ S then (1 : ℝ) else 0) :=
      sum_pauliProductSupport_weights w J _
    _ ≤ ∑ i : Fin n, K * (if i ∈ S then (1 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (hK i) (by split_ifs <;> norm_num)
    _ = _ := by simp

/-- Exact first commutator, expanded only through interactions meeting the
original input support. The two ordered products remain actual words. -/
theorem pauliProductHamiltonian_commutator_eq_overlap_sum
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ) (L : List (Fin n × Fin 3)) :
    pauliProductHamiltonian w J * pauliProduct L -
        pauliProduct L * pauliProductHamiltonian w J =
      ∑ j ∈ pauliProductOverlapTerms w (pauliProductSupport L),
        (J j : ℂ) • (pauliProduct (w j ++ L) - pauliProduct (L ++ w j)) := by
  classical
  rw [pauliProductHamiltonian, Finset.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib,
    pauliProductOverlapTerms, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, pauliProduct_append_local]
  by_cases hd : Disjoint (pauliProductSupport (w j)) (pauliProductSupport L)
  · have hc := (pauliProduct_commute_pauliProduct_of_disjoint_support (w j) L hd).eq
    simp only [hd, not_true_eq_false, if_false, hc, sub_self, smul_zero]
  · rw [if_pos hd]


/-- All orders are controlled by original input support and local coefficient
strength, with no interaction commutation or global Hamiltonian norm. The
induction expands the FIRST commutator and applies its hypothesis to both
extended words, rather than to an unstructured dense intermediate matrix. -/
theorem norm_hamiltonianCommutatorIterate_pauliProduct_le_of_support
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (m ell : ℕ) (L : List (Fin n × Fin 3))
    (hL : (pauliProductSupport L).card ≤ ell) :
    ‖hamiltonianCommutatorIterate (pauliProductHamiltonian w J) m (pauliProduct L)‖ ≤
      (2 * K) ^ m * ∏ t ∈ Finset.range m, ((ell + t * k : ℕ) : ℝ) := by
  classical
  induction m generalizing ell L with
  | zero =>
      simpa only [hamiltonianCommutatorIterate, pow_zero, Finset.prod_range_zero, one_mul]
        using norm_pauliProduct_le_one L
  | succ m ih =>
      let B : ℝ := (2 * K) ^ m * ∏ t ∈ Finset.range m, ((ell + k + t * k : ℕ) : ℝ)
      have hB : 0 ≤ B := by dsimp only [B]; positivity
      have hconcat (j : ι) :
          (pauliProductSupport (w j ++ L)).card ≤ ell + k ∧
          (pauliProductSupport (L ++ w j)).card ≤ ell + k := by
        rw [pauliProductSupport_append_local, pauliProductSupport_append_local]
        have hj := hk j
        constructor
        · exact (Finset.card_union_le _ _).trans (by omega)
        · exact (Finset.card_union_le _ _).trans (by omega)
      have hmass : (∑ j ∈ pauliProductOverlapTerms w (pauliProductSupport L), |J j|) ≤
          (ell : ℝ) * K := by
        apply (pauliProductOverlapTerms_strength_le w J K hK (pauliProductSupport L)).trans
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL) hK0
      have hprod : (∏ t ∈ Finset.range (m + 1), ((ell + t * k : ℕ) : ℝ)) =
          (ell : ℝ) * ∏ t ∈ Finset.range m, ((ell + k + t * k : ℕ) : ℝ) := by
        rw [Finset.prod_range_succ', mul_comm]
        simp only [Nat.zero_mul, Nat.add_zero]
        congr 1
        apply Finset.prod_congr rfl
        intro t _
        congr 1
        ring
      rw [hamiltonianCommutatorIterate_succ_right,
        pauliProductHamiltonian_commutator_eq_overlap_sum,
        hamiltonianCommutatorIterate_sum]
      calc
        _ ≤ ∑ j ∈ pauliProductOverlapTerms w (pauliProductSupport L),
            ‖hamiltonianCommutatorIterate (pauliProductHamiltonian w J) m
              ((J j : ℂ) • (pauliProduct (w j ++ L) - pauliProduct (L ++ w j)))‖ :=
          norm_sum_le _ _
        _ ≤ ∑ j ∈ pauliProductOverlapTerms w (pauliProductSupport L), |J j| * (2 * B) := by
          apply Finset.sum_le_sum
          intro j _
          rw [hamiltonianCommutatorIterate_smul, hamiltonianCommutatorIterate_sub,
            norm_smul, Complex.norm_real, Real.norm_eq_abs]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg (J j))
          have h1 := ih (ell + k) (w j ++ L) (hconcat j).1
          have h2 := ih (ell + k) (L ++ w j) (hconcat j).2
          have htri := norm_sub_le
            (hamiltonianCommutatorIterate (pauliProductHamiltonian w J) m (pauliProduct (w j ++ L)))
            (hamiltonianCommutatorIterate (pauliProductHamiltonian w J) m (pauliProduct (L ++ w j)))
          dsimp only [B]
          linarith
        _ = (2 * B) * ∑ j ∈ pauliProductOverlapTerms w (pauliProductSupport L), |J j| := by
          rw [← Finset.sum_mul]
          ring
        _ ≤ (2 * B) * ((ell : ℝ) * K) :=
          mul_le_mul_of_nonneg_left hmass (by positivity)
        _ = _ := by
          rw [hprod, pow_succ]
          dsimp only [B]
          ring

/-- The canonical input-support instance of the all-order local bound. -/
theorem norm_hamiltonianCommutatorIterate_pauliProduct_le
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (m : ℕ) (L : List (Fin n × Fin 3)) :
    ‖hamiltonianCommutatorIterate (pauliProductHamiltonian w J) m (pauliProduct L)‖ ≤
      (2 * K) ^ m * ∏ t ∈ Finset.range m,
        (((pauliProductSupport L).card + t * k : ℕ) : ℝ) :=
  norm_hamiltonianCommutatorIterate_pauliProduct_le_of_support w J K hK0 k hk hK
    m (pauliProductSupport L).card L le_rfl

end QuantumAlgorithmResearch.GibbsParentHamiltonian
