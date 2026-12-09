import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliIteratedLocalControl
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingGradientPropagation
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily


/-!
# Actual noncommuting local modular bounds and real-time propagation

The all-order support estimate is summed in the actual Hermitian Hadamard
series. For words with at most k input sites the induced-norm multiplier is
at most (1-2 k K |z|)⁻¹. At the actual quarter-Gibbs times ±beta/4, this
supplies both local sharp/flat bounds from |beta| k K < 2 alone. The existing
full noncommuting interaction and real-time gradient proofs then consume
these derived bounds: no M, commutation, incidence or rate is assumed.
The geometric majorant is conservative; it does not assert the sharper
joint-prefix analytic constant, filtered-gradient coercivity, a parent
comparison, or the complete centered high-temperature theorem.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
/-- The factorial majorant for probes on at most k original sites. -/
theorem prod_support_growth_le_factorial (ell k m : ℕ) (hle : ell ≤ k) :
    (∏ j ∈ Finset.range m, ((ell : ℝ) + (j : ℝ) * (k : ℝ))) ≤
      (k : ℝ) ^ m * (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.prod_range_succ, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      have hb : (ell : ℝ) + (m : ℝ) * (k : ℝ) ≤ ((m : ℝ) + 1) * (k : ℝ) := by
        have he : (ell : ℝ) ≤ k := by exact_mod_cast hle
        nlinarith
      calc
        _ ≤ ((k : ℝ) ^ m * (m.factorial : ℝ)) * (((m : ℝ) + 1) * (k : ℝ)) :=
          mul_le_mul ih hb (by positivity) (by positivity)
        _ = _ := by ring


variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- A word on at most k input sites has a genuine factorial majorant for
all iterated commutators with the original noncommuting Hamiltonian. -/
theorem norm_pauliProduct_iteratedCommutator_le_factorial
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (L : List (Fin n × Fin 3)) (hL : (pauliProductSupport L).card ≤ k) (m : ℕ) :
    ‖hamiltonianCommutatorIterate (pauliProductHamiltonian w J) m (pauliProduct L)‖ ≤
      (2 * (k : ℝ) * K) ^ m * (m.factorial : ℝ) := by
  have h := norm_hamiltonianCommutatorIterate_pauliProduct_le_of_support
    w J K hK0 k hk hK m k L hL
  have hprod := prod_support_growth_le_factorial k k m le_rfl
  simp only [Nat.cast_add, Nat.cast_mul] at h
  calc
    _ ≤ (2 * K) ^ m * ∏ t ∈ Finset.range m, ((k : ℝ) + (t : ℝ) * (k : ℝ)) := h
    _ ≤ (2 * K) ^ m * ((k : ℝ) ^ m * (m.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _ := by simp only [mul_pow]; ring

/-- Actual matrix-exponential conjugation, with a local rather than
extensive convergence radius. No all-order estimate is a user premise. -/
theorem norm_matrixExp_conj_pauliProduct_le_localRadius
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (L : List (Fin n × Fin 3)) (hL : (pauliProductSupport L).card ≤ k)
    (z : ℂ) (hz : 2 * (k : ℝ) * K * ‖z‖ < 1) :
    ‖NormedSpace.exp (z • pauliProductHamiltonian w J) * pauliProduct L *
        NormedSpace.exp ((-z) • pauliProductHamiltonian w J)‖ ≤
      (1 - 2 * (k : ℝ) * K * ‖z‖)⁻¹ := by
  have hz' : ‖z‖ * (2 * (k : ℝ) * K) < 1 := by rwa [mul_comm]
  have h := norm_matrixExp_conj_le_of_commutatorIterate_bound
    (pauliProductHamiltonian w J) hH (pauliProduct L) z
    (2 * (k : ℝ) * K) (by positivity)
    (norm_pauliProduct_iteratedCommutator_le_factorial w J K hK0 k hk hK L hL) hz'
  rwa [mul_comm ‖z‖] at h

/-- A conservative actual local modular multiplier for the noncommuting
Pauli input. Its positivity is only used inside the stated local radius. -/
noncomputable def noncommutingPauliLocalModularConstant (β K : ℝ) (k : ℕ) : ℝ :=
  (1 - |β| * (k : ℝ) * K / 2)⁻¹

theorem one_le_noncommutingPauliLocalModularConstant
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hsmall : |β| * (k : ℝ) * K < 2) :
    1 ≤ noncommutingPauliLocalModularConstant β K k := by
  have hden : 0 < 1 - |β| * (k : ℝ) * K / 2 := by linarith
  unfold noncommutingPauliLocalModularConstant
  rw [← one_div]
  apply (le_div_iff₀ hden).mpr
  have hx : 0 ≤ |β| * (k : ℝ) * K := by positivity
  linarith

/-- The actual quarter-Gibbs sharp norm is now bounded from the original
locality and strength, without any commutation hypothesis or external M. -/
theorem norm_sharp_localPauli_le_noncommuting_localRadius
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 1 ≤ k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2) (p : Fin n × Fin 3) :
    ‖sharp (hermGibbs (pauliProductHamiltonian w J) hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤
      noncommutingPauliLocalModularConstant β K k := by
  have hL : (pauliProductSupport [p]).card ≤ k := by
    simpa [pauliProductSupport] using hk1
  have hz : ‖(((-β / 4 : ℝ) : ℂ))‖ = |β| / 4 := by
    simp
  have hr : 2 * (k : ℝ) * K * ‖(((-β / 4 : ℝ) : ℂ))‖ < 1 := by
    rw [hz]
    nlinarith
  have h := norm_matrixExp_conj_pauliProduct_le_localRadius w J hH K hK0 k hk hK [p] hL
    (((-β / 4 : ℝ) : ℂ)) hr
  have hneg : -(((-β / 4 : ℝ) : ℂ)) = (((β / 4 : ℝ) : ℂ)) := by push_cast; ring
  have hp : pauliProduct [p] = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p := by simp [pauliProduct]
  rw [hneg, hp, hz] at h
  rw [sharp_hermGibbs_eq_matrixExp_conj]
  convert h using 1
  unfold noncommutingPauliLocalModularConstant
  congr 1
  ring

/-- The opposite quarter-state conjugate has the same induced norm for
Hermitian local Pauli proposals. -/
theorem norm_flat_localPauli_le_noncommuting_localRadius
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 1 ≤ k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2) (p : Fin n × Fin 3) :
    ‖flat (hermGibbs (pauliProductHamiltonian w J) hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤
      noncommutingPauliLocalModularConstant β K k := by
  rw [norm_flat_eq_norm_sharp_of_isHermitian _ _ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n p)]
  exact norm_sharp_localPauli_le_noncommuting_localRadius w J hH β K hK0 k hk1 hk hK hsmall p


@[simp] theorem noncommutingPauliLocalModularConstant_zero_temperature (K : ℝ) (k : ℕ) :
    noncommutingPauliLocalModularConstant 0 K k = 1 := by
  simp [noncommutingPauliLocalModularConstant]

@[simp] theorem noncommutingPauliLocalModularConstant_zero_strength (β : ℝ) (k : ℕ) :
    noncommutingPauliLocalModularConstant β 0 k = 1 := by
  simp [noncommutingPauliLocalModularConstant]

/-- The actual noncommuting complete interaction gradient is controlled by
local strength alone within the proved local imaginary-time radius. -/
theorem physicalPauliDoubleCommutatorGradient_le_of_local_strength
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 1 ≤ k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
      ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
          pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
        Y * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
          pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      (8 * (k : ℝ) ^ 2 * K ^ 2 *
        (noncommutingPauliLocalModularConstant β K k ^ (k - 1)) ^ 2) *
        ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 :=
  physicalGibbs_noncommutingDoubleCommutatorGradient_le w J hH β K
    (noncommutingPauliLocalModularConstant β K k) hK0
    (one_le_noncommutingPauliLocalModularConstant β K hK0 k hsmall)
    k hk hK
    (norm_sharp_localPauli_le_noncommuting_localRadius w J hH β K hK0 k hk1 hk hK hsmall)
    (norm_flat_localPauli_le_noncommuting_localRadius w J hH β K hK0 k hk1 hk hK hsmall) Y

/-- Genuine size-independent forward real-time gradient propagation from
locality and strength, with no supplied modular multiplier premise. -/
theorem physicalNoncommutingPauliGradientSq_growth_of_local_strength
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 1 ≤ k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ) :
    (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y -
        physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2) ≤
      Real.exp ((2 * Real.sqrt (8 * (k : ℝ) ^ 2 * K ^ 2 *
        (noncommutingPauliLocalModularConstant β K k ^ (k - 1)) ^ 2)) * |t|) *
        ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 :=
  physicalNoncommutingPauliGradientSq_growth w J hH β K
    (noncommutingPauliLocalModularConstant β K k) hK0
    (one_le_noncommutingPauliLocalModularConstant β K hK0 k hsmall)
    k hk hK
    (norm_sharp_localPauli_le_noncommuting_localRadius w J hH β K hK0 k hk1 hk hK hsmall)
    (norm_flat_localPauli_le_noncommuting_localRadius w J hH β K hK0 k hk1 hk hK hsmall) Y t

/-- The opposite time direction has the same actual uniform rate. -/
theorem physicalNoncommutingPauliGradientSq_reverse_growth_of_local_strength
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 1 ≤ k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ) :
    (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2) ≤
      Real.exp ((2 * Real.sqrt (8 * (k : ℝ) ^ 2 * K ^ 2 *
        (noncommutingPauliLocalModularConstant β K k ^ (k - 1)) ^ 2)) * |t|) *
        ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y -
            physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 :=
  physicalNoncommutingPauliGradientSq_reverse_growth w J hH β K
    (noncommutingPauliLocalModularConstant β K k) hK0
    (one_le_noncommutingPauliLocalModularConstant β K hK0 k hsmall)
    k hk hK
    (norm_sharp_localPauli_le_noncommuting_localRadius w J hH β K hK0 k hk1 hk hK hsmall)
    (norm_flat_localPauli_le_noncommuting_localRadius w J hH β K hK0 k hk1 hk hK hsmall) Y t

end QuantumAlgorithmResearch.GibbsParentHamiltonian
