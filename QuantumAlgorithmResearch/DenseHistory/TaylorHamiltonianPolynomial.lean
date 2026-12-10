import QuantumAlgorithmResearch.DenseHistory.TaylorActualLCU
import Qatlib.Concepts.CoherentSim.FactorialTaylor.FactorialTaylorSimulation
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.CoherentSim.FactorialTaylor

/-!
The actual finite Taylor program encodes the independent matrix exponential.
Its analytic remainder is proved directly from the Banach-algebra exponential
series and the existing scalar factorial tail. No unitary decomposition of H,
matrix remainder law, ideal PREPARE/SELECT law, or polynomial unitarity is assumed.

The original local-body corner and exact rational magnitude/time relation are
explicit source contracts. Normalization requires alpha>0; alpha=0 is outside
this branch. The generic matrix tail includes empty index types and uses the
positive-exponent norm bound, without assuming norm(identity)=1.

The exact rational magnitude/time relation is an explicit input restriction;
no producer for it at arbitrary real normalization is asserted. Parameterized
rational rotations, supplied controlled access and the original total-cost
obligations retain their current scope.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorHamiltonianPolynomial

open Matrix Qatlib
open TaylorStageAction TaylorRoutedStage TaylorReferenceLCU TaylorPrefixMasses
open TaylorFlagPhases
open scoped Classical BigOperators Matrix.Norms.L2Operator

section GenericMatrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Degree K, including the zeroth term, of the actual Banach exponential series. -/
noncomputable def matrixPolynomial (X : Matrix I I ℂ) (K : ℕ) : Matrix I I ℂ :=
  ∑ l ∈ Finset.range (K+1), (l.factorial:ℂ)⁻¹ • X^l

set_option maxHeartbeats 800000 in
/-- A genuine matrix Taylor remainder derived from the full normed-algebra series.
No spectral decomposition, Hermiticity, nonempty index or NormOneClass is required. -/
theorem matrix_exp_remainder (X : Matrix I I ℂ) (r : ℝ) (K : ℕ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hX : ‖X‖ ≤ r) :
    ‖matrixPolynomial X K - NormedSpace.exp X‖ ≤
      2*r^(K+1)/((K+1).factorial:ℝ) := by
  let f : ℕ → Matrix I I ℂ := fun n => (n.factorial:ℂ)⁻¹ • X^n
  have hf : Summable f := NormedSpace.expSeries_summable' (𝕂 := ℂ) X
  have hfn : Summable (fun n => ‖f n‖) := NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X
  have ht : ∑' n, f n = NormedSpace.exp X :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X).tsum_eq
  have htail : NormedSpace.exp X - ∑ n ∈ Finset.range (K+1), f n =
      ∑' n, f (n+(K+1)) := by
    have hs := hf.sum_add_tsum_nat_add (K+1)
    rw [ht] at hs
    exact (eq_sub_of_add_eq' hs).symm
  have hterm : ∀ n, 0 < n → ‖f n‖ ≤ r^n/(n.factorial:ℝ) := by
    intro n hn
    calc
      ‖f n‖ = (n.factorial:ℝ)⁻¹ * ‖X^n‖ := by
        simp [f, norm_smul, norm_inv]
      _ ≤ (n.factorial:ℝ)⁻¹ * ‖X‖^n :=
        mul_le_mul_of_nonneg_left (norm_pow_le' X hn) (by positivity)
      _ ≤ (n.factorial:ℝ)⁻¹ * r^n :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg X) hX n) (by positivity)
      _ = r^n/(n.factorial:ℝ) := by rw [div_eq_mul_inv]; ring
  have hn : Summable (fun n => ‖f (n+(K+1))‖) :=
    (summable_nat_add_iff _).2 hfn
  have hscalar := factorialTaylor_tail r K hr0 hr1
  have hg : Summable (fun n : ℕ => r^(n+(K+1))/((n+(K+1)).factorial:ℝ)) := by
    simpa only [Nat.add_comm] using hscalar.1
  rw [matrixPolynomial, norm_sub_rev]
  change ‖NormedSpace.exp X - ∑ n ∈ Finset.range (K+1), f n‖ ≤ _
  rw [htail]
  calc
    ‖∑' n, f (n+(K+1))‖ ≤ ∑' n, ‖f (n+(K+1))‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n, r^(n+(K+1))/((n+(K+1)).factorial:ℝ) :=
      hn.tsum_le_tsum (fun n => hterm _ (by omega)) hg
    _ ≤ 2*r^(K+1)/((K+1).factorial:ℝ) := by
      simpa only [Nat.add_comm] using hscalar.2

/-- Convert scalar phase factors into powers of one common matrix, preserving
the complete degree-zero term even in zero-time and empty-matrix branches. -/
theorem phased_sum_matrixPolynomial (r ζ : ℂ) (B : Matrix I I ℂ) (K : ℕ) :
    (∑ l : Fin (K+1), (r^l.val/(l.val.factorial:ℂ)) • (ζ^l.val • B^l.val)) =
      matrixPolynomial ((r*ζ) • B) K := by
  rw [matrixPolynomial, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro l _
  have hs : (r^l.val/(l.val.factorial:ℂ))*ζ^l.val =
      (l.val.factorial:ℂ)⁻¹ * (r*ζ)^l.val := by
    rw [div_eq_mul_inv, mul_pow]
    ring
  simpa only [smul_pow, smul_smul] using
    congrArg (fun c : ℂ => c • B^l.val) hs

/-- Rational sign selection realizes the desired signed time scalar exactly.
At tau=0 zeta remains -i; multiplying by the actual zero magnitude gives zero. -/
theorem phase_abs_time (τ : ℚ) :
    zeta (negativeTime τ) * ((|(τ:ℝ)| : ℝ):ℂ) = -Complex.I * ((τ:ℝ):ℂ) := by
  rw [zeta_time]
  by_cases ht : τ < 0
  · have htr : (τ:ℝ) < 0 := by exact_mod_cast ht
    rw [if_pos ht, abs_of_neg htr, Complex.ofReal_neg]
    ring
  · have htr : 0 ≤ (τ:ℝ) := by exact_mod_cast (le_of_not_gt ht)
    rw [if_neg ht, abs_of_nonneg htr]

omit [Fintype I] [DecidableEq I] in
/-- Exact original-input magnitude relation and original normalized body matrix
give the true exponential generator. No division by time or p is used. -/
theorem generator_of_normalized_corner (H B : Matrix I I ℂ)
    (α : ℝ) (hα : 0 < α) (p Q : ℕ) (τ : ℚ)
    (hparam : (p:ℝ)/Q = α*|(τ:ℝ)|)
    (hB : B = (α:ℂ)⁻¹ • H) :
    (((p:ℂ)/Q)*zeta (negativeTime τ)) • B =
      (-Complex.I * ((τ:ℝ):ℂ)) • H := by
  have hparamC : (p:ℂ)/Q = (α:ℂ)*((|(τ:ℝ)| : ℝ):ℂ) := by
    simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast] using
      congrArg (fun x : ℝ => (x:ℂ)) hparam
  have hαC : (α:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hα)
  rw [hB, hparamC, smul_smul]
  apply congrArg (fun c : ℂ => c • H)
  calc
    (((α:ℂ)*((|(τ:ℝ)| : ℝ):ℂ))*zeta (negativeTime τ))*(α:ℂ)⁻¹ =
        (zeta (negativeTime τ)*((|(τ:ℝ)| : ℝ):ℂ))*((α:ℂ)*(α:ℂ)⁻¹) := by ring
    _ = -Complex.I * ((τ:ℝ):ℂ) := by
      rw [mul_inv_cancel₀ hαC, mul_one, phase_abs_time]

theorem generator_norm_le (H : Matrix I I ℂ) (α : ℝ) (τ : ℚ)
    (hH : ‖H‖ ≤ α) :
    ‖(-Complex.I * ((τ:ℝ):ℂ)) • H‖ ≤ α*|(τ:ℝ)| := by
  have hc : ‖-Complex.I * ((τ:ℝ):ℂ)‖ = |(τ:ℝ)| := by
    simp
  rw [norm_smul, hc]
  exact (mul_le_mul_of_nonneg_left hH (abs_nonneg _)).trans_eq (mul_comm _ _)

/-- The target exponential is unitary because the original H is Hermitian.
The finite Taylor polynomial is not asserted to be unitary. -/
theorem target_unitary (H : Matrix I I ℂ) (hH : H.IsHermitian) (τ : ℚ) :
    Qatlib.Concepts.QspSimulation.Achievability.hamiltonianEvolution H (τ:ℝ) ∈ Matrix.unitaryGroup I ℂ := by
  change Qatlib.Foundations.PureStateMath.HamiltonianEvolution H (τ:ℝ) ∈ Matrix.unitaryGroup I ℂ
  exact Qatlib.Foundations.PureStateMath.hamiltonianEvolution_unitary hH (τ:ℝ)

end GenericMatrix

/-- The exact magnitude relation makes the actual table polynomial equal the
partial series of the independently specified original Hamiltonian generator. -/
theorem taylorTarget_eq_matrixPolynomial (p Q K a n : ℕ) (τ : ℚ)
    (H : Matrix (Reg n) (Reg n) ℂ) (α : ℝ) (hα : 0 < α)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ) (seed : Reg a)
    (hcorner : compress (encodingFiber seed) V (encodingFiber seed) = (α:ℂ)⁻¹ • H)
    (hparam : (p:ℝ)/Q = α*|(τ:ℝ)|) :
    TaylorActualLCU.taylorTarget p Q K a n τ V seed =
      matrixPolynomial ((-Complex.I * ((τ:ℝ):ℂ)) • H) K := by
  rw [TaylorActualLCU.taylorTarget, phased_sum_matrixPolynomial,
    generator_of_normalized_corner H _ α hα p Q τ hparam hcorner]

/-- The actual admissible integer table bounds the true generator's norm-time. -/
theorem parameter_range (p Q : ℕ) (hQ : 0 < Q) (hp : 2*p ≤ Q)
    (α : ℝ) (hα : 0 < α) (τ : ℚ)
    (hparam : (p:ℝ)/Q = α*|(τ:ℝ)|) :
    0 ≤ α*|(τ:ℝ)| ∧ α*|(τ:ℝ)| ≤ 1/2 := by
  constructor
  · exact mul_nonneg hα.le (abs_nonneg _)
  · have hr : (p:ℝ)/Q ≤ 1/2 := by
      have hc := (Rat.cast_le (K := ℝ)).2 (TaylorLengthWeights.ratio_range p Q hQ hp).2
      push_cast at hc
      exact hc
    rw [hparam] at hr
    exact hr

set_option maxHeartbeats 800000 in
/-- The real table polynomial approximates the independent true evolution.
The tail is derived, never a caller-supplied success law. -/
theorem hamiltonian_taylor_remainder (p Q K a n : ℕ) (hQ : 0 < Q) (hp : 2*p ≤ Q)
    (τ : ℚ) (H : Matrix (Reg n) (Reg n) ℂ)
    (α : ℝ) (hα : 0 < α) (hHnorm : ‖H‖ ≤ α)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ) (seed : Reg a)
    (hcorner : compress (encodingFiber seed) V (encodingFiber seed) = (α:ℂ)⁻¹ • H)
    (hparam : (p:ℝ)/Q = α*|(τ:ℝ)|) :
    ‖TaylorActualLCU.taylorTarget p Q K a n τ V seed -
      Qatlib.Concepts.QspSimulation.Achievability.hamiltonianEvolution H (τ:ℝ)‖ ≤
      2*(α*|(τ:ℝ)|)^(K+1)/((K+1).factorial:ℝ) := by
  rw [taylorTarget_eq_matrixPolynomial p Q K a n τ H α hα V seed hcorner hparam]
  have hr := parameter_range p Q hQ hp α hα τ hparam
  exact matrix_exp_remainder ((-Complex.I * ((τ:ℝ):ℂ)) • H)
    (α*|(τ:ℝ)|) K hr.1 (by linarith only [hr.2]) (generator_norm_le H α τ hHnorm)

/-- Both physical PREPARE error and true exponential truncation, with the
normalization-two factor already charged on the former. -/
noncomputable def totalError (α : ℝ) (τ : ℚ) (K k : ℕ) : ℝ :=
  4*(1/(2:ℝ)^k) + 2*(α*|(τ:ℝ)|)^(K+1)/((K+1).factorial:ℝ)

theorem totalError_nonneg (α : ℝ) (hα : 0 < α) (τ : ℚ) (K k : ℕ) :
    0 ≤ totalError α τ K k := by
  unfold totalError
  positivity

set_option maxHeartbeats 800000 in
/-- The same actual finite word, on its real clean initial frame, approximates
the true original-H evolution with 4δ plus the proved factorial remainder. -/
theorem actual_evolution_error (p Q K k a n : ℕ) (hQpos : 0 < Q)
    (hp : 2*p ≤ Q) (τ : ℚ) (H : Matrix (Reg n) (Reg n) ℂ)
    (α : ℝ) (hα : 0 < α) (hHnorm : ‖H‖ ≤ α)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Reg a × Reg n) ℂ)
    (Qsrc : Matrix (Physical (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n)
      (Physical (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n) ℂ)
    (hsrc : ∀ hK : 0 < K, Qsrc = portOracle
      (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n ⟨0,hK⟩ V)
    (seed : Reg a)
    (hcorner : compress (encodingFiber seed) V (encodingFiber seed) = (α:ℂ)⁻¹ • H)
    (hparam : (p:ℝ)/Q = α*|(τ:ℝ)|) :
    ‖(2:ℂ) • compress (initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed)
        (evaluate Qsrc (TaylorQueryInstructions.compile
          (TaylorActualLCU.instructions (TaylorWeightedPolynomial.lengthTable p Q K) k K a n τ)))
        (initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed) -
      Qatlib.Concepts.QspSimulation.Achievability.hamiltonianEvolution H (τ:ℝ)‖ ≤ totalError α τ K k := by
  have ha := TaylorActualLCU.actual_normalized_taylor_error p Q K k a n hQpos hp τ
    V hV Qsrc hsrc seed
  have ht := hamiltonian_taylor_remainder p Q K a n hQpos hp τ H α hα hHnorm
    V seed hcorner hparam
  let C := (2:ℂ) • compress
    (initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed)
    (evaluate Qsrc (TaylorQueryInstructions.compile
      (TaylorActualLCU.instructions (TaylorWeightedPolynomial.lengthTable p Q K) k K a n τ)))
    (initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed)
  let T := TaylorActualLCU.taylorTarget p Q K a n τ V seed
  let U := Qatlib.Concepts.QspSimulation.Achievability.hamiltonianEvolution H (τ:ℝ)
  change ‖C-U‖ ≤ totalError α τ K k
  calc
    ‖C-U‖ = ‖(C-T)+(T-U)‖ := by congr 1; abel
    _ ≤ ‖C-T‖ + ‖T-U‖ := norm_add_le _ _
    _ ≤ totalError α τ K k := add_le_add ha ht

set_option maxHeartbeats 800000 in
/-- A normalization-two BlockEncoding of the actual matrix exponential,
using the same finite implementation and the derived real initial frame. -/
theorem actual_scale_two_encoding (p Q K k a n : ℕ) (hQpos : 0 < Q)
    (hp : 2*p ≤ Q) (τ : ℚ) (H : Matrix (Reg n) (Reg n) ℂ)
    (α : ℝ) (hα : 0 < α) (hHnorm : ‖H‖ ≤ α)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Reg a × Reg n) ℂ)
    (Qsrc : Matrix (Physical (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n)
      (Physical (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n) ℂ)
    (hsrc : ∀ hK : 0 < K, Qsrc = portOracle
      (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n ⟨0,hK⟩ V)
    (seed : Reg a)
    (hcorner : compress (encodingFiber seed) V (encodingFiber seed) = (α:ℂ)⁻¹ • H)
    (hparam : (p:ℝ)/Q = α*|(τ:ℝ)|) :
    BlockEncoding (Qatlib.Concepts.QspSimulation.Achievability.hamiltonianEvolution H (τ:ℝ))
      (evaluate Qsrc (TaylorQueryInstructions.compile
        (TaylorActualLCU.instructions (TaylorWeightedPolynomial.lengthTable p Q K) k K a n τ)))
      (initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed)
      (initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed)
      2 (totalError α τ K k) := by
  refine ⟨TaylorActualLCU.actual_unitary (TaylorWeightedPolynomial.lengthTable p Q K)
      k K a n τ V hV Qsrc hsrc,
    TaylorActualLCU.initialFrame_isometry _ K a n seed,
    TaylorActualLCU.initialFrame_isometry _ K a n seed,
    by norm_num, totalError_nonneg α hα τ K k, ?_⟩
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), norm_sub_rev]
  exact actual_evolution_error p Q K k a n hQpos hp τ H α hα hHnorm
    V hV Qsrc hsrc seed hcorner hparam

set_option maxHeartbeats 800000 in
/-- The original Hermitian-H consumer: independent target unitarity, actual
normalization-two encoding, and same-word paid query/known-tag resources.
This does not assert that the truncated polynomial is unitary or that OAA,
readout, finite-alphabet synthesis, or original total costs have closed. -/
theorem actual_hamiltonian_consumer (p Q K k a n : ℕ) (hQpos : 0 < Q)
    (hp : 2*p ≤ Q) (τ : ℚ) (H : Matrix (Reg n) (Reg n) ℂ) (hH : H.IsHermitian)
    (α : ℝ) (hα : 0 < α) (hHnorm : ‖H‖ ≤ α)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Reg a × Reg n) ℂ)
    (Qsrc : Matrix (Physical (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n)
      (Physical (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n) ℂ)
    (hsrc : ∀ hK : 0 < K, Qsrc = portOracle
      (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n ⟨0,hK⟩ V)
    (seed : Reg a)
    (hcorner : compress (encodingFiber seed) V (encodingFiber seed) = (α:ℂ)⁻¹ • H)
    (hparam : (p:ℝ)/Q = α*|(τ:ℝ)|) :
    Qatlib.Concepts.QspSimulation.Achievability.hamiltonianEvolution H (τ:ℝ) ∈ Matrix.unitaryGroup (Reg n) ℂ ∧
      BlockEncoding (Qatlib.Concepts.QspSimulation.Achievability.hamiltonianEvolution H (τ:ℝ))
        (evaluate Qsrc (TaylorQueryInstructions.compile
          (TaylorActualLCU.instructions (TaylorWeightedPolynomial.lengthTable p Q K) k K a n τ)))
        (initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed)
        (initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed)
        2 (totalError α τ K k) ∧
      adjointQueryCount (TaylorQueryInstructions.compile
        (TaylorActualLCU.instructions (TaylorWeightedPolynomial.lengthTable p Q K) k K a n τ)) = K ∧
      adjointGateCount (TaylorQueryInstructions.compile
        (TaylorActualLCU.instructions (TaylorWeightedPolynomial.lengthTable p Q K) k K a n τ)) ≤
        2*(TaylorPreparationPlacement.instructions (TaylorWeightedPolynomial.lengthTable p Q K)
          k K a n).length +
          K*(1200*width (TaylorWeightedPolynomial.lengthTable p Q K)+604+6*a)+
            1200*width (TaylorWeightedPolynomial.lengthTable p Q K)+606 :=
  ⟨target_unitary H hH τ,
    actual_scale_two_encoding p Q K k a n hQpos hp τ H α hα hHnorm
      V hV Qsrc hsrc seed hcorner hparam,
    (TaylorActualLCU.compiled_resources (TaylorWeightedPolynomial.lengthTable p Q K) k K a n τ).1,
    (TaylorActualLCU.compiled_resources (TaylorWeightedPolynomial.lengthTable p Q K) k K a n τ).2⟩

end QuantumAlgorithmResearch.DenseHistory.TaylorHamiltonianPolynomial
