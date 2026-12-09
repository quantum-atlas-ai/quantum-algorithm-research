module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralProfileMass
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HermitianLogModel
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! The actual input FFT supplies the normalized floored defect samples. The
same downstream calls return the coefficients compared by the analytic kernel.
No factor or accuracy certificate is supplied as an algorithm input.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped BigOperators

/-- Padding the literal input evaluates precisely the original polynomial. -/
theorem general_floor_input_samples (d k : ℕ) (p : Fin (d + 1) → ℂ)
    (hfit : d + 1 ≤ 2 ^ k) (j : Fin (2 ^ k)) :
    (generalFloorRun p 0 k).inputSamples j =
      (generalFloorInput p).eval
        ((Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)) ^ j.val) := by
  classical
  let N := 2 ^ k
  let ω := Complex.exp ((2 * Real.pi / (N : ℕ) : ℝ) * Complex.I)
  let q : ℕ → ℂ := fun l => p (Fin.ofNat (d + 1) l)
  change (radixTwoPositiveFourier k (generalFloorInputBins p k)).1 j =
    (generalFloorInput p).eval (ω ^ j.val)
  rw [radixTwoPositiveFourier_root_semantics]
  have hq (i : Fin (d + 1)) : q i.val = p i := by
    apply congrArg p
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.isLt
  have hsum : (∑ l : Fin N, generalFloorInputBins p k l * ω ^ (j.val * l.val)) =
      ∑ l : Fin N, if l.val < d + 1 then q l.val * (ω ^ j.val) ^ l.val else 0 := by
    apply Finset.sum_congr rfl
    intro l _
    unfold generalFloorInputBins
    by_cases hl : l.val < d + 1
    · rw [dif_pos hl, if_pos hl, pow_mul]
      congr 1
      apply congrArg p
      apply Fin.ext
      exact (Nat.mod_eq_of_lt hl).symm
    · simp [hl]
  rw [hsum]
  have hrange : (Finset.range N).filter (fun l => l < d + 1) = Finset.range (d + 1) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    dsimp only [N] at hfit ⊢
    omega
  calc
    _ = ∑ l ∈ Finset.range N, if l < d + 1 then q l * (ω ^ j.val) ^ l else 0 :=
      Fin.sum_univ_eq_sum_range _ N
    _ = ∑ l ∈ Finset.range (d + 1), q l * (ω ^ j.val) ^ l := by
      rw [← Finset.sum_filter, hrange]
    _ = ∑ i : Fin (d + 1), p i * (ω ^ j.val) ^ i.val := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp_rw [hq]
    _ = (generalFloorInput p).eval (ω ^ j.val) :=
      (laurentCoefficientPolynomial_eval p (ω ^ j.val)).symm

/-- The normalization and floor samples belong to this input FFT execution. -/
theorem general_floor_profile_samples (d k : ℕ) (p : Fin (d + 1) → ℂ) (η : ℝ)
    (hfit : d + 1 ≤ 2 ^ k) (j : Fin (2 ^ k)) :
    (generalFloorRun p η k).profileSamples j =
      complexLaurentEval (generalFloorProfile p η)
        ((Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)) ^ j.val) := by
  let ω := Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)
  have hz : ‖ω ^ j.val‖ = 1 := by rw [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [general_floor_profile_circle p η (ω ^ j.val) hz]
  change (((1 + η - Complex.normSq ((generalFloorRun p 0 k).inputSamples j)) /
    generalFloorScale p : ℝ) : ℂ) = _
  rw [general_floor_input_samples d k p hfit j, Complex.normSq_eq_norm_sq]

/-- The actual fourth FFT coefficients, including the actual restoration scale,
are the same coefficients used by the generic Hermitian accuracy theorem. -/
theorem general_floor_coefficients_correct (d k : ℕ) (p : Fin (d + 1) → ℂ) (η : ℝ)
    (hfit : d + 1 ≤ 2 ^ k) :
    (generalFloorRun p η k).coefficients =
      fun j => ((Real.sqrt (generalFloorScale p) : ℝ) : ℂ) *
        hermitianProfileFFT (generalFloorProfile p η) k j := by
  let ω := Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)
  let L : Fin (2 ^ k) → ℂ := fun l => ((Real.log ((generalFloorRun p η k).profileSamples l).re : ℝ) : ℂ)
  let A : Fin (2 ^ k) → ℂ := fun l =>
    ((Real.log (complexLaurentEval (generalFloorProfile p η) (ω ^ l.val)).re : ℝ) : ℂ)
  have hlog : L = A := by
    funext l
    dsimp only [L, A]
    rw [general_floor_profile_samples d k p η hfit l]
  funext j
  change ((Real.sqrt (generalFloorScale p) : ℝ) : ℂ) *
    (radixTwoNormalisedFourier k (fun l => Complex.exp ((sampleHalfProjectionRun k L).1 l))).1 j = _
  rw [hlog]
  rfl

/-- The output uses that very returned array; restoring the budget scale
commutes with finite polynomial coefficient assembly. -/
theorem general_floor_output_correct (d k : ℕ) (p : Fin (d + 1) → ℂ) (η : ℝ)
    (hfit : d + 1 ≤ 2 ^ k) :
    generalFloorOutput p η k =
      C ((Real.sqrt (generalFloorScale p) : ℝ) : ℂ) *
        hermitianProfileFFTOutput (generalFloorProfile p η) k := by
  unfold generalFloorOutput hermitianProfileFFTOutput
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [general_floor_coefficients_correct d k p η hfit]
  simp only [Polynomial.C_mul, mul_assoc]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
