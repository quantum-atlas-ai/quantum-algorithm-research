import Qatlib.Concepts.CoherentSim.FactorialTaylor.FactorialTaylorSimulation
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.CStarAlgebra.Matrix
open Qatlib.Concepts.CoherentSim.FactorialTaylor

/-!
Real Banach-algebra Taylor bounds, with their actual real-matrix L2 consumers.
The finite polynomial is the first N terms of the exponential series itself.
The proof follows the series argument of TaylorHamiltonianPolynomial's complex
matrix remainder, using the same public factorialTaylor_tail scalar bound.
The real result cannot be obtained by merely changing that complex theorem's
matrix scalar type, so the short series argument is given over a real algebra.

For norm(A) <= 1/2, N=p+2 gives a tail at most 1/(2*2^p). The same N and
bound hold uniformly for t*A, 0<=t<=1. No skew-symmetry, nonempty index type,
norm(identity)=1, integral formula, ODE semantics, rounding or bootstrap law
is assumed or asserted.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaRealTaylor

open scoped Classical BigOperators Matrix.Norms.L2Operator

section RealBanachAlgebra

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- Exactly N terms, including the actual degree-zero coefficient when N>0. -/
noncomputable def taylorSum (A : B) (N : ℕ) : B :=
  ∑ r ∈ Finset.range N, ((r.factorial : ℝ)⁻¹) • A^r

/-- A real-algebra remainder derived from the convergent exponential series.
Only positive powers are bounded, so no NormOneClass premise is needed. -/
theorem exp_taylor_remainder (A : B) (r : ℝ) (K : ℕ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hA : ‖A‖ ≤ r) :
    ‖NormedSpace.exp A-taylorSum A (K+1)‖ ≤
      2*r^(K+1)/((K+1).factorial : ℝ) := by
  let f : ℕ → B := fun n => ((n.factorial : ℝ)⁻¹) • A^n
  have hf : Summable f := NormedSpace.expSeries_summable' (𝕂 := ℝ) A
  have hfn : Summable (fun n => ‖f n‖) :=
    NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) A
  have ht : ∑' n, f n=NormedSpace.exp A :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).tsum_eq
  have htail : NormedSpace.exp A-∑ n ∈ Finset.range (K+1), f n=
      ∑' n, f (n+(K+1)) := by
    have hs := hf.sum_add_tsum_nat_add (K+1)
    rw [ht] at hs
    exact (eq_sub_of_add_eq' hs).symm
  have hterm : ∀ n, 0 < n → ‖f n‖ ≤ r^n/(n.factorial : ℝ) := by
    intro n hn
    calc
      ‖f n‖ = (n.factorial : ℝ)⁻¹*‖A^n‖ := by
        simp [f,norm_smul,norm_inv]
      _ ≤ (n.factorial : ℝ)⁻¹*‖A‖^n :=
        mul_le_mul_of_nonneg_left (norm_pow_le' A hn) (by positivity)
      _ ≤ (n.factorial : ℝ)⁻¹*r^n :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg A) hA n) (by positivity)
      _ = r^n/(n.factorial : ℝ) := by rw [div_eq_mul_inv]; ring
  have hn : Summable (fun n => ‖f (n+(K+1))‖) :=
    (summable_nat_add_iff _).2 hfn
  have hscalar := Qatlib.Concepts.CoherentSim.FactorialTaylor.factorialTaylor_tail r K hr0 hr1
  have hg : Summable (fun n : ℕ => r^(n+(K+1))/((n+(K+1)).factorial : ℝ)) := by
    simpa only [Nat.add_comm] using hscalar.1
  change ‖NormedSpace.exp A-∑ n ∈ Finset.range (K+1), f n‖ ≤ _
  rw [htail]
  calc
    ‖∑' n, f (n+(K+1))‖ ≤ ∑' n, ‖f (n+(K+1))‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n, r^(n+(K+1))/((n+(K+1)).factorial : ℝ) :=
      hn.tsum_le_tsum (fun n => hterm _ (by omega)) hg
    _ ≤ 2*r^(K+1)/((K+1).factorial : ℝ) := by
      simpa only [Nat.add_comm] using hscalar.2

/-- The p+2-term schedule gives the required dyadic tail, including p=0. -/
theorem exp_taylor_half (A : B) (p : ℕ) (hA : ‖A‖ ≤ 1/2) :
    ‖NormedSpace.exp A-taylorSum A (p+2)‖ ≤ 1/(2*(2 : ℝ)^p) := by
  have h := exp_taylor_remainder A (1/2) (p+1) (by norm_num) (by norm_num) hA
  have hfac : (1 : ℝ) ≤ ((p+2).factorial : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.factorial_pos (p+2)))
  have hdyadic : 2*(1/2 : ℝ)^(p+2)=1/(2*(2 : ℝ)^p) := by
    rw [pow_add,one_div_pow,div_mul_eq_div_mul_one_div]
    norm_num; ring
  calc
    ‖NormedSpace.exp A-taylorSum A (p+2)‖ ≤
        2*(1/2 : ℝ)^(p+2)/((p+2).factorial : ℝ) := by
      simpa only [show p+1+1=p+2 by omega] using h
    _ ≤ 2*(1/2 : ℝ)^(p+2) := div_le_self (by positivity) hfac
    _ = 1/(2*(2 : ℝ)^p) := hdyadic

/-- Uniformity on the full closed unit interval uses the same finite cutoff. -/
theorem exp_taylor_half_uniform (A : B) (p : ℕ) (hA : ‖A‖ ≤ 1/2)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖NormedSpace.exp (t • A)-taylorSum (t • A) (p+2)‖ ≤ 1/(2*(2 : ℝ)^p) := by
  apply exp_taylor_half
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht0]
  calc
    t*‖A‖ ≤ 1*‖A‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg A)
    _ ≤ 1/2 := by simpa only [one_mul] using hA

end RealBanachAlgebra

section RealMatrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Actual real-matrix L2 operator norm, rather than an entrywise matrix norm. -/
theorem matrix_exp_remainder (A : Matrix I I ℝ) (r : ℝ) (K : ℕ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hA : ‖A‖ ≤ r) :
    ‖NormedSpace.exp A-
      ∑ l ∈ Finset.range (K+1), ((l.factorial : ℝ)⁻¹) • A^l‖ ≤
        2*r^(K+1)/((K+1).factorial : ℝ) :=
  exp_taylor_remainder A r K hr0 hr1 hA

/-- Real matrix exponential versus the actual p+2-term finite sum. -/
theorem matrix_exp_half (A : Matrix I I ℝ) (p : ℕ) (hA : ‖A‖ ≤ 1/2) :
    ‖NormedSpace.exp A-
      ∑ r ∈ Finset.range (p+2), ((r.factorial : ℝ)⁻¹) • A^r‖ ≤
        1/(2*(2 : ℝ)^p) :=
  exp_taylor_half A p hA

/-- One finite p+2 cutoff uniformly controls every t in [0,1]. -/
theorem matrix_exp_half_uniform (A : Matrix I I ℝ) (p : ℕ) (hA : ‖A‖ ≤ 1/2)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖NormedSpace.exp (t • A)-
      ∑ r ∈ Finset.range (p+2), ((r.factorial : ℝ)⁻¹) • (t • A)^r‖ ≤
        1/(2*(2 : ℝ)^p) :=
  exp_taylor_half_uniform A p hA t ht0 ht1

end RealMatrix

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaRealTaylor
