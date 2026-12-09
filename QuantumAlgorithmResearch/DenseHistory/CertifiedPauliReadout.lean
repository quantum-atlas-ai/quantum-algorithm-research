import QuantumAlgorithmResearch.DenseHistory.LocalPauliReadout
import QuantumAlgorithmResearch.DenseHistory.WeightedReadout
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath

/-! A certified coefficient table changes classical scores on the same actual
local Born law. Its bias and radius are derived before applying concentration
around the physical integral. The certificates are inputs here; producing a
certified dyadic table and charging its digital computation remain separate. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

open scoped Classical

variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]

omit [Fintype S] [DecidableEq S] in
private theorem pauliScore_sub (c d ct dt : S → ℝ) (o : Bool × (Bool × S)) :
    pauliScore ct dt o - pauliScore c d o =
      (if o.1 then -2 * (dt o.2.2 - d o.2.2) else 2 * (ct o.2.2 - c o.2.2)) *
        (if o.2.1 then -1 else 1) := by
  rcases o with ⟨a,z,s⟩
  cases a <;> simp only [pauliScore, Bool.false_eq_true, if_false, if_true] <;> ring

omit [Fintype S] [DecidableEq S] in
private theorem pauliScore_error (c d ct dt : S → ℝ) (τ : ℝ)
    (hc : ∀ s, |ct s - c s| ≤ τ) (hd : ∀ s, |dt s - d s| ≤ τ)
    (o : Bool × (Bool × S)) :
    |pauliScore ct dt o - pauliScore c d o| ≤ 2 * τ := by
  rw [pauliScore_sub, abs_mul]
  have hz : |if o.2.1 then (-1 : ℝ) else 1| = 1 := by
    cases o.2.1 <;> norm_num
  rw [hz, mul_one]
  by_cases ha : o.1
  · rw [if_pos ha, abs_mul]
    simpa only [abs_neg, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] using
      (mul_le_mul_of_nonneg_left (hd o.2.2) (show (0 : ℝ) ≤ 2 by norm_num))
  · rw [if_neg ha, abs_mul]
    simpa only [abs_of_pos (show (0 : ℝ) < 2 by norm_num)] using
      (mul_le_mul_of_nonneg_left (hc o.2.2) (show (0 : ℝ) ≤ 2 by norm_num))

/-- The actual local measurement law preserves the pointwise table-error bound. -/
theorem local_pauli_coefficient_bias (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E)))
    (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (c d ct dt : S → ℝ) (τ : ℝ) (hτ : 0 ≤ τ)
    (hc : ∀ s, |ct s - c s| ≤ τ) (hd : ∀ s, |dt s - d s| ≤ τ) :
    |(localPauliLaw ψ hψ).expect (pauliScore ct dt) -
      (localPauliLaw ψ hψ).expect (pauliScore c d)| ≤ 2 * τ := by
  change |weightedReadout (localPauliLaw ψ hψ).prob (pauliScore ct dt) -
    weightedReadout (localPauliLaw ψ hψ).prob (pauliScore c d)| ≤ 2 * τ
  have hδ : |2*τ| = 2*τ := abs_of_nonneg (by positivity)
  have hb := weighted_readout_uniform_error
    (localPauliLaw ψ hψ).prob (pauliScore ct dt) (pauliScore c d) (|2*τ|)
    (localPauliLaw ψ hψ).nonneg (localPauliLaw ψ hψ).sum_one
    (fun o => (pauliScore_error c d ct dt τ hc hd o).trans (le_abs_self _))
  simpa only [hδ] using hb

/-- A coefficient certificate inflates the two-quadrature radius by at most 2τ. -/
theorem pauli_coefficient_radius (c d ct dt : S → ℝ) (A τ : ℝ)
    (hA : 0 ≤ A) (hτ : 0 ≤ τ) (hcd : ∀ s, c s ^ 2 + d s ^ 2 ≤ A ^ 2)
    (hc : ∀ s, |ct s - c s| ≤ τ) (hd : ∀ s, |dt s - d s| ≤ τ) (s : S) :
    ct s ^ 2 + dt s ^ 2 ≤ (A + 2 * τ) ^ 2 := by
  let z : ℂ := ⟨c s, d s⟩
  let δz : ℂ := ⟨ct s-c s, dt s-d s⟩
  have hnorm_sq : ‖z‖ ^ 2 ≤ A^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    nlinarith [hcd s]
  have hnorm : ‖z‖ ≤ A := by
    nlinarith [norm_nonneg z]
  have hdelta : ‖δz‖ ≤ 2*τ := by
    apply (Complex.norm_le_abs_re_add_abs_im δz).trans
    dsimp [δz]
    linarith [hc s, hd s]
  have hsum : z + δz = (⟨ct s, dt s⟩ : ℂ) := by
    apply Complex.ext <;> dsimp [z, δz] <;> ring
  have happrox : ‖(⟨ct s, dt s⟩ : ℂ)‖ ≤ A+2*τ := by
    rw [← hsum]
    exact (norm_add_le z δz).trans (add_le_add hnorm hdelta)
  have hradius : 0 ≤ A+2*τ := by positivity
  have hsq : ‖(⟨ct s, dt s⟩ : ℂ)‖ ^ 2 ≤ (A+2*τ)^2 := by
    nlinarith [norm_nonneg (⟨ct s, dt s⟩ : ℂ)]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk] at hsq
  simpa only [pow_two] using hsq

/-- The same local Born records, scored with a certified approximate table,
estimate the original physical integral within the statistical plus bias budget. -/
theorem local_pauli_certified_integral_median_error
    (base : S × E → ℝ) (field : S → ℝ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (ct dt : S → ℝ)
    (T Δ ε τ : ℝ) (L M : ℕ) (hΔ : 0 < Δ) (hgap : ∀ s, Δ ≤ |field s|)
    (hL : 0 < L) (hM : 0 < M) (hε : 0 < ε) (hτ : 0 ≤ τ)
    (hc : ∀ s, |ct s - isingCosCoeff field T s| ≤ τ)
    (hd : ∀ s, |dt s - isingSinCoeff field T s| ≤ τ)
    (hsamples : 8 * (min |T| (1/Δ) + 2*τ)^2 ≤ (L : ℝ)*ε^2) :
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin M → Fin L → Bool × (Bool × S) =>
        ε+2*τ < |(localPauliLaw ψ hψ).medianOfMeans (pauliScore ct dt) ω -
          isingIntegral base (fun j => field j.1) ψ T|),
      ∏ m, (localPauliLaw ψ hψ).probOf (ω m)) ≤ 3^(M/2)/2^M := by
  let p := localPauliLaw ψ hψ
  let f := pauliScore ct dt
  let μ := p.expect f
  let J := isingIntegral base (fun j => field j.1) ψ T
  have hA : 0 ≤ min |T| (1/Δ) := le_min (abs_nonneg _) (by positivity)
  have hcoeff (s : S) : ct s^2 + dt s^2 ≤ (min |T| (1/Δ)+2*τ)^2 :=
    pauli_coefficient_radius (isingCosCoeff field T) (isingSinCoeff field T)
      ct dt (min |T| (1/Δ)) τ hA hτ
      (ising_coeff_radius_bound field T Δ hΔ hgap) hc hd s
  have hbias : |μ-J| ≤ 2*τ := by
    change |(localPauliLaw ψ hψ).expect (pauliScore ct dt) -
      isingIntegral base (fun j => field j.1) ψ T| ≤ 2*τ
    rw [← local_pauli_integral_mean base field ψ hψ T]
    exact local_pauli_coefficient_bias ψ hψ (isingCosCoeff field T)
      (isingSinCoeff field T) ct dt τ hτ hc hd
  have hvariance : p.variance f ≤ 2*(min |T| (1/Δ)+2*τ)^2 :=
    local_pauli_variance_bound ψ hψ ct dt (min |T| (1/Δ)+2*τ) hcoeff
  have hcentered :
      (∑ ω ∈ Finset.univ.filter
        (fun ω : Fin M → Fin L → Bool × (Bool × S) =>
          ε < |p.medianOfMeans f ω - μ|),
        ∏ m, p.probOf (ω m)) ≤ 3^(M/2)/2^M := by
    apply Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.median_of_means_concentration _ _ hL hM ε hε
    linarith
  have hsub :
      (Finset.univ.filter (fun ω : Fin M → Fin L → Bool × (Bool × S) =>
        ε+2*τ < |p.medianOfMeans f ω-J|)) ⊆
      (Finset.univ.filter (fun ω : Fin M → Fin L → Bool × (Bool × S) =>
        ε < |p.medianOfMeans f ω-μ|)) := by
    intro ω hω
    rw [Finset.mem_filter] at hω ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have htriangle : |p.medianOfMeans f ω-J| ≤
        |p.medianOfMeans f ω-μ|+|μ-J| := by
      have ht := abs_add_le (p.medianOfMeans f ω-μ) (μ-J)
      rw [show (p.medianOfMeans f ω-μ)+(μ-J) =
        p.medianOfMeans f ω-J by ring] at ht
      exact ht
    linarith [hω.2]
  apply (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_).trans hcentered
  intro ω _ _
  exact Finset.prod_nonneg (fun m _ =>
    Finset.prod_nonneg (fun i _ => p.nonneg (ω m i)))

end QuantumAlgorithmResearch.DenseHistory
