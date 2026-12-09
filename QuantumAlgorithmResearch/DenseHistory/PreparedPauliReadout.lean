import QuantumAlgorithmResearch.DenseHistory.CertifiedPauliReadout
import Qatlib.Concepts.MonteCarloMean.FinDistBounds.PureStateTV
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-! Preparation fidelity, certified score tables, and sampling error are
combined for the same local Pauli measurement and the original state's physical
integral. The probability law remains the actual gate/Born law. Its product
weights describe fresh independent records; this theorem does not construct a
state-preparation program or supply its fidelity certificate and cost. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

open scoped Classical

variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]

private theorem prepared_phaseSdag_unitary :
    phaseSdag ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  cases i <;> cases j <;>
    simp [phaseSdag, Matrix.mul_apply, Matrix.diagonal_apply]

private theorem prepared_fairPauliBasis_unitary (a : Bool) :
    fairPauliBasis a ∈ Matrix.unitaryGroup Bool ℂ := by
  cases a
  · exact hadamard_unitary
  · exact Submonoid.mul_mem _ hadamard_unitary prepared_phaseSdag_unitary

/-- Relabeling the rotated states into `Fin` lets the existing Type-zero TV
theorem serve arbitrary finite register universes without changing its API. -/
private theorem prepared_unitary_born_tv {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (ψ φ : Qatlib.Foundations.PureStateMath.QState I) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (hφ : Qatlib.Foundations.PureStateMath.Normalized φ) :
    (1/2 : ℝ) * ∑ j : I, |BornProb (ApplyGate U ψ) j - BornProb (ApplyGate U φ) j| ≤
      Real.sqrt (1 - ‖Qatlib.Foundations.PureStateMath.Inner ψ φ‖ ^ 2) := by
  let e := Fintype.equivFin I
  have h := pureState_born_tv_le_sqrt_fidelity
    (1 : Matrix (Fin (Fintype.card I)) (Fin (Fintype.card I)) ℂ)
    (Submonoid.one_mem _)
    (relabelState e (ApplyGate U ψ)) (relabelState e (ApplyGate U φ))
    (normalized_relabelState e (normalized_applyGate hU hψ))
    (normalized_relabelState e (normalized_applyGate hU hφ))
  simp only [applyGate_one, inner_relabelState, inner_applyGate hU,
    bornProb_relabelState] at h
  have hsum :
      (∑ j : Fin (Fintype.card I),
        |BornProb (ApplyGate U ψ) (e.symm j) - BornProb (ApplyGate U φ) (e.symm j)|) =
      ∑ j : I, |BornProb (ApplyGate U ψ) j - BornProb (ApplyGate U φ) j| :=
    e.symm.sum_comp (fun j => |BornProb (ApplyGate U ψ) j - BornProb (ApplyGate U φ) j|)
  rw [hsum] at h
  exact h

private theorem prepared_fair_pauli_l1 (ψ φ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E)))
    (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (hφ : Qatlib.Foundations.PureStateMath.Normalized φ) :
    (∑ o, |(fairPauliLaw ψ hψ).prob o - (fairPauliLaw φ hφ).prob o|) ≤
      2 * Real.sqrt (1 - ‖Qatlib.Foundations.PureStateMath.Inner ψ φ‖ ^ 2) := by
  have haxis (a : Bool) :
      (∑ j : Bool × (S × E),
        |(fairPauliLaw ψ hψ).prob (a,j) - (fairPauliLaw φ hφ).prob (a,j)|) ≤
        Real.sqrt (1 - ‖Qatlib.Foundations.PureStateMath.Inner ψ φ‖ ^ 2) := by
    calc
      _ = (1/2 : ℝ) * ∑ j : Bool × (S × E),
          |BornProb (fairPauliState a ψ) j - BornProb (fairPauliState a φ) j| := by
        simp only [fairPauliLaw]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [← sub_div, abs_div]
        norm_num <;> ring
      _ ≤ _ := by
        exact prepared_unitary_born_tv
          (TensorGate (fairPauliBasis a) (1 : Matrix (S × E) (S × E) ℂ))
          (tensorGate_unitary (prepared_fairPauliBasis_unitary a) (Submonoid.one_mem _))
          ψ φ hψ hφ
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  linarith [haxis false, haxis true]

/-- Fairly mixing the actual X/Y basis changes and forgetting the environment
cannot increase the preparation L1 error beyond twice the pure-state TV bound. -/
theorem local_pauli_preparation_l1 (ψ φ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E)))
    (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (hφ : Qatlib.Foundations.PureStateMath.Normalized φ) :
    (∑ o, |(localPauliLaw ψ hψ).prob o - (localPauliLaw φ hφ).prob o|) ≤
      2 * Real.sqrt (1 - ‖Qatlib.Foundations.PureStateMath.Inner ψ φ‖ ^ 2) := by
  calc
    _ = ∑ o : Bool × (Bool × S),
        |∑ e : E, ((fairPauliLaw ψ hψ).prob (o.1,(o.2.1,(o.2.2,e))) -
          (fairPauliLaw φ hφ).prob (o.1,(o.2.1,(o.2.2,e))))| := by
      simp only [localPauliLaw, Finset.sum_sub_distrib]
    _ ≤ ∑ o : Bool × (Bool × S),
        ∑ e : E, |(fairPauliLaw ψ hψ).prob (o.1,(o.2.1,(o.2.2,e))) -
          (fairPauliLaw φ hφ).prob (o.1,(o.2.1,(o.2.2,e)))| := by
      exact Finset.sum_le_sum (fun o _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ o : Bool × (Bool × (S × E)),
        |(fairPauliLaw ψ hψ).prob o - (fairPauliLaw φ hφ).prob o| := by
      simp only [Fintype.sum_prod_type]
    _ ≤ _ := prepared_fair_pauli_l1 ψ φ hψ hφ

omit [Fintype S] [DecidableEq S] in
private theorem prepared_pauli_score_abs (c d : S → ℝ) (A : ℝ)
    (hA : 0 ≤ A) (hcd : ∀ s, c s ^ 2 + d s ^ 2 ≤ A ^ 2)
    (o : Bool × (Bool × S)) : |pauliScore c d o| ≤ 2*A := by
  have hc : |c o.2.2| ≤ A := by
    nlinarith [hcd o.2.2, sq_nonneg (d o.2.2), sq_abs (c o.2.2)]
  have hd : |d o.2.2| ≤ A := by
    nlinarith [hcd o.2.2, sq_nonneg (c o.2.2), sq_abs (d o.2.2)]
  rcases o with ⟨a,z,s⟩
  cases a <;> cases z <;> norm_num [pauliScore, abs_mul] at * <;> linarith

/-- The score has absolute value at most 2A, so the actual preparation
fidelity certificate bounds its expectation bias by the conservative 4Aδ. -/
theorem local_pauli_preparation_bias (ψ φ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E)))
    (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (hφ : Qatlib.Foundations.PureStateMath.Normalized φ) (c d : S → ℝ) (A δ : ℝ)
    (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hcd : ∀ s, c s ^ 2 + d s ^ 2 ≤ A ^ 2)
    (hfidelity : Real.sqrt (1 - ‖Qatlib.Foundations.PureStateMath.Inner ψ φ‖ ^ 2) ≤ δ) :
    |(localPauliLaw φ hφ).expect (pauliScore c d) -
      (localPauliLaw ψ hψ).expect (pauliScore c d)| ≤ 4 * A * δ := by
  let p := localPauliLaw ψ hψ
  let q := localPauliLaw φ hφ
  let f := pauliScore c d
  have hl1 : (∑ o, |p.prob o - q.prob o|) ≤ 2*δ := by
    exact (local_pauli_preparation_l1 ψ φ hψ hφ).trans
      (mul_le_mul_of_nonneg_left hfidelity (by norm_num))
  change |(∑ o, q.prob o * f o) - ∑ o, p.prob o * f o| ≤ 4*A*δ
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ o, |q.prob o * f o - p.prob o * f o| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ o, |p.prob o - q.prob o| * |f o| := by
      apply Finset.sum_congr rfl
      intro o _
      rw [← sub_mul, abs_mul, abs_sub_comm]
    _ ≤ ∑ o, |p.prob o - q.prob o| * (2*A) := by
      apply Finset.sum_le_sum
      intro o _
      exact mul_le_mul_of_nonneg_left (prepared_pauli_score_abs c d A hA hcd o)
        (abs_nonneg _)
    _ = (∑ o, |p.prob o - q.prob o|) * (2*A) := by rw [Finset.sum_mul]
    _ ≤ (2*δ)*(2*A) := mul_le_mul_of_nonneg_right hl1 (by positivity)
    _ = 4*A*δ := by ring

/-- The product law of actual prepared-state local records estimates the
original-state integral with sampling, table, and preparation error budgets. -/
theorem local_pauli_prepared_certified_integral_median_error
    (base : S × E → ℝ) (field : S → ℝ)
    (ψ φ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (hφ : Qatlib.Foundations.PureStateMath.Normalized φ)
    (ct dt : S → ℝ) (T Δ ε τ δ : ℝ) (L M : ℕ)
    (hΔ : 0 < Δ) (hgap : ∀ s, Δ ≤ |field s|)
    (hL : 0 < L) (hM : 0 < M) (hε : 0 < ε) (hτ : 0 ≤ τ) (hδ : 0 ≤ δ)
    (hfidelity : Real.sqrt (1 - ‖Qatlib.Foundations.PureStateMath.Inner ψ φ‖ ^ 2) ≤ δ)
    (hc : ∀ s, |ct s - isingCosCoeff field T s| ≤ τ)
    (hd : ∀ s, |dt s - isingSinCoeff field T s| ≤ τ)
    (hsamples : 8 * (min |T| (1/Δ) + 2*τ)^2 ≤ (L : ℝ)*ε^2) :
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin M → Fin L → Bool × (Bool × S) =>
        ε + 2*τ + 4*(min |T| (1/Δ) + 2*τ)*δ <
          |(localPauliLaw φ hφ).medianOfMeans (pauliScore ct dt) ω -
            isingIntegral base (fun j => field j.1) ψ T|),
      ∏ m, (localPauliLaw φ hφ).probOf (ω m)) ≤ 3^(M/2)/2^M := by
  let p := localPauliLaw φ hφ
  let f := pauliScore ct dt
  let μ := p.expect f
  let ν := (localPauliLaw ψ hψ).expect f
  let J := isingIntegral base (fun j => field j.1) ψ T
  let A := min |T| (1/Δ) + 2*τ
  have hA0 : 0 ≤ min |T| (1/Δ) := le_min (abs_nonneg _) (by positivity)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hcoeff (s : S) : ct s^2 + dt s^2 ≤ A^2 :=
    pauli_coefficient_radius (isingCosCoeff field T) (isingSinCoeff field T)
      ct dt (min |T| (1/Δ)) τ hA0 hτ
      (ising_coeff_radius_bound field T Δ hΔ hgap) hc hd s
  have hprep : |μ-ν| ≤ 4*A*δ :=
    local_pauli_preparation_bias ψ φ hψ hφ ct dt A δ hA hδ hcoeff hfidelity
  have htable : |ν-J| ≤ 2*τ := by
    change |(localPauliLaw ψ hψ).expect (pauliScore ct dt) -
      isingIntegral base (fun j => field j.1) ψ T| ≤ 2*τ
    rw [← local_pauli_integral_mean base field ψ hψ T]
    exact local_pauli_coefficient_bias ψ hψ (isingCosCoeff field T)
      (isingSinCoeff field T) ct dt τ hτ hc hd
  have hbias : |μ-J| ≤ 2*τ+4*A*δ := by
    have ht := abs_add_le (μ-ν) (ν-J)
    rw [show (μ-ν)+(ν-J) = μ-J by ring] at ht
    linarith
  have hvariance : p.variance f ≤ 2*A^2 :=
    local_pauli_variance_bound φ hφ ct dt A hcoeff
  have hcentered :
      (∑ ω ∈ Finset.univ.filter
        (fun ω : Fin M → Fin L → Bool × (Bool × S) =>
          ε < |p.medianOfMeans f ω-μ|),
        ∏ m, p.probOf (ω m)) ≤ 3^(M/2)/2^M := by
    apply Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.median_of_means_concentration _ _ hL hM ε hε
    change 8*A^2 ≤ (L : ℝ)*ε^2 at hsamples
    linarith
  have hsub :
      (Finset.univ.filter (fun ω : Fin M → Fin L → Bool × (Bool × S) =>
        ε+2*τ+4*A*δ < |p.medianOfMeans f ω-J|)) ⊆
      (Finset.univ.filter (fun ω : Fin M → Fin L → Bool × (Bool × S) =>
        ε < |p.medianOfMeans f ω-μ|)) := by
    intro ω hω
    rw [Finset.mem_filter] at hω ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have ht := abs_add_le (p.medianOfMeans f ω-μ) (μ-J)
    rw [show (p.medianOfMeans f ω-μ)+(μ-J) = p.medianOfMeans f ω-J by ring] at ht
    linarith [hω.2]
  apply (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_).trans hcentered
  intro ω _ _
  exact Finset.prod_nonneg (fun m _ =>
    Finset.prod_nonneg (fun i _ => p.nonneg (ω m i)))

end QuantumAlgorithmResearch.DenseHistory
