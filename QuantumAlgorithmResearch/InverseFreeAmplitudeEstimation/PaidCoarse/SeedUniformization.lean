import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PaidCoarse.SeedQuadrature
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.Floor.Ring
import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardHybrid.PaidCoarse.ObservedRisk
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-!
# Uniform replication of actual finite seed programs

Integer counts approximate a fixed finite seed distribution from above in every
[0,4] payoff at once. Replication changes only the known classical table: a run
selects one uniform index and executes its original program. The table is fixed
before the unknown unitary, and all programs retain the original syntax cap.

The source-grid consumer combines this step with finite weighted quadrature.
Its integrability premise remains an obligation of the actual source model.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PaidCoarse
open Qatlib Matrix
open scoped Classical ComplexOrder Matrix.Norms.L2Operator

/-- Actual Born masses are nonnegative and sum to one on density inputs. -/
theorem observed_projective_risk_bounds {d : ℕ} (U : Operator d)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (P : ObservedCircuit (Fin d)) (hP : observedWellFormed P)
    (ρ : Operator d) (hρ : IsDensityOperator ρ)
    (decode : List (ℕ × ℕ) → Matrix.unitaryGroup (Fin d) ℂ) :
    0 ≤ observedProjectiveRisk U P ρ decode ∧ observedProjectiveRisk U P ρ decode ≤ 4 := by
  rw [observedProjectiveRisk, Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation_eq_instrument U hU P hP]
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg
      (instrumentProb_nonneg _ hρ.1 i) (projectiveRecordLoss_bounds U hU decode _).1
  · calc
      _ ≤ ∑ i, instrumentProb (observedInstrument U hU P hP) ρ i * 4 := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (projectiveRecordLoss_bounds U hU decode _).2
          (instrumentProb_nonneg _ hρ.1 i)
      _ = 4 := by rw [← Finset.sum_mul, sum_instrumentProb_isDensityOperator _ hρ, one_mul]

private theorem rounded_counts {J : Type} [Fintype J] [DecidableEq J] (p : FinDist J) (M : ℕ) :
    ∃ c : J → ℕ, (∑ j, c j) = M ∧ ∀ f : J → ℝ,
      (∀ j, 0 ≤ f j ∧ f j ≤ 4) →
      (∑ j, (c j : ℝ) * f j) ≤ (M : ℝ) * (∑ j, p.prob j * f j) + 4 * Fintype.card J := by
  have hne : Nonempty J := by
    by_contra h
    haveI : IsEmpty J := not_nonempty_iff.mp h
    have hsum := p.sum_one
    simp at hsum
  let j₀ : J := Classical.choice hne
  let q : J → ℕ := fun j => Nat.floor ((M : ℝ) * p.prob j)
  have hq (j : J) : (q j : ℝ) ≤ (M : ℝ) * p.prob j :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (p.nonneg j))
  have hsumq : (∑ j, q j) ≤ M := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hq j)
    rw [← Nat.cast_sum, ← Finset.mul_sum, p.sum_one, mul_one] at hh
    exact_mod_cast hh
  let r := M - ∑ j, q j
  have hr : (r : ℝ) ≤ Fintype.card J := by
    have hh := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => (Nat.lt_floor_add_one ((M : ℝ) * p.prob j)).le)
    rw [← Finset.mul_sum, p.sum_one, mul_one, Finset.sum_add_distrib] at hh
    simp only [← Nat.cast_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hh
    dsimp [r]
    rw [Nat.cast_sub hsumq]
    linarith
  let c : J → ℕ := fun j => q j + if j = j₀ then r else 0
  have hcsum : ∑ j, c j = M := by
    simp only [c, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact Nat.add_sub_of_le hsumq
  refine ⟨c, hcsum, ?_⟩
  intro f hf
  have hsplit : (∑ j, (c j : ℝ) * f j) = (∑ j, (q j : ℝ) * f j) + (r : ℝ) * f j₀ := by
    simp only [c, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hsplit]
  have hfirst : (∑ j, (q j : ℝ) * f j) ≤ (M : ℝ) * (∑ j, p.prob j * f j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hq j) (hf j).1
  have hlast : (r : ℝ) * f j₀ ≤ 4 * Fintype.card J := by
    have hh := mul_le_mul_of_nonneg_left (hf j₀).2 (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
    nlinarith
  linarith

/-- Uniform selection of a nonempty finite seed multiset. -/
noncomputable def uniformSeedDist (M : ℕ) (hM : 0 < M) : FinDist (Fin M) where
  prob _ := 1 / (M : ℝ)
  nonneg _ := by positivity
  sum_one := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hne : (M : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hM
    field_simp

private theorem count_seed_table {J : Type} [Fintype J] (M : ℕ) (hM : 0 < M)
    (c : J → ℕ) (hc : (∑ j, c j) = M) :
    ∃ seed : Fin M → J, ∀ f : J → ℝ,
      (∑ i, (uniformSeedDist M hM).prob i * f (seed i)) =
        (∑ j, (c j : ℝ) * f j) / M := by
  have hcard : Fintype.card (Σ j, Fin (c j)) = M := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using hc
  let e : (Σ j, Fin (c j)) ≃ Fin M := Fintype.equivFinOfCardEq hcard
  refine ⟨fun i => (e.symm i).1, ?_⟩
  intro f
  have hs : (∑ i : Fin M, f (e.symm i).1) = ∑ j, (c j : ℝ) * f j := by
    calc
      _ = ∑ k : (Σ j, Fin (c j)), f k.1 :=
        Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
      _ = _ := by
        rw [Fintype.sum_sigma]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (∑ i, (1 / (M : ℝ)) * f (e.symm i).1) = _
  rw [← Finset.mul_sum, hs]
  ring

private theorem uniform_table_upper {J : Type} [Fintype J] [DecidableEq J]
    (p : FinDist J) (η : ℝ) (hη : 0 < η) :
    ∃ (M : ℕ) (hM : 0 < M) (seed : Fin M → J), ∀ f : J → ℝ,
      (∀ j, 0 ≤ f j ∧ f j ≤ 4) →
      (∑ i, (uniformSeedDist M hM).prob i * f (seed i)) ≤ (∑ j, p.prob j * f j) + η := by
  obtain ⟨M, hlarge⟩ := exists_nat_gt (4 * (Fintype.card J : ℝ) / η)
  have hM : 0 < M := by
    have hh : (0 : ℝ) ≤ 4 * (Fintype.card J : ℝ) / η := by positivity
    exact_mod_cast lt_of_le_of_lt hh hlarge
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨c, hc, hbound⟩ := rounded_counts p M
  obtain ⟨seed, hseed⟩ := count_seed_table M hM c hc
  refine ⟨M, hM, seed, ?_⟩
  intro f hf
  rw [hseed f]
  have he : 4 * (Fintype.card J : ℝ) / M < η := by
    apply (div_lt_iff₀ hMr).mpr
    have hh := (div_lt_iff₀ hη).mp hlarge
    nlinarith
  apply (div_le_iff₀ hMr).mpr
  have hh := hbound f hf
  have hh' := (div_lt_iff₀ hMr).mp he
  nlinarith

/-- One uniform multiset approximates a fixed weighted program family for all
unknown unitaries simultaneously, retaining every selected program cap. -/
theorem finite_seed_uniform_risk_upper {J : Type} [Fintype J] [DecidableEq J]
    {d : ℕ} (p : FinDist J) (P : J → ObservedCircuit (Fin d))
    (hP : ∀ j, observedWellFormed (P j))
    (decode : J → List (ℕ × ℕ) → Matrix.unitaryGroup (Fin d) ℂ)
    (ρ : Operator d) (hρ : IsDensityOperator ρ)
    (N : ℕ) (hN : ∀ j, observedQueryBudget (P j) ≤ N)
    (η : ℝ) (hη : 0 < η) :
    ∃ (M : ℕ) (hM : 0 < M) (seed : Fin M → J),
      (∀ i, observedQueryBudget (P (seed i)) ≤ N) ∧
      ∀ (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ),
        finiteSeedRisk (uniformSeedDist M hM) (fun i => P (seed i)) (fun i => hP (seed i))
          (fun i => decode (seed i)) U hU ρ ≤ finiteSeedRisk p P hP decode U hU ρ + η := by
  obtain ⟨M, hM, seed, hs⟩ := uniform_table_upper p η hη
  refine ⟨M, hM, seed, fun i => hN (seed i), ?_⟩
  intro U hU
  rw [finite_seed_risk_eq_average, finite_seed_risk_eq_average]
  exact hs _ (fun j => observed_projective_risk_bounds U hU (P j) (hP j) ρ hρ (decode j))

open MeasureTheory
/-- One uniform finite seed multiset gives a simultaneous source-grid upper
approximation with no runtime continuous randomness or added oracle calls. -/
theorem finite_source_grid_uniform_upper {S T : Type} [MeasurableSpace S] [Fintype T]
    {d : ℕ} (μ : Measure S) [IsProbabilityMeasure μ]
    (P : S → ObservedCircuit (Fin d)) (hP : ∀ s, observedWellFormed (P s))
    (decode : S → List (ℕ × ℕ) → Matrix.unitaryGroup (Fin d) ℂ)
    (ρ : Operator d) (hρ : IsDensityOperator ρ)
    (N : ℕ) (hN : ∀ s, observedQueryBudget (P s) ≤ N)
    (targets : T → Matrix.unitaryGroup (Fin d) ℂ)
    (hF : Integrable (fun s => fun t => observedProjectiveRisk (targets t) (P s) ρ (decode s)) μ)
    (η : ℝ) (hη : 0 < η) :
    ∃ (M : ℕ) (hM : 0 < M) (seed : Fin M → S),
      (∀ i, observedQueryBudget (P (seed i)) ≤ N) ∧ ∀ t,
        finiteSeedRisk (uniformSeedDist M hM) (fun i => P (seed i)) (fun i => hP (seed i))
          (fun i => decode (seed i)) (targets t) (targets t).property ρ ≤
          (∫ j, (fun t => observedProjectiveRisk (targets t) (P j) ρ (decode j)) ∂μ) t + η := by
  obtain ⟨s, p, hs⟩ := finite_source_grid_risk_approx μ P hP decode ρ targets hF
    (η / 2) (by positivity)
  obtain ⟨M, hM, seed, hcap, hu⟩ := finite_seed_uniform_risk_upper p (fun j => P j)
    (fun j => hP j) (fun j => decode j) ρ hρ N (fun j => hN j)
    (η / 2) (by positivity)
  refine ⟨M, hM, fun i => seed i, hcap, ?_⟩
  intro t
  have happrox := (le_abs_self _).trans_lt (hs t)
  have hround := hu (targets t) (targets t).property
  linarith

/-- The same uniform program table controls all unknown targets after the
finite covering grid is supplied. Source quality is an explicit grid integral
premise, not an assumed correctness field of a purported coarse producer. -/
theorem finite_source_uniform_cover_upper {S T : Type} [MeasurableSpace S] [Fintype T]
    {d : ℕ} (μ : Measure S) [IsProbabilityMeasure μ]
    (P : S → ObservedCircuit (Fin d)) (hP : ∀ s, observedWellFormed (P s))
    (decode : S → List (ℕ × ℕ) → Matrix.unitaryGroup (Fin d) ℂ)
    (ρ : Operator d) (hρ : IsDensityOperator ρ)
    (N : ℕ) (hN : ∀ s, observedQueryBudget (P s) ≤ N)
    (targets : T → Matrix.unitaryGroup (Fin d) ℂ)
    (hF : Integrable (fun s => fun t => observedProjectiveRisk (targets t) (P s) ρ (decode s)) μ)
    (h R : ℝ)
    (hcover : ∀ (U : Operator d), U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      ∃ t, ‖U - (targets t : Operator d)‖ ≤ h)
    (hsource : ∀ t,
      (∫ j, (fun t => observedProjectiveRisk (targets t) (P j) ρ (decode j)) ∂μ) t ≤ R)
    (η : ℝ) (hη : 0 < η) :
    ∃ (M : ℕ) (hM : 0 < M) (seed : Fin M → S),
      (∀ i, observedQueryBudget (P (seed i)) ≤ N) ∧
      ∀ (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ),
        finiteSeedRisk (uniformSeedDist M hM) (fun i => P (seed i)) (fun i => hP (seed i))
          (fun i => decode (seed i)) U hU ρ ≤ R + η + 4 * ((N : ℝ) + 1) * h := by
  obtain ⟨M, hM, seed, hcap, hgrid⟩ := finite_source_grid_uniform_upper μ P hP decode ρ hρ
    N hN targets hF η hη
  refine ⟨M, hM, seed, hcap, ?_⟩
  apply finite_seed_grid_upper_extension (uniformSeedDist M hM) (fun i => P (seed i))
    (fun i => hP (seed i)) (fun i => decode (seed i)) ρ hρ N hcap targets h (R + η) hcover
  intro t
  linarith [hgrid t, hsource t]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PaidCoarse
