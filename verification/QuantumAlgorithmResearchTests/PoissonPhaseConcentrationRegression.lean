import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonPhaseConcentration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.NormNum
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-!
# Finite Poisson phase concentration regression

Both public theorem types are independently specified in full. Concrete
finite laws exercise imaginary phases, a nonzero real mean with unequal
weights, zero weights, one sample, the closed radius endpoint, and both
scalar endpoints. No source-production theorem is imported.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Tests.PoissonPhaseConcentrationRegression

open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical BigOperators

example {X : Type*} {n : ℕ} (z : X → ℂ) (omega : Fin n → X) :
    poissonPhaseMean z omega = (∑ j, z (omega j)) / (n : ℂ) := rfl

-- Independently spell the whole exact second-moment contract.
example {X : Type*} [Fintype X] [DecidableEq X]
    (p : FinDist X) (z : X → ℂ) (s : ℝ) (hz : ∀ j, ‖z j‖ = 1)
    (hs : (∑ j, (p.prob j : ℂ) * z j) = (s : ℂ)) (n : ℕ) (hn : 0 < n) :
    (∑ omega : Fin n → X,
      p.probOf omega * ‖poissonPhaseMean z omega - (s : ℂ)‖ ^ 2) =
      (1 - s ^ 2) / (n : ℝ) :=
  poisson_phase_mean_square p z s hz hs n hn

-- Independently spell the whole closed-ball probability contract.
example {X : Type*} [Fintype X] [DecidableEq X]
    (p : FinDist X) (z : X → ℂ) (s : ℝ) (hz : ∀ j, ‖z j‖ = 1)
    (hs : (∑ j, (p.prob j : ℂ) * z j) = (s : ℂ)) (n : ℕ) (hn : 0 < n)
    (r : ℝ) (hr : 0 < r) :
    1 - (1 - s ^ 2) / ((n : ℝ) * r ^ 2) ≤
      p.probEvent (fun omega : Fin n → X =>
        ‖poissonPhaseMean z omega - (s : ℂ)‖ ≤ r) :=
  poisson_phase_concentration p z s hz hs n hn r hr

-- Enumerating one shot only, using the same product-record law.
private theorem one_shot_probEvent {X : Type*} [Fintype X]
    (p : FinDist X) (E : (Fin 1 → X) → Prop) [DecidablePred E] :
    p.probEvent E = ∑ x : X, if E (fun _ => x) then p.prob x else 0 := by
  rw [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.probEvent, Finset.sum_filter]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) X) _ _ ?_
  intro omega
  change (if E omega then p.probOf omega else 0) =
    if E (fun _ => omega default) then p.prob (omega default) else 0
  have hrecord : omega = fun _ : Fin 1 => omega default := by
    funext j
    exact congrArg omega (Subsingleton.elim j default)
  rw [hrecord]
  simp only [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.probOf, Fin.prod_univ_one]

example {X : Type*} (z : X → ℂ) (omega : Fin 1 → X) :
    poissonPhaseMean z omega = z (omega 0) := by
  simp [poissonPhaseMean]

private def imaginaryLaw : FinDist Bool where
  prob _ := 1 / 2
  nonneg _ := by norm_num
  sum_one := by norm_num [Fintype.sum_bool]

private def imaginaryPhase (b : Bool) : ℂ := if b then Complex.I else -Complex.I

private theorem imaginaryPhase_unit : ∀ b, ‖imaginaryPhase b‖ = 1 := by
  intro b
  cases b <;> simp [imaginaryPhase]

private theorem imaginaryPhase_mean :
    (∑ b, (imaginaryLaw.prob b : ℂ) * imaginaryPhase b) = (0 : ℂ) := by
  apply Complex.ext <;>
    norm_num [imaginaryLaw, imaginaryPhase, Fintype.sum_bool,
      Complex.mul_re, Complex.mul_im]

-- The imaginary variance supplies the full unit second moment at n = 1.
example :
    (∑ omega : Fin 1 → Bool,
      imaginaryLaw.probOf omega * ‖poissonPhaseMean imaginaryPhase omega - (0 : ℂ)‖ ^ 2) =
      1 := by
  simpa using poisson_phase_mean_square imaginaryLaw imaginaryPhase 0
    imaginaryPhase_unit imaginaryPhase_mean 1 (by decide)

example :
    (∑ omega : Fin 16 → Bool,
      imaginaryLaw.probOf omega * ‖poissonPhaseMean imaginaryPhase omega - (0 : ℂ)‖ ^ 2) =
      1 / 16 := by
  simpa using poisson_phase_mean_square imaginaryLaw imaginaryPhase 0
    imaginaryPhase_unit imaginaryPhase_mean 16 (by decide)

example :
    (3 / 4 : ℝ) ≤ imaginaryLaw.probEvent (fun omega : Fin 16 → Bool =>
      ‖poissonPhaseMean imaginaryPhase omega - (0 : ℂ)‖ ≤ (1 / 2 : ℝ)) := by
  have h := poisson_phase_concentration imaginaryLaw imaginaryPhase 0
    imaginaryPhase_unit imaginaryPhase_mean 16 (by decide) (1 / 2) (by norm_num)
  norm_num at h ⊢
  exact h

-- Equality at r = 1 belongs to the good event, for each of the two imaginary phases.
example : imaginaryLaw.probEvent (fun omega : Fin 1 → Bool =>
    ‖poissonPhaseMean imaginaryPhase omega - (0 : ℂ)‖ ≤ (1 : ℝ)) = 1 := by
  rw [one_shot_probEvent]
  norm_num [Fintype.sum_bool, imaginaryLaw, imaginaryPhase,
    poissonPhaseMean, Fin.sum_univ_one]

example : imaginaryLaw.probEvent (fun omega : Fin 1 → Bool =>
    ‖poissonPhaseMean imaginaryPhase omega - (0 : ℂ)‖ ≤ (1 / 2 : ℝ)) = 0 := by
  rw [one_shot_probEvent]
  norm_num [Fintype.sum_bool, imaginaryLaw, imaginaryPhase,
    poissonPhaseMean, Fin.sum_univ_one]

-- At radius zero only the event is evaluated; the concentration theorem requires r > 0.
example : imaginaryLaw.probEvent (fun omega : Fin 1 → Bool =>
    ‖poissonPhaseMean imaginaryPhase omega - (0 : ℂ)‖ ≤ (0 : ℝ)) = 0 := by
  rw [one_shot_probEvent]
  norm_num [Fintype.sum_bool, imaginaryLaw, imaginaryPhase,
    poissonPhaseMean, Fin.sum_univ_one]

private def biasedLaw : FinDist Bool where
  prob b := if b then 3 / 4 else 1 / 4
  nonneg b := by cases b <;> norm_num
  sum_one := by norm_num [Fintype.sum_bool]

private def signPhase (b : Bool) : ℂ := ((if b then (1 : ℝ) else -1) : ℂ)

private theorem signPhase_unit : ∀ b, ‖signPhase b‖ = 1 := by
  intro b
  cases b <;> norm_num [signPhase]

private theorem signPhase_mean :
    (∑ b, (biasedLaw.prob b : ℂ) * signPhase b) = ((1 / 2 : ℝ) : ℂ) := by
  apply Complex.ext <;>
    norm_num [biasedLaw, signPhase, Fintype.sum_bool, Complex.mul_re, Complex.mul_im]

private theorem signPhase_error (b : Bool) :
    ‖signPhase b - ((1 / 2 : ℝ) : ℂ)‖ = if b then (1 / 2 : ℝ) else 3 / 2 := by
  cases b <;> norm_num [signPhase, Complex.norm_def, Complex.normSq_apply]

-- Nonzero mean: the exact numerator is 3/4, rather than the raw unit moment.
example :
    (∑ omega : Fin 1 → Bool, biasedLaw.probOf omega *
      ‖poissonPhaseMean signPhase omega - ((1 / 2 : ℝ) : ℂ)‖ ^ 2) = 3 / 4 := by
  have h := poisson_phase_mean_square biasedLaw signPhase (1 / 2)
    signPhase_unit signPhase_mean 1 (by decide)
  norm_num at h ⊢
  exact h

example :
    (∑ omega : Fin 3 → Bool, biasedLaw.probOf omega *
      ‖poissonPhaseMean signPhase omega - ((1 / 2 : ℝ) : ℂ)‖ ^ 2) = 1 / 4 := by
  have h := poisson_phase_mean_square biasedLaw signPhase (1 / 2)
    signPhase_unit signPhase_mean 3 (by decide)
  norm_num at h ⊢
  exact h

example :
    (3 / 4 : ℝ) ≤ biasedLaw.probEvent (fun omega : Fin 12 → Bool =>
      ‖poissonPhaseMean signPhase omega - ((1 / 2 : ℝ) : ℂ)‖ ≤ (1 / 2 : ℝ)) := by
  have h := poisson_phase_concentration biasedLaw signPhase (1 / 2)
    signPhase_unit signPhase_mean 12 (by decide) (1 / 2) (by norm_num)
  norm_num at h ⊢
  exact h

-- The +1 phase lies exactly at radius 1/2; the -1 phase is outside.
example : biasedLaw.probEvent (fun omega : Fin 1 → Bool =>
    ‖poissonPhaseMean signPhase omega - ((1 / 2 : ℝ) : ℂ)‖ ≤ (1 / 2 : ℝ)) = 3 / 4 := by
  rw [one_shot_probEvent]
  simp only [Fintype.sum_bool, poissonPhaseMean, Fin.sum_univ_one, Nat.cast_one,
    div_one, signPhase_error]
  norm_num [biasedLaw]

private def endpointLaw : FinDist Bool where
  prob b := if b then 1 else 0
  nonneg b := by cases b <;> norm_num
  sum_one := by norm_num [Fintype.sum_bool]

private def endpointPhase (t : ℝ) (b : Bool) : ℂ := if b then (t : ℂ) else Complex.I

private theorem endpointPhase_unit (t : ℝ) (ht : |t| = 1) :
    ∀ b, ‖endpointPhase t b‖ = 1 := by
  intro b
  cases b <;> simp [endpointPhase, Complex.norm_real, Real.norm_eq_abs, ht]

private theorem endpointPhase_mean (t : ℝ) :
    (∑ b, (endpointLaw.prob b : ℂ) * endpointPhase t b) = (t : ℂ) := by
  simp [endpointLaw, endpointPhase]

example : endpointLaw.prob false = 0 ∧
    endpointPhase 1 false = Complex.I ∧ ‖endpointPhase 1 false‖ = 1 := by
  simp [endpointLaw, endpointPhase]

-- Scalar endpoint +1 with a zero-weight imaginary phase, for every positive n.
example (n : ℕ) (hn : 0 < n) :
    (∑ omega : Fin n → Bool, endpointLaw.probOf omega *
      ‖poissonPhaseMean (endpointPhase 1) omega - (1 : ℂ)‖ ^ 2) = 0 := by
  simpa using poisson_phase_mean_square endpointLaw (endpointPhase 1) 1
    (endpointPhase_unit 1 (by norm_num)) (endpointPhase_mean 1) n hn

example (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 < r) :
    1 ≤ endpointLaw.probEvent (fun omega : Fin n → Bool =>
      ‖poissonPhaseMean (endpointPhase 1) omega - (1 : ℂ)‖ ≤ r) := by
  simpa using poisson_phase_concentration endpointLaw (endpointPhase 1) 1
    (endpointPhase_unit 1 (by norm_num)) (endpointPhase_mean 1) n hn r hr

-- Scalar endpoint -1 uses the same zero-weight imaginary phase.
example (n : ℕ) (hn : 0 < n) :
    (∑ omega : Fin n → Bool, endpointLaw.probOf omega *
      ‖poissonPhaseMean (endpointPhase (-1)) omega - (-1 : ℂ)‖ ^ 2) = 0 := by
  have h := poisson_phase_mean_square endpointLaw (endpointPhase (-1)) (-1)
    (endpointPhase_unit (-1) (by norm_num)) (endpointPhase_mean (-1)) n hn
  norm_num at h ⊢
  exact h

example (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 < r) :
    1 ≤ endpointLaw.probEvent (fun omega : Fin n → Bool =>
      ‖poissonPhaseMean (endpointPhase (-1)) omega - (-1 : ℂ)‖ ≤ r) := by
  have h := poisson_phase_concentration endpointLaw (endpointPhase (-1)) (-1)
    (endpointPhase_unit (-1) (by norm_num)) (endpointPhase_mean (-1)) n hn r hr
  norm_num at h ⊢
  exact h

example (r : ℝ) (hr : 0 < r) :
    endpointLaw.probEvent (fun omega : Fin 1 → Bool =>
      ‖poissonPhaseMean (endpointPhase 1) omega - (1 : ℂ)‖ ≤ r) = 1 := by
  rw [one_shot_probEvent]
  simp [endpointLaw, endpointPhase, poissonPhaseMean, hr.le]

example (r : ℝ) (hr : 0 < r) :
    endpointLaw.probEvent (fun omega : Fin 1 → Bool =>
      ‖poissonPhaseMean (endpointPhase (-1)) omega - (-1 : ℂ)‖ ≤ r) = 1 := by
  rw [one_shot_probEvent]
  simp [endpointLaw, endpointPhase, poissonPhaseMean, hr.le]

example : endpointLaw.probEvent (fun omega : Fin 1 → Bool =>
    ‖poissonPhaseMean (endpointPhase 1) omega - (1 : ℂ)‖ ≤ (0 : ℝ)) = 1 := by
  rw [one_shot_probEvent]
  simp [endpointLaw, endpointPhase, poissonPhaseMean]

#print axioms QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.poisson_phase_mean_square
#print axioms QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.poisson_phase_concentration

end Tests.PoissonPhaseConcentrationRegression
