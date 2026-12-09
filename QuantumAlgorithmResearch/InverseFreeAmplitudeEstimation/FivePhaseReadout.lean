import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseTwirl
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RamseyInstrument
import Qatlib.Concepts.BlockEncoding.EncodingCore.PrepareUnitary
import Qatlib.Concepts.MonteCarloMean.FinDistBounds.Estimator
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Born readout of the actual five-phase random records

The probabilities use Run of the new ordinary-query paths and the full Ramsey
POVM. The complement is retained. Classical random choices are marginalized,
not postselected. No ideal cosine/sine law is used to define the distribution.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped BigOperators
variable {d : ℕ}

private theorem five_kets_orthogonal (p m : Fin d) (hpm : p ≠ m) :
    Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket p) (Qatlib.Foundations.PureStateMath.Ket m) = 0 := by simp [inner_ket_ket, hpm]

/-- Known input preparation is part of the actual program, not a free unknown state. -/
noncomputable def fivePhasePreparedCircuit (U0 : Matrix (Fin d) (Fin d) ℂ)
    (p m zero : Fin d) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) (q : ℕ) (r : FivePhaseRecord q) :
    Circuit (Fin d) :=
  [.gate (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare psi zero)] ++ fivePhasePathCircuit U0 p m q r

private theorem five_prepared_run (U U0 : Matrix (Fin d) (Fin d) ℂ)
    (p m zero : Fin d) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) (q : ℕ) (r : FivePhaseRecord q) :
    Run U (fivePhasePreparedCircuit U0 p m zero psi q r) (Qatlib.Foundations.PureStateMath.Ket zero) =
      Run U (fivePhasePathCircuit U0 p m q r) psi := by
  simp only [fivePhasePreparedCircuit, run_append, Run, ApplyGate,
    Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare_mulVec_ket]

/-- Probability mass of one full classical random record and one actual POVM result. -/
noncomputable def fivePhaseJointMass (U U0 : Matrix (Fin d) (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (q : ℕ) (axis : Bool) (r : FivePhaseRecord q) (b : Bool) : ℝ :=
  ((5 : ℝ)⁻¹)^q * instrumentProb
    (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM (ramseyPOVM (Qatlib.Foundations.PureStateMath.Ket p) (Qatlib.Foundations.PureStateMath.Ket m) (normalized_ket p) (normalized_ket m)
      (five_kets_orthogonal p m hpm) axis))
    (outerProduct (Run U (fivePhasePreparedCircuit U0 p m zero psi q r) (Qatlib.Foundations.PureStateMath.Ket zero))) b

/-- Forgetting known random coins is marginalization of all paths. -/
noncomputable def fivePhaseOutcomeMass (U U0 : Matrix (Fin d) (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (q : ℕ) (axis b : Bool) : ℝ :=
  ∑ r, fivePhaseJointMass U U0 p m zero hpm psi q axis r b

theorem five_phase_prepared_queries (U0 : Matrix (Fin d) (Fin d) ℂ)
    (p m zero : Fin d) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) (q : ℕ) (r : FivePhaseRecord q) :
    QueryCount (fivePhasePreparedCircuit U0 p m zero psi q r) = q := by
  simp [fivePhasePreparedCircuit, five_phase_path_queries]

theorem five_phase_joint_nonneg (U U0 : Matrix (Fin d) (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (q : ℕ) (axis b : Bool) (r : FivePhaseRecord q) :
    0 ≤ fivePhaseJointMass U U0 p m zero hpm psi q axis r b :=
  mul_nonneg (by positivity) (instrumentProb_nonneg _ (outerProduct_posSemidef _) b)

private theorem five_record_weights_sum (q : ℕ) :
    (∑ _ : FivePhaseRecord q, ((5 : ℝ)⁻¹)^q) = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, five_phase_record_card,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
  norm_num

/-- Summing both POVM outcomes retains the mass of each random record. -/
theorem five_phase_joint_record_sum (U U0 : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (q : ℕ) (axis : Bool) (r : FivePhaseRecord q) :
    (∑ b, fivePhaseJointMass U U0 p m zero hpm psi q axis r b) = ((5 : ℝ)⁻¹)^q := by
  have hn := Qatlib.Foundations.QueryWordCore.Circuit.normalized_run U hU _ (five_phase_path_unitary U0 hU0 p m q r) hpsi
  simp only [fivePhaseJointMass, five_prepared_run, ← Finset.mul_sum, sum_instrumentProb]
  rw [(outerProduct_density hn).2]
  simp

/-- The complete finite random-record/measurement law is normalized without postselection. -/
theorem five_phase_joint_sum (U U0 : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (q : ℕ) (axis : Bool) :
    (∑ r, ∑ b, fivePhaseJointMass U U0 p m zero hpm psi q axis r b) = 1 := by
  simp_rw [five_phase_joint_record_sum U U0 hU hU0 p m zero hpm psi hpsi]
  exact five_record_weights_sum q

/-- This law is made of actual Run/POVM probabilities, not ideal means. -/
noncomputable def fivePhaseLaw (U U0 : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (q : ℕ) (axis : Bool) : FinDist (FivePhaseRecord q × Bool) where
  prob r := fivePhaseJointMass U U0 p m zero hpm psi q axis r.1 r.2
  nonneg r := five_phase_joint_nonneg U U0 p m zero hpm psi q axis r.2 r.1
  sum_one := by
    rw [Fintype.sum_prod_type]
    exact five_phase_joint_sum U U0 hU hU0 p m zero hpm psi hpsi q axis

private theorem five_run_density (U U0 : Matrix (Fin d) (Fin d) ℂ)
    (p m : Fin d) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) (q : ℕ) (r : FivePhaseRecord q) :
    outerProduct (Run U (fivePhasePathCircuit U0 p m q r) psi) =
      fivePhasePathMatrix (U0.conjTranspose * U) p m q r * outerProduct psi *
        (fivePhasePathMatrix (U0.conjTranspose * U) p m q r).conjTranspose := by
  rw [five_phase_path_run]
  exact (conjBranch_outerProduct _ _).symm

private theorem five_run_coherence (U U0 : Matrix (Fin d) (Fin d) ℂ)
    (p m : Fin d) (hpm : p ≠ m) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) (q : ℕ) :
    ((5 : ℂ)⁻¹)^q * ∑ r : FivePhaseRecord q,
      (Run U (fivePhasePathCircuit U0 p m q r) psi) p *
        star ((Run U (fivePhasePathCircuit U0 p m q r) psi) m) =
    ((U0.conjTranspose * U) p p * star ((U0.conjTranspose * U) m m))^q *
      (psi p * star (psi m)) := by
  have h := five_phase_path_coherence (U0.conjTranspose * U) (outerProduct psi) p m hpm q
  simpa [fivePhasePathAverage, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    ← five_run_density U U0 p m psi q, outerProduct_apply] using h

/-- The Y coordinate uses the existing opposite-Y Ramsey convention. -/
def fivePhaseQuadrature (axis : Bool) (z : ℂ) : ℝ := if axis then z.im else z.re

private theorem five_inner_ket (i : Fin d) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) :
    Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket i) psi = psi i := by
  simp [Qatlib.Foundations.PureStateMath.Inner, Qatlib.Foundations.PureStateMath.Ket, dotProduct]

private theorem five_run_quadrature (U U0 : Matrix (Fin d) (Fin d) ℂ)
    (p m : Fin d) (hpm : p ≠ m) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) (q : ℕ) (axis : Bool) :
    (∑ r : FivePhaseRecord q, ((5 : ℝ)⁻¹)^q * fivePhaseQuadrature axis
      ((Run U (fivePhasePathCircuit U0 p m q r) psi) p *
        star ((Run U (fivePhasePathCircuit U0 p m q r) psi) m))) =
    fivePhaseQuadrature axis
      (((U0.conjTranspose * U) p p * star ((U0.conjTranspose * U) m m))^q *
        (psi p * star (psi m))) := by
  have h := five_run_coherence U U0 p m hpm psi q
  have hs : ((5 : ℂ)⁻¹)^q = ((((5 : ℝ)⁻¹)^q : ℝ) : ℂ) := by push_cast; rfl
  rw [hs] at h
  cases axis
  · simpa only [fivePhaseQuadrature, Bool.false_eq_true, ite_false, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_sum, zero_mul, sub_zero,
      ← Finset.mul_sum] using congrArg Complex.re h
  · simpa only [fivePhaseQuadrature, ite_true, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.im_sum, zero_mul, add_zero,
      ← Finset.mul_sum] using congrArg Complex.im h

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped BigOperators
variable {d : ℕ}

/-- Exact Born law after all independently randomized pulses of the same unknown oracle. -/
theorem five_phase_outcome_born (U U0 : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (q : ℕ) (axis b : Bool) :
    fivePhaseOutcomeMass U U0 p m zero hpm psi q axis b =
      1/2 + (if b then (1 : ℝ) else -1) * fivePhaseQuadrature axis
        (((U0.conjTranspose * U) p p * star ((U0.conjTranspose * U) m m))^q *
          (psi p * star (psi m))) := by
  have hn (r : FivePhaseRecord q) :
      Qatlib.Foundations.PureStateMath.MeasureProb (Run U (fivePhasePathCircuit U0 p m q r) psi) Finset.univ = 1 :=
    measureProb_univ (Qatlib.Foundations.QueryWordCore.Circuit.normalized_run U hU _ (five_phase_path_unitary U0 hU0 p m q r) hpsi)
  simp only [fivePhaseOutcomeMass, fivePhaseJointMass, five_prepared_run,
    ramsey_instrument_born, hn, five_inner_ket]
  change (∑ r : FivePhaseRecord q, ((5 : ℝ)⁻¹)^q * (1/2 +
    (if b then (1 : ℝ) else -1) * fivePhaseQuadrature axis
      ((Run U (fivePhasePathCircuit U0 p m q r) psi) p *
        star ((Run U (fivePhasePathCircuit U0 p m q r) psi) m)))) = _
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  simp_rw [show ∀ (c t s : ℝ), c * (s * t) = s * (c * t) from by intros; ring]
  rw [← Finset.sum_mul, ← Finset.mul_sum, five_record_weights_sum,
    five_run_quadrature U U0 p m hpm psi q axis]
  ring

/-- The observed signed mean is derived from the actual Born distribution. -/
theorem five_phase_signed_mean (U U0 : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (q : ℕ) (axis : Bool) :
    2 * fivePhaseOutcomeMass U U0 p m zero hpm psi q axis true - 1 =
      2 * fivePhaseQuadrature axis
        (((U0.conjTranspose * U) p p * star ((U0.conjTranspose * U) m m))^q *
          (psi p * star (psi m))) := by
  rw [five_phase_outcome_born U U0 hU hU0 p m zero hpm psi hpsi q axis true]
  norm_num
  ring

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped BigOperators
variable {d : ℕ}

/-- The known equal superposition used to read the relative diagonal phase. -/
noncomputable def fivePhaseInput (p m : Fin d) : Qatlib.Foundations.PureStateMath.QState (Fin d) :=
  (Real.sqrt 2 : ℂ)⁻¹ • (Qatlib.Foundations.PureStateMath.Ket p + Qatlib.Foundations.PureStateMath.Ket m)

theorem five_phase_input_normalized (p m : Fin d) (hpm : p ≠ m) :
    Qatlib.Foundations.PureStateMath.Normalized (fivePhaseInput p m) := by
  have hh : Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket p + Qatlib.Foundations.PureStateMath.Ket m) (Qatlib.Foundations.PureStateMath.Ket p + Qatlib.Foundations.PureStateMath.Ket m) = 2 := by
    simp only [Qatlib.Foundations.PureStateMath.Inner, star_add, add_dotProduct, dotProduct_add]
    change Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket p) (Qatlib.Foundations.PureStateMath.Ket p) + Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket m) (Qatlib.Foundations.PureStateMath.Ket p) +
      (Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket p) (Qatlib.Foundations.PureStateMath.Ket m) + Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket m) (Qatlib.Foundations.PureStateMath.Ket m)) = 2
    norm_num [inner_ket_ket, hpm, Ne.symm hpm]
  have hs : (Real.sqrt 2 : ℂ)⁻¹ * star ((Real.sqrt 2 : ℂ)⁻¹) = (1/2 : ℂ) := by
    simpa using inv_sqrt2_mul_self
  rw [normalized_iff_inner_self]
  change Qatlib.Foundations.PureStateMath.Inner ((Real.sqrt 2 : ℂ)⁻¹ • (Qatlib.Foundations.PureStateMath.Ket p + Qatlib.Foundations.PureStateMath.Ket m))
    ((Real.sqrt 2 : ℂ)⁻¹ • (Qatlib.Foundations.PureStateMath.Ket p + Qatlib.Foundations.PureStateMath.Ket m)) = 1
  simp only [Qatlib.Foundations.PureStateMath.Inner, star_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul] at hh ⊢
  rw [hh]
  calc
    _ = ((Real.sqrt 2 : ℂ)⁻¹ * star ((Real.sqrt 2 : ℂ)⁻¹)) * 2 := by ring
    _ = 1 := by rw [hs]; norm_num

private theorem five_input_coherence (p m : Fin d) (hpm : p ≠ m) :
    fivePhaseInput p m p * star (fivePhaseInput p m m) = (1/2 : ℂ) := by
  simpa [fivePhaseInput, Qatlib.Foundations.PureStateMath.Ket, hpm, Ne.symm hpm] using inv_sqrt2_mul_self

/-- Equal-superposition Ramsey readout has the exact damped phase signal of the new program. -/
theorem five_phase_ramsey_mean (U U0 : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (p m zero : Fin d) (hpm : p ≠ m) (q : ℕ) (axis : Bool) :
    2 * fivePhaseOutcomeMass U U0 p m zero hpm (fivePhaseInput p m) q axis true - 1 =
      fivePhaseQuadrature axis
        (((U0.conjTranspose * U) p p * star ((U0.conjTranspose * U) m m))^q) := by
  rw [five_phase_signed_mean U U0 hU hU0 p m zero hpm _
    (five_phase_input_normalized p m hpm), five_input_coherence p m hpm]
  cases axis <;> simp [fivePhaseQuadrature, Complex.mul_re, Complex.mul_im] <;> ring

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
variable {d : ℕ}

/-- Preparation and every known random gate are physically valid on the same counted path. -/
theorem five_phase_prepared_unitary (U0 : Matrix (Fin d) (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (p m zero : Fin d)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi) (q : ℕ) (r : FivePhaseRecord q) :
    IsUnitaryCircuit (fivePhasePreparedCircuit U0 p m zero psi q r) := by
  simp only [fivePhasePreparedCircuit, isUnitaryCircuit_append, isUnitaryCircuit_gate,
    isUnitaryCircuit_nil, and_true]
  exact ⟨Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare_unitary psi zero hpsi,
    five_phase_path_unitary U0 hU0 p m q r⟩

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
