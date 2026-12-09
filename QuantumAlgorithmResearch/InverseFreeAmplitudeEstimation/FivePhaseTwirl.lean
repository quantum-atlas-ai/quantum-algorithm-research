import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RamseyForwardProgram
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RamseyReadout
import Mathlib.Analysis.Fourier.ZMod
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP

/-! # Actual five-phase randomized ordinary-query pulses

The same residual R is used at every pulse. Only known diagonal gates are
randomized. The full-space density action is defined by executed matrices;
its isolated coherence law is proved, not assumed as an ideal signal.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix AddChar
open scoped BigOperators
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The signal sectors have weights 0 and 1; every complement coordinate has weight 3. -/
def fivePhaseWeight (p m i : I) : ZMod 5 := if i = p then 0 else if i = m then 1 else 3

noncomputable def fivePhaseGate (p m : I) (k : ZMod 5) : Matrix I I ℂ :=
  Matrix.diagonal (fun i => ZMod.stdAddChar (fivePhaseWeight p m i * k))

noncomputable def fivePhasePulse (R : Matrix I I ℂ) (p m : I) (k : ZMod 5) : Matrix I I ℂ :=
  fivePhaseGate p m k * R * (fivePhaseGate p m k).conjTranspose

noncomputable def fivePhaseAverage (R : Matrix I I ℂ) (p m : I)
    (rho : Matrix I I ℂ) : Matrix I I ℂ :=
  (5 : ℂ)⁻¹ • ∑ k : ZMod 5,
    fivePhasePulse R p m k * rho * (fivePhasePulse R p m k).conjTranspose

private theorem five_char_star (t : ZMod 5) :
    star (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  simp only [ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

private theorem five_char_norm (t : ZMod 5) : ‖ZMod.stdAddChar t‖ = 1 := by
  simp [ZMod.stdAddChar_apply]

private theorem five_char_average (t : ZMod 5) :
    (5 : ℂ)⁻¹ * ∑ k : ZMod 5, ZMod.stdAddChar (t * k) = if t = 0 then 1 else 0 := by
  by_cases h : t = 0
  · simp [h]
  · have hs : (∑ k : ZMod 5, ZMod.stdAddChar (t * k)) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 5 h)
    rw [hs]
    simp [h]

/-- Every random option is a known unitary, independently of the unknown oracle. -/
theorem five_phase_gate_unitary (p m : I) (k : ZMod 5) :
    fivePhaseGate p m k ∈ Matrix.unitaryGroup I ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, fivePhaseGate,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  simp only [Pi.star_apply]
  rw [five_char_star, ← map_add_eq_mul, neg_add_cancel, map_zero_eq_one]

/-- Each full pulse remains unitary; no contraction assumption on the complement is added. -/
theorem five_phase_pulse_unitary (R : Matrix I I ℂ) (hR : R ∈ Matrix.unitaryGroup I ℂ)
    (p m : I) (k : ZMod 5) : fivePhasePulse R p m k ∈ Matrix.unitaryGroup I ℂ :=
  (Matrix.unitaryGroup I ℂ).mul_mem
    ((Matrix.unitaryGroup I ℂ).mul_mem (five_phase_gate_unitary p m k) hR)
    (Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary (five_phase_gate_unitary p m k))

private theorem five_phase_pulse_entry (R : Matrix I I ℂ) (p m i j : I) (k : ZMod 5) :
    fivePhasePulse R p m k i j =
      ZMod.stdAddChar ((fivePhaseWeight p m i - fivePhaseWeight p m j) * k) * R i j := by
  simp only [fivePhasePulse, fivePhaseGate, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.star_apply, five_char_star]
  rw [sub_mul, sub_eq_add_neg, map_add_eq_mul]
  ring

private theorem five_phase_density_entry (R rho : Matrix I I ℂ)
    (p m i j : I) (k : ZMod 5) :
    (fivePhasePulse R p m k * rho * (fivePhasePulse R p m k).conjTranspose) i j =
      ∑ a, ∑ b, ZMod.stdAddChar
        ((fivePhaseWeight p m i - fivePhaseWeight p m a -
          fivePhaseWeight p m j + fivePhaseWeight p m b) * k) *
          (R i a * rho a b * star (R j b)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, five_phase_pulse_entry,
    star_mul, five_char_star, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have he : (fivePhaseWeight p m i - fivePhaseWeight p m a -
      fivePhaseWeight p m j + fivePhaseWeight p m b) * k =
      (fivePhaseWeight p m i - fivePhaseWeight p m a) * k +
        -((fivePhaseWeight p m j - fivePhaseWeight p m b) * k) := by ring
  rw [he, map_add_eq_mul]
  ring

/-- Character filtering is derived from the full executed conjugation. -/
theorem five_phase_average_entry (R rho : Matrix I I ℂ) (p m i j : I) :
    fivePhaseAverage R p m rho i j = ∑ a, ∑ b,
      if fivePhaseWeight p m i - fivePhaseWeight p m a -
          fivePhaseWeight p m j + fivePhaseWeight p m b = 0 then
        R i a * rho a b * star (R j b) else 0 := by
  simp only [fivePhaseAverage, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    five_phase_density_entry]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc, five_char_average]
  split_ifs <;> simp

private theorem five_phase_unique_difference (p m a b : I) (hpm : p ≠ m) :
    fivePhaseWeight p m p - fivePhaseWeight p m a -
      fivePhaseWeight p m m + fivePhaseWeight p m b = 0 ↔ a = p ∧ b = m := by
  have hmp : m ≠ p := Ne.symm hpm
  by_cases ha : a = p <;> by_cases ham : a = m <;>
    by_cases hb : b = p <;> by_cases hbm : b = m <;>
    simp_all [fivePhaseWeight] <;> decide

/-- Exact coherence multiplier for an arbitrary full-space matrix, including leakage. -/
theorem five_phase_coherence (R rho : Matrix I I ℂ) (p m : I) (hpm : p ≠ m) :
    fivePhaseAverage R p m rho p m = R p p * star (R m m) * rho p m := by
  rw [five_phase_average_entry]
  simp_rw [five_phase_unique_difference p m _ _ hpm]
  simp_rw [ite_and]
  simp [mul_comm, mul_left_comm, mul_assoc]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped BigOperators
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Chronological known-adjoint / ordinary-U / known-calibration / known-phase pulse. -/
noncomputable def fivePhaseWord (U0 : Matrix I I ℂ) (p m : I) (k : ZMod 5) : Circuit I :=
  [.gate (fivePhaseGate p m k).conjTranspose, .query,
    .gate U0.conjTranspose, .gate (fivePhaseGate p m k)]

theorem five_phase_word_run (U U0 : Matrix I I ℂ) (p m : I) (k : ZMod 5)
    (psi : Qatlib.Foundations.PureStateMath.QState I) : Run U (fivePhaseWord U0 p m k) psi =
      ApplyGate (fivePhasePulse (U0.conjTranspose * U) p m k) psi := by
  simp only [fivePhaseWord, Run, ApplyGate, fivePhasePulse,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

theorem five_phase_word_unitary (U0 : Matrix I I ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup I ℂ) (p m : I) (k : ZMod 5) :
    IsUnitaryCircuit (fivePhaseWord U0 p m k) := by
  simp only [fivePhaseWord, isUnitaryCircuit_gate, isUnitaryCircuit_query,
    isUnitaryCircuit_nil, and_true]
  exact ⟨Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary (five_phase_gate_unitary p m k),
    Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary hU0, five_phase_gate_unitary p m k⟩

/-- The newest phase label is paired with the earlier independent record. -/
def FivePhaseRecord : ℕ → Type
  | 0 => Unit
  | q + 1 => ZMod 5 × FivePhaseRecord q

instance fivePhaseRecordFintype : (q : ℕ) → Fintype (FivePhaseRecord q)
  | 0 => inferInstanceAs (Fintype Unit)
  | q + 1 => letI := fivePhaseRecordFintype q
             inferInstanceAs (Fintype (ZMod 5 × FivePhaseRecord q))

instance fivePhaseRecordDecidableEq : (q : ℕ) → DecidableEq (FivePhaseRecord q)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | q + 1 => letI := fivePhaseRecordDecidableEq q
             inferInstanceAs (DecidableEq (ZMod 5 × FivePhaseRecord q))

noncomputable def fivePhasePathMatrix (R : Matrix I I ℂ) (p m : I) :
    (q : ℕ) → FivePhaseRecord q → Matrix I I ℂ
  | 0, _ => 1
  | q + 1, r => fivePhasePulse R p m r.1 * fivePhasePathMatrix R p m q r.2

noncomputable def fivePhasePathCircuit (U0 : Matrix I I ℂ) (p m : I) :
    (q : ℕ) → FivePhaseRecord q → Circuit I
  | 0, _ => []
  | q + 1, r => fivePhasePathCircuit U0 p m q r.2 ++ fivePhaseWord U0 p m r.1

/-- Uniform average of the matrices of all executed random records, not an ideal recursion. -/
noncomputable def fivePhasePathAverage (R rho : Matrix I I ℂ) (p m : I) (q : ℕ) :
    Matrix I I ℂ :=
  ((5 : ℂ)⁻¹)^q • ∑ r : FivePhaseRecord q,
    fivePhasePathMatrix R p m q r * rho * (fivePhasePathMatrix R p m q r).conjTranspose

/-- Every complete random record executes exactly q ordinary queries, including all bad records. -/
theorem five_phase_path_queries (U0 : Matrix I I ℂ) (p m : I) (q : ℕ)
    (r : FivePhaseRecord q) : QueryCount (fivePhasePathCircuit U0 p m q r) = q := by
  induction q with
  | zero => rfl
  | succ q ih => simp [fivePhasePathCircuit, queryCount_append, fivePhaseWord, ih]

theorem five_phase_path_unitary (U0 : Matrix I I ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup I ℂ) (p m : I) (q : ℕ) (r : FivePhaseRecord q) :
    IsUnitaryCircuit (fivePhasePathCircuit U0 p m q r) := by
  induction q with
  | zero => exact isUnitaryCircuit_nil
  | succ q ih =>
    exact (isUnitaryCircuit_append _ _).mpr
      ⟨ih r.2, five_phase_word_unitary U0 hU0 p m r.1⟩

/-- The counted chronological program evaluates to the same matrix used in the random average. -/
theorem five_phase_path_run (U U0 : Matrix I I ℂ) (p m : I) (q : ℕ)
    (r : FivePhaseRecord q) (psi : Qatlib.Foundations.PureStateMath.QState I) :
    Run U (fivePhasePathCircuit U0 p m q r) psi =
      ApplyGate (fivePhasePathMatrix (U0.conjTranspose * U) p m q r) psi := by
  induction q with
  | zero => simp [fivePhasePathCircuit, fivePhasePathMatrix, ApplyGate]
  | succ q ih =>
    rw [fivePhasePathCircuit, run_append, ih, five_phase_word_run]
    simp only [ApplyGate, Matrix.mulVec_mulVec, fivePhasePathMatrix]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped BigOperators
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The average is over exactly 5^q finite classical records. -/
theorem five_phase_record_card (q : ℕ) : Fintype.card (FivePhaseRecord q) = 5^q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change Fintype.card (ZMod 5 × FivePhaseRecord q) = _
    rw [Fintype.card_prod, ZMod.card, ih, pow_succ']

@[simp] theorem five_phase_path_average_zero (R rho : Matrix I I ℂ) (p m : I) :
    fivePhasePathAverage R rho p m 0 = rho := by
  simp [fivePhasePathAverage, fivePhasePathMatrix, FivePhaseRecord]

/-- Summing the actual independent record yields channel iteration, not a new oracle draw. -/
theorem five_phase_path_average_succ (R rho : Matrix I I ℂ) (p m : I) (q : ℕ) :
    fivePhasePathAverage R rho p m (q+1) =
      fivePhaseAverage R p m (fivePhasePathAverage R rho p m q) := by
  simp only [fivePhasePathAverage, fivePhaseAverage, Fintype.sum_prod_type,
    fivePhasePathMatrix, Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, smul_smul, pow_succ', Matrix.mul_assoc]
  exact Fintype.sum_prod_type _

/-- The isolated coherence is a power of one fixed oracle-dependent scalar. -/
theorem five_phase_path_coherence (R rho : Matrix I I ℂ) (p m : I) (hpm : p ≠ m)
    (q : ℕ) : fivePhasePathAverage R rho p m q p m =
      (R p p * star (R m m))^q * rho p m := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [five_phase_path_average_succ, five_phase_coherence R _ p m hpm, ih, pow_succ']
    ring

private theorem trace_unitary_conjugation (V rho : Matrix I I ℂ)
    (hV : V ∈ Matrix.unitaryGroup I ℂ) : Matrix.trace (V * rho * V.conjTranspose) =
      Matrix.trace rho := by
  have hu : V.conjTranspose * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul]

/-- All classical random choices are retained; the whole-space trace is conserved. -/
theorem five_phase_average_trace (R rho : Matrix I I ℂ)
    (hR : R ∈ Matrix.unitaryGroup I ℂ) (p m : I) :
    Matrix.trace (fivePhaseAverage R p m rho) = Matrix.trace rho := by
  simp only [fivePhaseAverage, Matrix.trace_smul, Matrix.trace_sum]
  simp_rw [trace_unitary_conjugation _ rho (five_phase_pulse_unitary R hR p m _)]
  simp

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
