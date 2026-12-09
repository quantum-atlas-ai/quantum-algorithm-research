import QuantumAlgorithmResearch.CouplingCPCharacterization.LocalPhase
import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelTrialBranches
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Positive-amplitude local target and same-phase raw cross-context columns -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle.LocalRecipe
set_option autoImplicit false
set_option maxHeartbeats 2000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Classical

noncomputable def positivePsi (j : Fin 3) : ℝ :=
  if j.val < 2 then (Real.sqrt 2 / 2) * Real.sqrt occupiedMass else Real.sqrt vacantMass

/-- Independent real trine-isometry coefficients: common coordinate 0,
plane coordinates 1,2,3, vacancy coordinate 4, with the same blocked vector. -/
noncomputable def positiveAmplitude (a : Fin 4) (j : Fin 3) (r : Fin 8) : ℝ :=
  if a.val < 3 then
    if a = 2 then (if r = 4 then positivePsi j else 0)
    else if r = 0 then (Real.sqrt 2 / 2) * positivePsi j
    else if planeSign j r = 0 then 0
    else if (planeSign j r = 1 ↔ a = 0) then positivePsi j / 2 else -(positivePsi j / 2)
  else if j = 2 then (if r = 0 then Real.sqrt occupiedMass
    else if r = 4 then Real.sqrt vacantMass else 0) else 0

private theorem psiCoeff_phase (j : Fin 3) :
    cv (psiCoeff j) = commonPhase * (positivePsi j : ℂ) := by
  unfold psiCoeff positivePsi
  split_ifs
  · rw [cv_hscale, commonPhase_amplitudes.2.1]
    push_cast
    ring
  · exact commonPhase_amplitudes.2.2

theorem outputCoeff_phase (a : Fin 4) (j : Fin 3) (r : Fin 8) :
    cv (outputCoeff a j r) = commonPhase * (positiveAmplitude a j r : ℂ) := by
  unfold outputCoeff positiveAmplitude
  split_ifs <;>
    simp only [cv_zero, cv_hscale, cv_half, cv_neg, psiCoeff_phase,
      commonPhase_amplitudes.2.1, commonPhase_amplitudes.2.2,
      Complex.ofReal_zero, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_neg] <;> ring

noncomputable def target {N : ℕ} (wire : Fin 9 → Fin N) (outside : Reg N) (a : Fin 4) : Qatlib.Foundations.PureStateMath.QState (Reg N) :=
  ∑ j : Fin 3, ∑ r : Fin 8, (positiveAmplitude a j r : ℂ) •
    Qatlib.Foundations.PureStateMath.Ket (embed wire outside (basis (contextFree a) j r))

/-- The very same scalar of norm one multiplies every free and blocked column. -/
theorem columns_common_phase {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire)
    (outside : Reg N) (a : Fin 4) :
    Run 1 (finiteCodeCircuit N (word wire)) (Qatlib.Foundations.PureStateMath.Ket (embed wire outside (input a))) =
      commonPhase • target wire outside a := by
  rw [columns wire hinj outside a]
  simp only [target, Finset.smul_sum, outputCoeff_phase, mul_smul]

/-- Both ket and bra retain their outside data and free/blocked contexts;
the one common phase cancels without measuring either context. -/
theorem local_raw_pair {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire)
    (outside outside' : Reg N) (a b : Fin 4) :
    labelPair (Run 1 (finiteCodeCircuit N (word wire)) (Qatlib.Foundations.PureStateMath.Ket (embed wire outside (input a))))
      (Run 1 (finiteCodeCircuit N (word wire)) (Qatlib.Foundations.PureStateMath.Ket (embed wire outside' (input b)))) =
        labelPair (target wire outside a) (target wire outside' b) := by
  rw [columns_common_phase wire hinj, columns_common_phase wire hinj,
    labelPair_smul, commonPhase_amplitudes.1, one_smul]

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle.LocalRecipe
