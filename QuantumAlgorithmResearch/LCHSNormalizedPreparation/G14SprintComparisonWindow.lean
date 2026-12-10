module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintComparisonCharges
public import Qatlib.Papers.KoopmanSim26.StatePrep.LowerBoundSchedule
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum

/-! # A dyadic round schedule for measured LCU

A single fair record splits into a branch bit and a uniformly sampled round.
The zero-round branch covers large initial success, and the uniform branch
covers the regime where the amplification window matures.
-/

public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution.ThreeTerm

open Matrix
open Qatlib.Concepts.SpinorSampling.NativeRecords.ShiftCircuit
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Papers.KoopmanSim26.StatePrep
open scoped BigOperators

/-- Interpret the high fair bit as the branch and the remaining bits as a uniform index. -/
def dyadicCoinPair (bits : ℕ) : CoinRecord (bits + 1) ≃ Bool × Fin (2 ^ bits) :=
  (finCongr (by rw [pow_succ, Nat.mul_comm])).trans
    (finProdFinEquiv.symm.trans (Equiv.prodCongr boolEquivFin2.symm (Equiv.refl _)))

/-- Select zero rounds on the true branch and the uniform index on the false branch. -/
def dyadicLCURound (bits : ℕ) (record : CoinRecord (bits + 1)) : ℕ :=
  LowerSchedule.chosenRound (dyadicCoinPair bits record)

/-- Every finite index occurs verbatim in the uniform branch of the actual fair schedule. -/
theorem dyadicLCURound_pair (bits : ℕ) (z : Bool × Fin (2 ^ bits)) :
    dyadicLCURound bits ((dyadicCoinPair bits).symm z) = LowerSchedule.chosenRound z := by
  rw [dyadicLCURound, Equiv.apply_symm_apply]

/-- All actual records carry the exact weight of the Boolean-by-uniform schedule. -/
private theorem dyadicCoinWeight (bits : ℕ) :
    coinWeight (bits + 1) = 1 / (2 * ((2 ^ bits : ℕ) : ℝ)) := by
  simp [coinWeight, pow_succ, mul_comm, one_div]

/-- The measured word family has a one-eighth floor when its physical flag masses coincide
with the prepared-AA masses and the lower bound on the actual initial marked probability
makes the chosen window mature. The explicit mass equality allows harmless global phases. -/
theorem dyadicLCU_success_floor {A I : Type} [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] {q : ℕ} (layout : A × I ≃ Reg q) (flag : A)
    (U : Matrix I I ℂ) (bits : ℕ) (words : CoinRecord (bits + 1) → Word q)
    (P : Matrix (A × I) (A × I) ℂ) (seed : A × I) (hP : P ∈ Matrix.unitaryGroup (A × I) ℂ)
    (hPhysical : ∀ j, acceptedMass (shotAccepted layout flag U words j) =
      MeasureProb (LowerSchedule.runState P seed (flagEvent flag) (dyadicCoinPair bits j))
        (flagEvent flag))
    (hWindow : 1 ≤ ((2 ^ bits : ℕ) : ℝ) *
      Real.sqrt (MeasureProb (preparedAAState P seed) (flagEvent flag))) :
    (1 / 8 : ℝ) ≤ shotSuccessMass layout flag U words := by
  let S := flagEvent (I := I) flag
  have hMass : shotSuccessMass layout flag U words = LowerSchedule.success P seed S (2 ^ bits) := by
    unfold shotSuccessMass LowerSchedule.success
    apply Fintype.sum_equiv (dyadicCoinPair bits)
    intro j
    rw [hPhysical, dyadicCoinWeight]
  rw [hMass]
  have h₀ : 0 < MeasureProb (preparedAAState P seed) S := by
    by_contra! hz
    rw [Real.sqrt_eq_zero_of_nonpos hz, mul_zero] at hWindow
    norm_num at hWindow
  have h₁ : MeasureProb (preparedAAState P seed) S ≤ 1 :=
    measureProb_le_one (normalized_applyGate hP (normalized_ket seed)) S
  exact LowerSchedule.mature_window_success P hP seed S (2 ^ bits) (pow_pos (by decide) _)
    h₀ h₁ hWindow

/-- The same encoded fair-word controller reaches the requested failure tolerance under the
physical mass and maturity conditions, using its actual capped measured run. -/
theorem dyadicLCU_cached_success {A I : Type} [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] {q : ℕ} (layout : A × I ≃ Reg q) (flag : A)
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (bits : ℕ) (words : CoinRecord (bits + 1) → Word q) (hw : ∀ j, ∀ op ∈ words j, opcodeLegal op)
    (P : Matrix (A × I) (A × I) ℂ) (seed : A × I) (hP : P ∈ Matrix.unitaryGroup (A × I) ℂ)
    (hPhysical : ∀ j, acceptedMass (shotAccepted layout flag U words j) =
      MeasureProb (LowerSchedule.runState P seed (flagEvent flag) (dyadicCoinPair bits j))
        (flagEvent flag))
    (hWindow : 1 ≤ ((2 ^ bits : ℕ) : ℝ) *
      Real.sqrt (MeasureProb (preparedAAState P seed) (flagEvent flag)))
    (ζ : ℚ) (hζ : 0 < ζ) :
    1 - (ζ : ℝ) ≤ (cachedRun layout flag U (decodeAmplifiedFrame q)
      (fun j => amplifiedFrameBits (words j)) (16 * rationalFailurePrecision ζ) (fun _ => none)).success := by
  rw [cachedRun_eq_cappedRun layout flag U (decodeAmplifiedFrame q)
    (fun j => amplifiedFrameBits (words j)) words
    (fun j => decodeAmplifiedFrame_roundtrip (words j) (hw j)) _ _ (fun _ => .inl rfl)]
  have hFloor := dyadicLCU_success_floor layout flag U bits words P seed hP hPhysical hWindow
  exact cappedRun_success_bound layout flag U words hU hw
    ((by norm_num : (1 / 16 : ℝ) ≤ 1 / 8).trans hFloor) _
    (rationalFailurePrecision_bound ζ hζ)

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution.ThreeTerm
