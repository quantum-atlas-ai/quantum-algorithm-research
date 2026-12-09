module

import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetTensorMoment
import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetBlockCliffordSeeds
import Mathlib.Analysis.Complex.Order

set_option autoImplicit false

namespace Qatlib.Tests.NormalizedTargetTensorMomentRegression

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.HspRecovery.SieveLaw
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Clifford3Des15.MainResults
open QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget
open scoped BigOperators ComplexOrder

/-- A validated fourth-moment replacement preserves both flags of a
complete Kraus instrument after its physical readout is coarsened.
The successful flag inherits the joint target precision budget. -/
theorem coarse_kraus_tensor_moment_replacement
    {J K : Type} [Fintype J] [Fintype K] (l m r : ℕ)
    (E : Ensemble J (l + m)) (F : Ensemble K (l + m))
    (h : ∀ x y : Fin (l + m) × Fin (l + m),
      ensembleSquareAverage E (Matrix.single x y 1) = ensembleSquareAverage F (Matrix.single x y 1))
    {Label : Type} [Fintype Label] (family : Label → Operator (l + m))
    (hComplete : (∑ k, (family k)ᴴ * family k) = 1) (keep : Label → Bool)
    (target : Operator (l + m))
    (X Y : Matrix (Fin r × Fin (l + m)) (Fin r × Fin (l + m)) ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (htrX : Matrix.trace X = 1) (htrY : Matrix.trace Y = 1)
    (η ε : ℝ) (hprep : Matrix.traceNorm (X - Y) ≤ η) :
    let I := (Instrument.ofKraus family hComplete).coarsen keep
    let IE := ensembleSandwichInstrument E I
    let IF := ensembleSandwichInstrument F I
    let A := ChannelAmplification (IE.branch true) r X
    let B := ChannelAmplification (conjBranch target) r Y
    let a := (Matrix.trace A).re
    let b := (Matrix.trace B).re
    Matrix.traceNorm (ChannelAmplification (IF.branch true) r Y - B) ≤ ε →
      (∀ o : Bool, ChannelAmplification (IE.branch o) r X =
        ChannelAmplification (IF.branch o) r X) ∧
      a ≤ 1 ∧ |a - b| ≤ η / 2 + ε ∧
      (b = 0 → B = 0 ∧ normalizedPositiveBranch B = 0 ∧ a ≤ η / 2 + ε) ∧
      (η / 2 + ε < b → b - (η / 2 + ε) ≤ a ∧ 0 < a ∧
        Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) / 2
          ≤ (η / 2 + ε) / max a b) := by
  intro I IE IF A B a b hraw
  have hFlag (o : Bool) : IE.branch o = IF.branch o :=
    ensemble_instrument_flag_eq_of_square E F h I o
  have htrace : (Matrix.trace X).re = (Matrix.trace Y).re := by rw [htrX, htrY]
  have himpl : Matrix.traceNorm (ChannelAmplification (IE.branch true) r Y - B) ≤ ε := by
    rw [hFlag]
    exact hraw
  refine ⟨fun o => congrArg (fun T => ChannelAmplification T r X) (hFlag o), ?_⟩
  simpa only [htrX, Complex.one_re] using
    normalized_target_precision (IE.branch true) (conjBranch target) (IE.cp true) (IE.tni true)
      (completelyPositive_conjBranch target) X Y hX hY htrace η ε hprep himpl

/-- A moment certificate for the actual five-dimensional compiled
ensemble keeps both output flags while charging the indexed relative
Clifford seed space. -/
theorem five_coordinate_relative_clifford_flag
    {F J : Type} [Field F] [DecidableEq F] [Fintype F] [Fintype J]
    (hF : Fintype.card F = 4)
    (E : Ensemble (RelativeCliffordSeed F) 5) (baseline : Ensemble J 5)
    (h : ∀ x y : Fin 5 × Fin 5,
      ensembleSquareAverage E (Matrix.single x y 1) =
        ensembleSquareAverage baseline (Matrix.single x y 1))
    (I : Instrument Bool 5 5) (r : ℕ) (X : Matrix (Fin r × Fin 5) (Fin r × Fin 5) ℂ) :
    Fintype.card (RelativeCliffordSeed F) = 3840 ∧
      ∀ o : Bool, ChannelAmplification ((ensembleSandwichInstrument E I).branch o) r X =
        ChannelAmplification ((ensembleSandwichInstrument baseline I).branch o) r X := by
  refine ⟨?_, ?_⟩
  · rw [relative_clifford_seed_count, hF]
  · intro o
    rw [ensemble_instrument_flag_eq_of_square E baseline h I o]

end Qatlib.Tests.NormalizedTargetTensorMomentRegression
