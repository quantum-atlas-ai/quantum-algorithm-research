module

import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetPaddedTwirl
import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetBlockCliffordSeeds

set_option autoImplicit false

namespace Qatlib.Tests.NormalizedTargetPaddedTwirlRegression

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.HspRecovery.SieveLaw
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Clifford3Des15.MainResults
open QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget
open scoped BigOperators ComplexOrder

/-- An intertwining three-qubit implementation of the finite Clifford
word preserves both coarse Kraus flags on the supplied joint input
and inherits the original precision budget in physical coordinates. -/
theorem selector_clifford_kraus_precision
    {F : Type} [Field F] [DecidableEq F] [Fintype F]
    (L : Ensemble (RelativeCliffordSeed F) 5) (P : Ensemble (RelativeCliffordSeed F) 8)
    (hw : ∀ j, P.wt j = L.wt j)
    (hcode : ∀ j, P.op j * selectorCode = selectorCode * L.op j)
    {Label : Type} [Fintype Label] (family : Label → Operator 5)
    (hComplete : (∑ k, (family k)ᴴ * family k) = 1) (keep : Label → Bool)
    (target : Operator 5) (r : ℕ)
    (X Y : Matrix (Fin r × Fin 5) (Fin r × Fin 5) ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (htrX : Matrix.trace X = 1) (htrY : Matrix.trace Y = 1)
    (η ε : ℝ) (hprep : Matrix.traceNorm (X - Y) ≤ η) :
    let I := (Instrument.ofKraus family hComplete).coarsen keep
    let IL := ensembleSandwichInstrument L I
    let IP := ensembleSandwichInstrument P
      (isometryPad I selectorCode selectorCode_isometry selectorCode selectorCode_isometry)
    let A := ChannelAmplification (IP.branch (some true)) r (encodeTwirlJoint selectorCode X)
    let B := encodeTwirlJoint selectorCode (ChannelAmplification (conjBranch target) r Y)
    let p := (Matrix.trace A).re
    let q := (Matrix.trace B).re
    Matrix.traceNorm (ChannelAmplification (IL.branch true) r Y -
      ChannelAmplification (conjBranch target) r Y) ≤ ε →
      (∀ o : Bool, ChannelAmplification (IP.branch (some o)) r (encodeTwirlJoint selectorCode X) =
        encodeTwirlJoint selectorCode (ChannelAmplification (IL.branch o) r X)) ∧
      ChannelAmplification (IP.branch none) r (encodeTwirlJoint selectorCode X) = 0 ∧
      p ≤ 1 ∧ |p - q| ≤ η / 2 + ε ∧
      (q = 0 → B = 0 ∧ normalizedPositiveBranch B = 0 ∧ p ≤ η / 2 + ε) ∧
      (η / 2 + ε < q → q - (η / 2 + ε) ≤ p ∧ 0 < p ∧
        Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) / 2
          ≤ (η / 2 + ε) / max p q) := by
  intro I IL IP A B p q hraw
  have hflags := encoded_ensemble_twirl_flags L P selectorCode selectorCode_isometry hw hcode I X
  refine ⟨hflags.1, hflags.2, ?_⟩
  let A0 := ChannelAmplification (IL.branch true) r X
  let B0 := ChannelAmplification (conjBranch target) r Y
  have hA : A = encodeTwirlJoint selectorCode A0 := hflags.1 true
  have hp : p = (Matrix.trace A0).re := by
    change (Matrix.trace A).re = _
    rw [hA, encodeTwirlJoint_trace selectorCode selectorCode_isometry]
  have hq : q = (Matrix.trace B0).re := by
    change (Matrix.trace (encodeTwirlJoint selectorCode B0)).re = _
    rw [encodeTwirlJoint_trace selectorCode selectorCode_isometry]
  have hdist : Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) =
      Matrix.traceNorm (normalizedPositiveBranch A0 - normalizedPositiveBranch B0) := by
    change Matrix.traceNorm (normalizedPositiveBranch A -
      normalizedPositiveBranch (encodeTwirlJoint selectorCode B0)) = _
    rw [hA, encodeTwirlJoint_normalized selectorCode selectorCode_isometry,
      encodeTwirlJoint_normalized selectorCode selectorCode_isometry, ← map_sub,
      encodeTwirlJoint_traceNorm selectorCode selectorCode_isometry]
  have htrace : (Matrix.trace X).re = (Matrix.trace Y).re := by rw [htrX, htrY]
  have hprecision := normalized_target_precision (IL.branch true) (conjBranch target)
    (IL.cp true) (IL.tni true) (completelyPositive_conjBranch target) X Y hX hY htrace η ε hprep hraw
  rw [hp, hq, hdist]
  refine ⟨?_, hprecision.2.1, ?_, hprecision.2.2.2⟩
  · simpa only [htrX, Complex.one_re] using hprecision.1
  · intro hz
    obtain ⟨hB0, hnB0, hbound⟩ := hprecision.2.2.1 hz
    have hB : B = 0 := by
      change encodeTwirlJoint selectorCode B0 = 0
      rw [show B0 = 0 from hB0, map_zero]
    have hnB : normalizedPositiveBranch B = 0 := by
      change normalizedPositiveBranch (encodeTwirlJoint selectorCode B0) = 0
      rw [encodeTwirlJoint_normalized selectorCode selectorCode_isometry,
        show normalizedPositiveBranch B0 = 0 from hnB0, map_zero]
    exact ⟨hB, hnB, hbound⟩

/-- Apply the final selector-code guard to an actual coarse Kraus
instrument. Its joint target budget is measured on the compressed paid
words, which can leak outside the physical code before the final guard. -/
theorem guarded_selector_clifford_kraus_precision
    {F : Type} [Field F] [DecidableEq F] [Fintype F]
    (P : Ensemble (RelativeCliffordSeed F) 8)
    {Label : Type} [Fintype Label] (family : Label → Operator 5)
    (hComplete : (∑ k, (family k)ᴴ * family k) = 1) (keep : Label → Bool)
    (target : Operator 5) (r : ℕ)
    (X Y : Matrix (Fin r × Fin 5) (Fin r × Fin 5) ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (htrX : Matrix.trace X = 1) (htrY : Matrix.trace Y = 1)
    (η ε : ℝ) (hprep : Matrix.traceNorm (X - Y) ≤ η) :
    let I := (Instrument.ofKraus family hComplete).coarsen keep
    let S := guardedPaddedFlag P selectorCode selectorCode_isometry I true
    let A := ChannelAmplification S r X
    let B := encodeTwirlJoint selectorCode (ChannelAmplification (conjBranch target) r Y)
    let p := (Matrix.trace A).re
    let q := (Matrix.trace B).re
    Matrix.traceNorm (ChannelAmplification (compressedPaddedTwirl P selectorCode (I.branch true)) r Y -
      ChannelAmplification (conjBranch target) r Y) ≤ ε →
      (∀ j,
        let D := (1 - rangeProjector selectorCode) * P.op j * selectorCode
        let C := compress selectorCode (P.op j) selectorCode
        Dᴴ * D = 1 - Cᴴ * C) ∧
      (∀ o : Bool, ChannelAmplification (guardedPaddedFlag P selectorCode selectorCode_isometry I o) r X =
        encodeTwirlJoint selectorCode
          (ChannelAmplification (compressedPaddedTwirl P selectorCode (I.branch o)) r X)) ∧
      p ≤ 1 ∧ |p - q| ≤ η / 2 + ε ∧
      (q = 0 → B = 0 ∧ normalizedPositiveBranch B = 0 ∧ p ≤ η / 2 + ε) ∧
      (η / 2 + ε < q → q - (η / 2 + ε) ≤ p ∧ 0 < p ∧
        Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) / 2
          ≤ (η / 2 + ε) / max p q) := by
  intro I S A B p q hraw
  have hEncode :
      ChannelAmplification (conjBranch (selectorCode * target)) r Y = B := by
    rw [← conjBranch_comp]
    change ChannelAmplification (conjBranch selectorCode) r
      (ChannelAmplification (conjBranch target) r Y) = B
    rw [channelAmplification_conjBranch]
    rfl
  have hMass : (Matrix.trace X).re = (Matrix.trace Y).re := by rw [htrX, htrY]
  have hPhysical :
      Matrix.traceNorm (ChannelAmplification S r Y -
        ChannelAmplification (conjBranch (selectorCode * target)) r Y) ≤ ε := by
    change Matrix.traceNorm (ChannelAmplification
      (guardedPaddedFlag P selectorCode selectorCode_isometry I true) r Y -
        ChannelAmplification (conjBranch (selectorCode * target)) r Y) ≤ ε
    rw [guarded_padded_flag_reference, hEncode]
    change Matrix.traceNorm (encodeTwirlJoint selectorCode
      (ChannelAmplification (compressedPaddedTwirl P selectorCode (I.branch true)) r Y) -
        encodeTwirlJoint selectorCode (ChannelAmplification (conjBranch target) r Y)) ≤ ε
    rw [← map_sub, encodeTwirlJoint_traceNorm selectorCode selectorCode_isometry]
    exact hraw
  have hCP := guarded_padded_flag_cp_tni P selectorCode selectorCode_isometry I true
  refine ⟨fun j => padded_leakage_gram (P.op j) (P.op_unitary j) selectorCode selectorCode_isometry,
    fun o => guarded_padded_flag_reference P selectorCode selectorCode_isometry I o X, ?_⟩
  simpa only [htrX, Complex.one_re, hEncode] using
    normalized_target_precision S (conjBranch (selectorCode * target)) hCP.1 hCP.2
      (completelyPositive_conjBranch _) X Y hX hY hMass η ε hprep hPhysical

end Qatlib.Tests.NormalizedTargetPaddedTwirlRegression
