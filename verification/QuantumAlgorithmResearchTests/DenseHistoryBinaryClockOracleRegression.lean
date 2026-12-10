import QuantumAlgorithmResearch.DenseHistory.BinaryClockSignalWord
import QuantumAlgorithmResearch.DenseHistory.SingleControlledOracleBridge
import Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanSubstitution
import QuantumAlgorithmResearch.DenseHistory.BinaryClockSingleCU
import QuantumAlgorithmResearch.DenseHistory.BinaryClockSignalInitialization
import QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosOracle
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
import Qatlib.Concepts.BlockEncoding.LCU
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! An actual supplied Halmos block feeds the binary midpoint program; its
list constructor has no hidden-field input. The separate single-CU bridge
is exercised on arbitrary old controls/data, including backward queries.
The binary program here still explicitly supplies the nested oracle. -/
set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearchTests.DenseHistoryBinaryClockOracleRegression
open Matrix Qatlib
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexOrder

private abbrev boolPrefixDecidableEq {X : Type} (hX : DecidableEq X) :
    DecidableEq (Bool × X) := @instDecidableEqProd Bool X instDecidableEqBool hX

private abbrev simulatorDecidableEq :
    DecidableEq (BinaryClockSignalWord.SimulatorSpace (Bool × Bool)) :=
  boolPrefixDecidableEq (boolPrefixDecidableEq (boolPrefixDecidableEq
    (boolPrefixDecidableEq instDecidableEqBool)))

private abbrev physicalDecidableEq (q : ℕ) :
    DecidableEq (BinaryClockSignalWord.Physical q (Bool × Bool)) :=
  @instDecidableEqProd (Reg q) _
    (@Fintype.decidablePiFintype (Fin q) (fun _ => Bool)
      (fun _ => instDecidableEqBool) (Fin.fintype q))
    (boolPrefixDecidableEq simulatorDecidableEq)

private noncomputable abbrev physicalEvaluate (q : ℕ)
    (U : Matrix (BinaryClockSignalWord.Physical q (Bool × Bool))
      (BinaryClockSignalWord.Physical q (Bool × Bool)) ℂ)
    (cs : List (AdjointStep (BinaryClockSignalWord.Physical q (Bool × Bool)))) :=
  @evaluate (BinaryClockSignalWord.Physical q (Bool × Bool)) inferInstance
    (physicalDecidableEq q) U cs

private noncomputable abbrev singleEvaluate (q : ℕ)
    (U : Matrix (BinaryClockSingleCU.New q (Bool × Bool))
      (BinaryClockSingleCU.New q (Bool × Bool)) ℂ)
    (cs : List (AdjointStep (BinaryClockSingleCU.New q (Bool × Bool)))) :=
  @evaluate (BinaryClockSingleCU.New q (Bool × Bool)) inferInstance
    (@instDecidableEqProd Bool _ instDecidableEqBool (physicalDecidableEq q)) U cs

private theorem actualEncoding (h : ℝ) (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    ProjectedUnitaryEncoding (OneSiteHalmosOracle.normalizedH 2 h)
      (OneSiteHalmosOracle.oracle 2 h) (encodingFiber false) (encodingFiber false) := by
  refine ⟨OneSiteHalmosOracle.oracle_unitary 2 h (by norm_num) hh (by linarith),
    encodingFiber_isIsometry false, encodingFiber_isIsometry false, ?_⟩
  simpa only [OneSiteHalmosOracle.normalizedH, OneSiteHalmosOracle.normalization] using
    OneSiteHalmosOracle.oracle_compressed_corner 2 h (by norm_num)

private theorem actualHermitian (h : ℝ) (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    (OneSiteHalmosOracle.normalizedH 2 h).IsHermitian := by
  have he := (OneSiteHalmosOracle.hamiltonian_posSemidef 2 h (by norm_num) hh
    (by linarith)).isHermitian
  change (OneSiteHalmosOracle.normalizedH 2 h)ᴴ = _
  simp only [OneSiteHalmosOracle.normalizedH, Matrix.conjTranspose_smul, he.eq]
  simp

example (h : ℝ) (hh : 0 ≤ h) (hh1 : h ≤ 1) (q k : ℕ) (tau : ℚ)
    (psi : Qatlib.Foundations.PureStateMath.QState (Reg q × Bool)) :
    ‖toEuclidean_fromVec
      (physicalEvaluate q (BinaryClockSignalWord.nestedOracle q (OneSiteHalmosOracle.oracle 2 h))
        (BinaryClockSignalWord.instructions q (encodingFiber (I := Bool) false) tau k) *ᵥ
          (BinaryClockSignalWord.commonFrame q (encodingFiber (I := Bool) false) *ᵥ psi) -
        BinaryClockSignalWord.commonFrame q (encodingFiber (I := Bool) false) *ᵥ
          (Qatlib.Concepts.BlockEncoding.LCU.select (fun x : Reg q => hamiltonianEvolution (OneSiteHalmosOracle.normalizedH 2 h)
            ((tau * FilteredEvolution.Clock.rationalMidpoint (2^q)
              (FilteredEvolution.Clock.clockLabel q x) : ℚ) : ℝ)) *ᵥ psi))‖ ≤
      ((q+1 : ℕ) : ℝ) * (1/2 : ℝ)^k * ‖toEuclidean_fromVec psi‖ :=
  BinaryClockSignalWord.instructions_full_output_error (H := Bool × Bool) (I := Bool) q
    (OneSiteHalmosOracle.normalizedH 2 h) (OneSiteHalmosOracle.oracle 2 h)
    (encodingFiber (I := Bool) false) tau k
    (actualHermitian h hh hh1) (actualEncoding h hh hh1) psi

example (h : ℝ) (hh : 0 ≤ h) (hh1 : h ≤ 1) (q k : ℕ) (tau : ℚ)
    (psi : Qatlib.Foundations.PureStateMath.QState (Reg q × Bool)) :
    ‖toEuclidean_fromVec
      (singleEvaluate q (BinaryClockSingleCU.oracle q (OneSiteHalmosOracle.oracle 2 h))
        (BinaryClockSingleCU.instructions q (encodingFiber (I := Bool) false) tau k) *ᵥ
          (BinaryClockSingleCU.initialFrame q (encodingFiber (I := Bool) false) *ᵥ psi) -
        BinaryClockSingleCU.initialFrame q (encodingFiber (I := Bool) false) *ᵥ
          (BinaryClockSignalWord.target q (OneSiteHalmosOracle.normalizedH 2 h) tau
            (DyadicClockPulses.axes q) *ᵥ psi))‖ ≤
      ((q+1 : ℕ) : ℝ) * (1/2 : ℝ)^k * ‖toEuclidean_fromVec psi‖ :=
  BinaryClockSingleCU.instructions_full_output_error q
    (OneSiteHalmosOracle.normalizedH 2 h) (OneSiteHalmosOracle.oracle 2 h)
    (encodingFiber (I := Bool) false) tau k
    (actualHermitian h hh hh1) (actualEncoding h hh hh1) psi

example (h : ℝ) (hh : 0 ≤ h) (hh1 : h ≤ 1) (q k : ℕ) (tau : ℚ) :
    (adjointQueryCount (BinaryClockSingleCU.instructions q
      (encodingFiber (I := Bool) false) tau k) : ℚ) ≤
      27 * (((q+1 : ℕ) : ℚ) + 2*|tau|) *
        (128 * ((k+Nat.clog 2 (BinaryClockSignalCost.rMax tau)+16 : ℕ) : ℚ) + 1) :=
  BinaryClockSingleCU.instructions_query_bound q
    (OneSiteHalmosOracle.normalizedH 2 h) (OneSiteHalmosOracle.oracle 2 h)
    (encodingFiber (I := Bool) false) tau k
    (actualHermitian h hh hh1) (actualEncoding h hh hh1)

example (psi : Qatlib.Foundations.PureStateMath.QState Bool) :
    @evaluate (BinaryClockSignalWord.SimulatorSpace (Bool × Bool)) inferInstance
        simulatorDecidableEq 1 BinaryClockSignalInitialization.word *ᵥ
      (BinaryClockSignalInitialization.baseFrame (encodingFiber (I := Bool) false) *ᵥ psi) =
    BinaryClockSignalWord.simulatorFrame (encodingFiber (I := Bool) false) *ᵥ psi :=
  BinaryClockSignalInitialization.coherent _ (encodingFiber (I := Bool) false) psi

example {H : Type} [Fintype H] [DecidableEq H]
    (U : Matrix H H ℂ) (backward : Bool)
    (psi : Qatlib.Foundations.PureStateMath.QState (SingleControlledOracleBridge.Logical H)) :
    evaluate (SingleControlledOracleBridge.supplied U)
      (SingleControlledOracleBridge.word backward) *ᵥ
        (SingleControlledOracleBridge.frame *ᵥ psi) =
      SingleControlledOracleBridge.frame *ᵥ
        (SingleControlledOracleBridge.reference (if backward then Uᴴ else U) *ᵥ psi) :=
  SingleControlledOracleBridge.word_coherent U backward psi

example {H : Type} [Fintype H] [DecidableEq H] (backward : Bool) :
    adjointQueryCount (SingleControlledOracleBridge.word (H := H) backward) = 1 ∧
      adjointGateCount (SingleControlledOracleBridge.word (H := H) backward) = 2 :=
  SingleControlledOracleBridge.word_counts backward

example {H : Type} [Fintype H] [DecidableEq H]
    (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (cs : List (AdjointStep H)) (psi : Qatlib.Foundations.PureStateMath.QState H) :
    evaluate (parallelOracle (J := Bool) U)
      (Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.instructions [.forward] cs) *ᵥ
        (Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.frame *ᵥ psi) =
      Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.frame *ᵥ (evaluate U cs *ᵥ psi) := by
  apply Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.coherent _ U [.forward] cs
    (parallelOracle_unitary hU) hU
    (by simp [Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.forward_cons_iff])
  simpa only [evaluate, instructionMatrix, Matrix.mul_one] using
    Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.parallel_frame U

end QuantumAlgorithmResearchTests.DenseHistoryBinaryClockOracleRegression
