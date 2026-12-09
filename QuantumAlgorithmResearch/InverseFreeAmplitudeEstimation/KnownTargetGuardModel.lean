import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownPhaseLeakageProtocol
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownCalibrationProtocol
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.HhlAlgorithms.Postselection
open Qatlib.Concepts.HhlAlgorithms.Postselection.SignalProcessing

/-! # Guarded joint acquisition on every known calibration record

A failed known guard executes no query and returns none. Its mass is obtained
from the same initialized register's Born rule and an identity Kraus branch.
The good guard executes the full phase/leakage family, retaining all records.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
variable {d : ℕ}

abbrev KnownGuardedJointRecord (delta tau : ℝ) (n : ℕ) := Option (KnownPhaseLeakageRecord delta tau n)

noncomputable def knownGuardedJointProgram (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m zero : Fin d) (delta tau : ℝ) (n : ℕ) (r : KnownPhaseLeakageCoins delta tau) :
    List (FreshStep (Fin d) (knownPhaseLeakageSize delta tau n)) :=
  if knownCalibrationValid Pi U0 v then knownPhaseLeakageProgram Pi U0 v p m zero delta tau n r else []

noncomputable def knownGuardedJointKraus (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (n : ℕ)
    (out : KnownGuardedJointRecord delta tau n) :
    Matrix (FreshRegister (Fin d) (knownPhaseLeakageSize delta tau n))
      (FreshRegister (Fin d) (knownPhaseLeakageSize delta tau n)) ℂ :=
  if knownCalibrationValid Pi U0 v then
    match out with
    | none => 0
    | some omega => freshFamilyKraus (knownPhaseLeakageSize delta tau n)
        (knownPhaseLeakageKraus Pi U0 v p m hpm delta tau n)
        (encodeFreshOutcomes (knownPhaseLeakageSize delta tau n) (knownPhaseLeakageRecordsEquiv delta tau n omega))
  else match out with
    | none => 1
    | some _ => 0

/-- Actual weighted physical mass, including the initialized fallback register. -/
noncomputable def knownGuardedJointCoinMass (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (n : ℕ)
    (r : KnownPhaseLeakageCoins delta tau) (out : KnownGuardedJointRecord delta tau n) : ℝ :=
  knownPhaseLeakageCoinWeight delta tau *
    Qatlib.Foundations.PureStateMath.MeasureProb (ApplyGate (knownGuardedJointKraus Pi U0 v p m hpm delta tau n out)
      (ApplyGate (evaluateFresh U 1 (knownGuardedJointProgram Pi U0 v p m zero delta tau n r))
        (Qatlib.Foundations.PureStateMath.Ket (freshZero zero (knownPhaseLeakageSize delta tau n))))) Finset.univ

/-- All preselected finite pulse coins are marginalized, also on the halted branch. -/
noncomputable def knownGuardedJointMass (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (n : ℕ)
    (out : KnownGuardedJointRecord delta tau n) : ℝ :=
  ∑ r : KnownPhaseLeakageCoins delta tau,
    knownGuardedJointCoinMass Pi U U0 v p m zero hpm delta tau n r out

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
