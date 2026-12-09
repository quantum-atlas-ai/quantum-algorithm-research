import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownTargetAffinePolar

/-! Regression for the affine polar report at zero radius and on halt. -/

open Matrix
open Qatlib.Concepts.HhlAlgorithms.Postselection
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

example (kappa : ℝ) :
    knownLeakageAffineRepair 0 kappa (fun (_ : Fin 5) (_ : Fin 1) => true) = 0 :=
  known_leakage_affine_repair_zero _ _

example (delta tau kappa : ℝ) :
    knownGuardedAffinePolarData delta tau kappa (n := 1) none = none := rfl

#print axioms known_leakage_affine_repair_zero
#print axioms known_leakage_affine_root_bounds
#print axioms known_leakage_affine_polar_error
#print axioms known_guarded_affine_polar_data_valid
#print axioms promised_guarded_affine_polar_observations
