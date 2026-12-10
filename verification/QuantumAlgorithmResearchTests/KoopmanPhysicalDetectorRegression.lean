module

import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.PhysicalDetector

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open scoped Classical
open Real
open QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device
open PhaseEstimation InverseFourier LCUWalk PhysicalDetector

example {n L : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (hn : 3 ≤ n) (flip : MGGVertex n → MGGVertex n) (hflip : Function.Involutive flip)
    (α : ℂ) (x y τ : ℝ) (ht : 0 < τ) (htop : τ ≤ 1/16)
    (hα : (Fintype.card ((MGGSlot × Fin L) × (Bool × Bool)) : ℝ)*Complex.normSq α = 1)
    (instances : ∀ defect : MGGVertex n → MGGSlot × Fin L → Bool,
      InstanceData (bits := phaseBits τ ht) (I := I) x y α flip defect) :
    let b := phaseBits τ ht
    let z : ℂ := (x : ℂ)+(y : ℂ)*Complex.I
    let report := fun defect => if rejectsPublicly z τ then 0 else (instances defect).compiled.observed τ
    (rawTape b).count .xorForward + (rawTape b).count .xorInverse + 4 = 4*2^b ∧
    2*(tape b).length = b*(b+1) ∧
    τ*(2 : ℝ)^b < 2*(34*(32*π)) ∧
    ∀ defect : MGGVertex n → MGGSlot × Fin L → Bool,
      let e := whitenedSnapshotEnergy α z (fun a : MGGSlot × Fin L => lazySlot n a.1) defect flip
      ((∃ c, coeffNorm c = 1 ∧ e c ≤ τ^2) → 2/3 ≤ report defect) ∧
      ((∀ c, coeffNorm c = 1 → (2*τ)^2 ≤ e c) → 2/3 ≤ 1-report defect) ∧
      (¬ rejectsPublicly z τ → ∀ f s,
        lcu (margulisTransport n L defect) x y (zeroSeed (embedding α f)) 0 s =
          residual α z (fun a : MGGSlot × Fin L => lazySlot n a.1) defect f s/4) :=
  full_promise_detector hn flip hflip α x y τ ht htop hα instances

example (defect : MGGVertex 3 → MGGSlot × Fin 3 → Bool)
    (s : Seed (MGGVertex 3) (MGGSlot × Fin 3)) :
    DeviceXor.execute (paddedTransport defect) DeviceXor.forward
      (seedEncode 3 3 s,fun _ => false) =
      (seedEncode 3 3 (margulisTransport 3 3 defect s),fun _ => false) :=
  (padded_raw_transport defect s).1

example (k : ℕ) (θ : ℝ) (r : Bits k) :
    execute (tape k) (FourierOutcome.clockState k θ) r =
      amplitude (2^k) (θ-((outputIndex k r).val : ℝ)/(2 : ℝ)^k) := by
  rw [FourierOutcome.clockState_eq, execute_tape, inverse_phaseInput]

#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.singularMass_centered
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.ProjectedLCU.margulis_compressed_residual
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.LCUWalk.padded_raw_transport
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.InverseFourier.execute_tape
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.Synthesis.observed_bound
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.PhysicalDetector.full_promise_detector
