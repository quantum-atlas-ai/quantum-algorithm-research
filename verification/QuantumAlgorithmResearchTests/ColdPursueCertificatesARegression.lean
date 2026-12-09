module

import QuantumAlgorithmResearch.BooleanSemiringMatmul.PromiseFamily
import QuantumAlgorithmResearch.HybridQueryCounting.FinitePopulationBlock
import QuantumAlgorithmResearch.InverseFreeAmplitudeAmplification.BlockedRational
import QuantumAlgorithmResearch.LocalLindbladCircuits.FiniteDilation
import QuantumAlgorithmResearch.MarkedCollisionQuery.WitnessBoundary

/-!
# Consumers of finite certificates for five open questions

The module checks the exported interfaces together, including reduction of the
inverse-free amplifier's forward and readout counters in a downstream module.
-/

set_option autoImplicit false

open QuantumAlgorithmResearch

section
open HybridQueryCounting

example : separatedPromise.q < separatedPromise.n :=
  finite_population_block_test.2.2.2.2.1
end

section
open MarkedCollisionQuery

example {n : ℕ} (adj x : Fin n → Fin n → Bool) :
    gcOr adj x = cycle5ThroughStation (gadgetAdjAt adj x) :=
  gcOr_eq_cycle5ThroughStation_gadget adj x
end

section
open InverseFreeAmplitudeAmplification.BlockedRational

example :
    mulA (mulA (flagX (1, 0, 0, 0))) = (0, 600, -175, 0) ∧
      mulB (mulB (flagX (1, 0, 0, 0))) = (0, 0, 25, 0) ∧
      uniformForwardLedger.forward = 2 ∧ uniformForwardLedger.inverse = 0 ∧
        uniformForwardLedger.control = 0 ∧ uniformForwardLedger.output = 2 :=
  ⟨forwardTwiceA, forwardTwiceB, rfl, rfl, rfl, rfl⟩

example : 576 * 3 > 2 * 625 ∧ 369 * 3 < 2 * 625 :=
  ⟨uniformForward_beats_twoResets.1, uniformForward_beats_twoResets.2.2.2⟩
end

section
open LocalLindbladCircuits

example : fullPermanent = fullIdeal ∧ fullReused = fullIdeal + 1 :=
  full_jump_population_ledger
end

section
open BooleanSemiringMatmul

example (f : (Fin 3 → Fin 2) → Fin 3) : Finset.card (successFinset 3 2 f) ≤ 8 :=
  (elementDistinctness_n3_q2 f).1
end
