import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyPhaseResources
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- All runtime inputs are the four original natural fields. The same actual
-- machine computes the angle, initialization, d+3, framing and original loop.
example : ∃ (states D K H J G C : ℕ) (M : TM0.Machine Symbol (Fin (states + 1))),
    0 < D ∧ 0 < K ∧ 0 < H ∧ 0 < J ∧ 0 < G ∧ 0 < C ∧ ∀ q r t d : ℕ,
      Runs M (natBits q ++ (natBits r ++ (natBits t ++ natBits d)))
        (GaussianCodec.encode (RedundantCayley.phaseData q ((r : ℤ) - t) d))
        (C * PaidCayleyPhaseResources.sizeBudget D K H J G q r t d)
        (C * PaidCayleyPhaseResources.sizeBudget D K H J G q r t d) :=
  PaidCayleyPhaseResources.raw_phase

-- Zero precision still uses the three original terminal squares, with no
-- canonical-zero or rational-value replacement of the resulting fields.
example : ∃ (states D K H J G C : ℕ) (M : TM0.Machine Symbol (Fin (states + 1))),
    0 < D ∧ 0 < K ∧ 0 < H ∧ 0 < J ∧ 0 < G ∧ 0 < C ∧ ∀ q r t : ℕ,
      Runs M (natBits q ++ (natBits r ++ (natBits t ++ natBits 0)))
        (GaussianCodec.encode (RedundantCayley.loop
          (RedundantCayley.init (RedundantCayley.smallAngle q ((r : ℤ) - t) 0) 0) 3))
        (C * PaidCayleyPhaseResources.sizeBudget D K H J G q r t 0)
        (C * PaidCayleyPhaseResources.sizeBudget D K H J G q r t 0) := by
  obtain ⟨states, D, K, H, J, G, C, M, hD, hK, hH, hJ, hG, hC, hM⟩ :=
    PaidCayleyPhaseResources.raw_phase
  refine ⟨states, D, K, H, J, G, C, M, hD, hK, hH, hJ, hG, hC, ?_⟩
  intro q r t
  have h := hM q r t 0
  rw [GaussianIterationSize.phaseData_eq_loop] at h
  exact h
