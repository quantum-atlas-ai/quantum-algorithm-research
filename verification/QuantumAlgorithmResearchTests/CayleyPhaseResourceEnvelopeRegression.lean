import QuantumAlgorithmResearch.QuantumMaxCutConstructive.CayleyPhaseResourceEnvelope
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example (D K H : ℕ) {q r t d Q R T L : ℕ}
    (hq : q ≤ Q) (hr : r ≤ R) (ht : t ≤ T) (hd : d ≤ L) :
    PaidCayleyInitResources.sourceSize D K H q r t d ≤
      PaidCayleyInitResources.sourceSize D K H Q R T L :=
  CayleyInitResourceMonotonicity.sourceSize_mono D K H hq hr ht hd

-- The exponential factor is supplied only as a proven numerical upper bound.
-- It is not replaced by an exponential function of the precision bound L.
example (D K H J G : ℕ) {q r t d Q L E : ℕ}
    (hq : q ≤ Q) (hr : r ≤ Q) (ht : t ≤ Q) (hd : d ≤ L) (he : 8 ^ (d + 3) ≤ E) :
    PaidCayleyPhaseResources.sizeBudget D K H J G q r t d ≤
      CayleyPhaseResourceEnvelope.closedBound D K H J G Q L E :=
  CayleyPhaseResourceEnvelope.sizeBudget_bound D K H J G hq hr ht hd he

example (G Q L E : ℕ) : CayleyPhaseResourceEnvelope.loopBaseBound G Q L E =
    let W := 16 * (CayleyInitData.pairBound Q Q Q L + 1) * E + 24
    let n := L + 3
    1 + (2 * n + 2 + 3 * W) + n + W + n * (G * (1 + W) ^ 6) + n * W := rfl

-- All caps are quantified after the same fixed actual machine. No intermediate
-- phase, framing header or subroutine execution is an input assumption.
example : ∃ (states D K H J G C : ℕ) (M : TM0.Machine Symbol (Fin (states + 1))),
    0 < D ∧ 0 < K ∧ 0 < H ∧ 0 < J ∧ 0 < G ∧ 0 < C ∧
    ∀ q r t d Q L E : ℕ, q ≤ Q → r ≤ Q → t ≤ Q → d ≤ L → 8 ^ (d + 3) ≤ E →
      Runs M (natBits q ++ (natBits r ++ (natBits t ++ natBits d)))
        (GaussianCodec.encode (RedundantCayley.phaseData q ((r : ℤ) - t) d))
        (C * CayleyPhaseResourceEnvelope.closedBound D K H J G Q L E)
        (C * CayleyPhaseResourceEnvelope.closedBound D K H J G Q L E) := by
  obtain ⟨states, D, K, H, J, G, C, M, hD, hK, hH, hJ, hG, hC, hM⟩ :=
    PaidCayleyPhaseResources.raw_phase
  refine ⟨states, D, K, H, J, G, C, M, hD, hK, hH, hJ, hG, hC, ?_⟩
  intro q r t d Q L E hq hr ht hd he
  have hb := Nat.mul_le_mul_left C
    (CayleyPhaseResourceEnvelope.sizeBudget_bound D K H J G hq hr ht hd he)
  exact runs_mono (hM q r t d) hb hb

-- At precision zero, E=512 covers the three genuine terminal squares.
example (D K H J G : ℕ) {q r t Q : ℕ} (hq : q ≤ Q) (hr : r ≤ Q) (ht : t ≤ Q) :
    PaidCayleyPhaseResources.sizeBudget D K H J G q r t 0 ≤
      CayleyPhaseResourceEnvelope.closedBound D K H J G Q 0 512 :=
  CayleyPhaseResourceEnvelope.sizeBudget_bound D K H J G hq hr ht le_rfl (by decide)
