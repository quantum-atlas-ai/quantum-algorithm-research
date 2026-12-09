import QuantumAlgorithmResearch.QuantumMaxCutConstructive.CayleyPhaseData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example (q r t d : ℕ) : RedundantCayley.phaseData q ((r : ℤ) - t) d =
    RedundantCayley.loop (CayleyInitData.model q r t d) (d + 3) :=
  CayleyPhaseData.model_eq_loop q r t d

example (q r t d : ℕ) : CayleyPhaseData.originalInput q r t d =
    natBits q ++ (natBits r ++ (natBits t ++ natBits d)) := rfl

example (q r t d : ℕ) : CayleyPhaseData.loopInput q r t d =
    natBits (d + 3) ++ framed (GaussianCodec.encode
      (RedundantCayley.init (RedundantCayley.smallAngle q ((r : ℤ) - t) d) d)) := rfl

example (q r t d : ℕ) : CayleyPhaseData.trajectoryWidth q r t d =
    16 * (CayleyInitData.pairBound q r t d + 1) * 8 ^ (d + 3) + 24 := rfl

example (q r t d : ℕ) {j : ℕ} (hj : j ≤ d + 3) :
    (GaussianCodec.encode ((RedundantCayley.square^[j])
      (CayleyInitData.model q r t d))).length ≤
      16 * (CayleyInitData.pairBound q r t d + 1) * 8 ^ (d + 3) + 24 :=
  CayleyPhaseData.trajectory_length_bound q r t d hj

example (q r t d : ℕ) :
    (PaidAngleInput.input q r t d).length ≤ CayleyPhaseData.width q r t d ∧
    (natBits d).length ≤ CayleyPhaseData.width q r t d ∧
    (GaussianCodec.encode (CayleyInitData.model q r t d)).length ≤ CayleyPhaseData.width q r t d ∧
    (natBits (d + 3) ++ framed (GaussianCodec.encode (CayleyInitData.model q r t d))).length ≤
      CayleyPhaseData.width q r t d ∧
    (GaussianCodec.encode (RedundantCayley.phaseData q ((r : ℤ) - t) d)).length ≤
      CayleyPhaseData.width q r t d := CayleyPhaseData.codec_lengths q r t d

-- Precision zero still performs the original three terminal squarings.
example (q r t : ℕ) : CayleyPhaseData.model q r t 0 =
    RedundantCayley.loop (CayleyInitData.model q r t 0) 3 :=
  CayleyPhaseData.model_eq_loop q r t 0

example : CayleyPhaseData.originalInput 0 0 0 0 = [false, false, false, false] := rfl
