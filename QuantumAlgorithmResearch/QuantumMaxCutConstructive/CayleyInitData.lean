import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSmallAngleResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyNumerators
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianCodec
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
/-! Original Cayley initialization objects and the actual stored-field bounds.
The data here fix the shared interface for the physical source and its final
resource consumer; these definitions alone do not supply an execution.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.CayleyInitData
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

def angle (q r t d : ℕ) : Frac := PaidSmallAngleSource.angle q r t d
def denominator (d : ℕ) : Frac := ofNat (2 * 2 ^ d)
def argument (q r t d : ℕ) : Frac := div (angle q r t d) (denominator d)
def realValue (q r t d : ℕ) : Frac :=
  div (PaidCayleyNumerators.realNum (argument q r t d)) (PaidCayleyNumerators.den (argument q r t d))
def imagValue (q r t d : ℕ) : Frac :=
  div (PaidCayleyNumerators.imagNum (argument q r t d)) (PaidCayleyNumerators.den (argument q r t d))
def model (q r t d : ℕ) : RedundantCayley.Gaussian := RedundantCayley.init (angle q r t d) d
def argBound (q r t d : ℕ) : ℕ := RedundantCayley.piBudget d + q + r + t + d + 7
def pairBound (q r t d : ℕ) : ℕ := 4 * (argBound q r t d + 2)
def width (q r t d : ℕ) : ℕ := 64 * (RedundantCayley.piBudget d + q + r + t + d + 20) + 100

theorem model_eq (q r t d : ℕ) : model q r t d = (realValue q r t d, imagValue q r t d) := by
  simp only [model, RedundantCayley.init, realValue, imagValue, argument, denominator,
    PaidCayleyNumerators.realNum, PaidCayleyNumerators.imagNum, PaidCayleyNumerators.den,
    PaidCayleyNumerators.squareValue]

theorem denominator_bound (d : ℕ) : Bound (d + 1) (denominator d) :=
  ofNat_bound (by rw [Nat.pow_succ]; omega)

theorem argument_bound (q r t d : ℕ) : Bound (argBound q r t d) (argument q r t d) := by
  exact mono (div_bound (PaidSmallAngleResources.angle_bound q r t d) (denominator_bound d))
    (by unfold argBound; omega)

theorem model_bound (q r t d : ℕ) : RedundantCayley.PairBound (pairBound q r t d) (model q r t d) := by
  apply RedundantCayley.pair_mono (RedundantCayley.init_bound (PaidSmallAngleResources.angle_bound q r t d) d)
  unfold pairBound argBound
  omega

theorem real_bound (q r t d : ℕ) : Bound (pairBound q r t d) (realValue q r t d) := by
  have h := model_bound q r t d
  rw [model_eq] at h
  exact h.1

theorem imag_bound (q r t d : ℕ) : Bound (pairBound q r t d) (imagValue q r t d) := by
  have h := model_bound q r t d
  rw [model_eq] at h
  exact h.2

theorem input_length_bound (q r t d : ℕ) : (PaidAngleInput.input q r t d).length ≤ width q r t d := by
  apply (PaidSmallAngleResources.input_length_bound q r t d).trans
  unfold PaidSmallAngleResources.width width
  omega

theorem codec_lengths (q r t d : ℕ) :
    (RedundantGridTable.encode (angle q r t d)).length ≤ width q r t d ∧
    (RedundantGridTable.encode (denominator d)).length ≤ width q r t d ∧
    (RedundantGridTable.encode (argument q r t d)).length ≤ width q r t d ∧
    (RedundantGridTable.encode (PaidCayleyNumerators.den (argument q r t d))).length ≤ width q r t d ∧
    (RedundantGridTable.encode (PaidCayleyNumerators.realNum (argument q r t d))).length ≤ width q r t d ∧
    (RedundantGridTable.encode (PaidCayleyNumerators.imagNum (argument q r t d))).length ≤ width q r t d ∧
    (RedundantGridTable.encode (realValue q r t d)).length ≤ width q r t d ∧
    (RedundantGridTable.encode (imagValue q r t d)).length ≤ width q r t d ∧
    (GaussianCodec.encode (model q r t d)).length ≤ width q r t d := by
  have ha := RedundantGridTable.encode_length (PaidSmallAngleResources.angle_bound q r t d)
  change (RedundantGridTable.encode (angle q r t d)).length ≤
    8 * (RedundantCayley.piBudget d + q + r + t + 5) + 12 at ha
  have hd := RedundantGridTable.encode_length (denominator_bound d)
  have ht := RedundantGridTable.encode_length (argument_bound q r t d)
  have hden := RedundantGridTable.encode_length (PaidCayleyNumerators.den_bound (argument_bound q r t d))
  have hrn := RedundantGridTable.encode_length (PaidCayleyNumerators.realNum_bound (argument_bound q r t d))
  have hin := RedundantGridTable.encode_length (PaidCayleyNumerators.imagNum_bound (argument_bound q r t d))
  have hr := RedundantGridTable.encode_length (real_bound q r t d)
  have hi := RedundantGridTable.encode_length (imag_bound q r t d)
  have ho := GaussianCodec.encode_length (model_bound q r t d)
  dsimp only [width, pairBound, argBound] at *
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.CayleyInitData
