import QuantumAlgorithmResearch.QuantumMaxCutConstructive.CayleyInitData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianIterationSize
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! Exact original phase objects and widths for physical phase production.
The Gaussian trajectory retains all eight unreduced natural fields. The
explicit width contains `8 ^ (d + 3)`; it is not polynomial in numerical `d`.
These objects and size bridges alone do not supply a machine execution.
-/
set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.CayleyPhaseData

def model (q r t d : ℕ) : RedundantCayley.Gaussian :=
  RedundantCayley.phaseData q ((r : ℤ) - t) d
def initial (q r t d : ℕ) : RedundantCayley.Gaussian := CayleyInitData.model q r t d
def originalInput (q r t d : ℕ) : Bits := PaidAngleInput.input q r t d
def loopInput (q r t d : ℕ) : Bits :=
  natBits (d + 3) ++ framed (GaussianCodec.encode (initial q r t d))
def trajectoryWidth (q r t d : ℕ) : ℕ :=
  GaussianIterationSize.width (CayleyInitData.pairBound q r t d) (d + 3)
def width (q r t d : ℕ) : ℕ :=
  4 * (CayleyInitData.width q r t d + trajectoryWidth q r t d + d + 10)

theorem model_eq_loop (q r t d : ℕ) : model q r t d =
    RedundantCayley.loop (initial q r t d) (d + 3) :=
  GaussianIterationSize.phaseData_eq_loop q ((r : ℤ) - t) d

theorem trajectory_length_bound (q r t d : ℕ) {j : ℕ} (hj : j ≤ d + 3) :
    (GaussianCodec.encode ((RedundantCayley.square^[j]) (initial q r t d))).length ≤
      trajectoryWidth q r t d :=
  GaussianIterationSize.trajectory_length_bound (CayleyInitData.model_bound q r t d) hj

theorem input_length_bound (q r t d : ℕ) :
    (originalInput q r t d).length ≤ width q r t d := by
  have h := CayleyInitData.input_length_bound q r t d
  unfold originalInput width
  omega

theorem precision_length_bound (q r t d : ℕ) : (natBits d).length ≤ width q r t d := by
  have h := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le d
  rw [natBits_length]
  unfold width
  omega

theorem initial_length_bound (q r t d : ℕ) :
    (GaussianCodec.encode (initial q r t d)).length ≤ width q r t d := by
  have h := (CayleyInitData.codec_lengths q r t d).2.2.2.2.2.2.2.2
  unfold initial width
  omega

theorem loopInput_length_bound (q r t d : ℕ) :
    (loopInput q r t d).length ≤ width q r t d := by
  have h := GaussianIterationSize.input_length_bound (CayleyInitData.model_bound q r t d) (d + 3)
  change (loopInput q r t d).length ≤ 2 * (d + 3) + 2 + 3 * trajectoryWidth q r t d at h
  unfold width
  omega

theorem output_length_bound (q r t d : ℕ) :
    (GaussianCodec.encode (model q r t d)).length ≤ width q r t d := by
  have h := trajectory_length_bound q r t d (j := d + 3) le_rfl
  rw [GaussianIterationSize.iterate_eq_loop, ← model_eq_loop] at h
  unfold width
  omega

theorem codec_lengths (q r t d : ℕ) :
    (originalInput q r t d).length ≤ width q r t d ∧
    (natBits d).length ≤ width q r t d ∧
    (GaussianCodec.encode (initial q r t d)).length ≤ width q r t d ∧
    (loopInput q r t d).length ≤ width q r t d ∧
    (GaussianCodec.encode (model q r t d)).length ≤ width q r t d :=
  ⟨input_length_bound q r t d, precision_length_bound q r t d,
    initial_length_bound q r t d, loopInput_length_bound q r t d, output_length_bound q r t d⟩

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.CayleyPhaseData
