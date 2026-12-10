import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianCodec
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidCanonicalIteration
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter

/-! Exact original Gaussian squaring trajectories and their canonical-loop fees.
The width contains `8 ^ n`. These bounds are polynomial in `n` and `8 ^ n`,
and do not assert a polynomial bound in numerical `n` alone.
-/
set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianIterationSize

open RedundantCayley

theorem iterate_eq_loop (z : Gaussian) (n : ℕ) : (square^[n]) z = loop z n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem loop_add (z : Gaussian) (m n : ℕ) : loop (loop z m) n = loop z (m + n) := by
  induction n with
  | zero => simp only [loop, Nat.add_zero]
  | succ n ih =>
    change square (loop (loop z m) n) = square (loop z (m + n))
    exact congrArg square ih

theorem phaseData_eq_loop (q : ℕ) (j : ℤ) (d : ℕ) :
    phaseData q j d = loop (init (smallAngle q j d) d) (d + 3) := by
  exact loop_add (init (smallAngle q j d) d) d 3

def width (b n : ℕ) : ℕ := 16 * (b + 1) * 8 ^ n + 24

theorem trajectory_length_bound {b : ℕ} {z : Gaussian} (hz : PairBound b z)
    {j n : ℕ} (hjn : j ≤ n) : (GaussianCodec.encode ((square^[j]) z)).length ≤ width b n := by
  rw [iterate_eq_loop]
  have h := GaussianCodec.encode_length (loop_bound hz j)
  simp only [← Nat.mul_assoc] at h
  have hp := Nat.pow_le_pow_right (by decide : 0 < 8) hjn
  have hm := Nat.mul_le_mul_left (16 * (b + 1)) hp
  unfold width
  omega

private theorem framed_length_bound (bits : Bits) : (framed bits).length ≤ 3 * bits.length + 1 := by
  have h := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le bits.length
  simp only [framed, List.length_append, natBits_length]
  omega

theorem input_length_bound {b : ℕ} {z : Gaussian} (hz : PairBound b z) (n : ℕ) :
    (natBits n ++ framed (GaussianCodec.encode z)).length ≤ 2 * n + 2 + 3 * width b n := by
  have hi := trajectory_length_bound hz (j := 0) (n := n) (Nat.zero_le n)
  simp only [Function.iterate_zero_apply] at hi
  have hf := framed_length_bound (GaussianCodec.encode z)
  have hn := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le n
  simp only [List.length_append, natBits_length]
  omega

def bodyCost (H : ℕ) (z : Gaussian) : ℕ := H * (1 + (GaussianCodec.encode z).length) ^ 6
def sizeBase (H b n : ℕ) : ℕ :=
  let W := width b n
  1 + (2 * n + 2 + 3 * W) + n + W + n * (H * (1 + W) ^ 6) + n * W

theorem budgetBase_bound (H : ℕ) {b : ℕ} {z : Gaussian} (hz : PairBound b z) (n : ℕ) :
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase GaussianCodec.encode square (bodyCost H) n z ≤ sizeBase H b n := by
  have hi := input_length_bound hz n
  have ho := trajectory_length_bound hz (j := n) (n := n) le_rfl
  have ht := Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.trajectorySum_le square (bodyCost H) n z
    (H * (1 + width b n) ^ 6) (by
      intro j hj
      exact Nat.mul_le_mul_left H (Nat.pow_le_pow_left
        (Nat.add_le_add_left (trajectory_length_bound hz (Nat.le_of_lt hj)) 1) 6))
  have hw := Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.trajectorySum_le square
    (fun x => (GaussianCodec.encode x).length) n z (width b n) (by
      intro j hj
      exact trajectory_length_bound hz (Nat.le_of_lt hj))
  unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase sizeBase
  dsimp only
  omega

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianIterationSize
