import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellGateParameters
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidCanonicalIteration
import Mathlib.Data.Nat.Size
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter

/-! The original Pell recurrence and the exact natural-pair runtime codec.
The trajectory has linear bit width in its actual iteration count. These
objects alone do not produce a seed, count, updated pair or machine run.
-/
set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellRuntimeData

def encode (x : ℕ × ℕ) : Bits := natBits x.1 ++ natBits x.2
def step (x : ℕ × ℕ) : ℕ × ℕ := (x.1 + 2 * x.2, x.1 + x.2)
def seed : ℕ × ℕ := (1, 1)

theorem iterate_eq_pair (k : ℕ) : (step^[k]) seed = PellGateParameters.pair k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem pair_bound (k : ℕ) : (PellGateParameters.pair k).1 ≤ 2 ^ (2 * k) ∧
    (PellGateParameters.pair k).2 ≤ 2 ^ (2 * k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hp : (2 : ℕ) ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      ring
    change (PellGateParameters.pair k).1 + 2 * (PellGateParameters.pair k).2 ≤ _ ∧
      (PellGateParameters.pair k).1 + (PellGateParameters.pair k).2 ≤ _
    rw [hp]
    constructor <;> nlinarith only [ih.1, ih.2, Nat.zero_le ((2 : ℕ) ^ (2 * k))]

theorem encode_pair_length (k : ℕ) : (encode (PellGateParameters.pair k)).length ≤ 8 * k + 6 := by
  have h := pair_bound k
  have ha : (PellGateParameters.pair k).1.bits.length ≤ 2 * k + 1 := by
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le_size h.1).trans_eq Nat.size_pow
  have hb : (PellGateParameters.pair k).2.bits.length ≤ 2 * k + 1 := by
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le_size h.2).trans_eq Nat.size_pow
  simp only [encode, List.length_append, natBits_length]
  omega

def width (k : ℕ) : ℕ := 8 * k + 6
def bodyCost (H : ℕ) (x : ℕ × ℕ) : ℕ := H * (1 + (encode x).length) ^ 4
def sizeBase (H k : ℕ) : ℕ :=
  let W := width k
  1 + (2 * k + 14) + k + W + k * (H * (1 + W) ^ 4) + k * W

theorem trajectory_length_bound {j k : ℕ} (hj : j ≤ k) :
    (encode ((step^[j]) seed)).length ≤ width k := by
  rw [iterate_eq_pair]
  have h := encode_pair_length j
  unfold width
  omega

theorem input_length_bound (k : ℕ) : (natBits k ++ framed (encode seed)).length ≤ 2 * k + 14 := by
  have hk := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le k
  have hs : (framed (encode seed)).length = 13 := rfl
  simp only [List.length_append, natBits_length, hs]
  omega

theorem budgetBase_bound (H k : ℕ) :
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase encode step (bodyCost H) k seed ≤ sizeBase H k := by
  have hi := input_length_bound k
  have ho := trajectory_length_bound (j := k) le_rfl
  have ht := Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.trajectorySum_le step (bodyCost H) k seed
    (H * (1 + width k) ^ 4) (by
      intro j hj
      exact Nat.mul_le_mul_left H (Nat.pow_le_pow_left
        (Nat.add_le_add_left (trajectory_length_bound (Nat.le_of_lt hj)) 1) 4))
  have hw := Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.trajectorySum_le step (fun x => (encode x).length) k seed
    (width k) (by intro j hj; exact trajectory_length_bound (Nat.le_of_lt hj))
  dsimp only [Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase, sizeBase]
  omega

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellRuntimeData
