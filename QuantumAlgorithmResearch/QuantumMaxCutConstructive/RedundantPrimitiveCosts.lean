import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantGridTable
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.CanonicalNatAddition
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.CanonicalNatMultiplication
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Paid natural primitives on actual redundant grid fields. The selected fields
are given as input; field selection, array serialization and backend composition
are not charged by these individual-machine consumers. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantPrimitiveCosts
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational RedundantCayley

def field (z : Gaussian) (r : Fin 2) (s : Fin 4) : ℕ :=
  let x := if r = 0 then z.1 else z.2
  if s = 0 then x.num.1 else if s = 1 then x.num.2 else if s = 2 then x.den.1 else x.den.2

theorem field_bound {b : ℕ} {z : Gaussian} (h : PairBound b z) (r : Fin 2) (s : Fin 4) : field z r s ≤ 2 ^ b := by
  fin_cases r <;> fin_cases s <;> simp only [field]
  all_goals first
  | exact h.1.1.1
  | exact h.1.1.2
  | exact h.1.2.1
  | exact h.1.2.2
  | exact h.2.1.1
  | exact h.2.1.2
  | exact h.2.2.1
  | exact h.2.2.2

theorem input_length {b : ℕ} {z : Gaussian} (h : PairBound b z) (r r' : Fin 2) (s s' : Fin 4) :
    1 + (natBits (field z r s) ++ natBits (field z r' s')).length ≤ 4 * b + 7 := by
  have hs {n : ℕ} (hn : n ≤ 2 ^ b) : n.bits.length ≤ b + 1 := by
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le_size hn).trans_eq Nat.size_pow
  have h1 := hs (field_bound h r s)
  have h2 := hs (field_bound h r' s')
  simp only [List.length_append, natBits_length]
  omega

theorem add_fields :
    ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧
      ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (u v r r' : Fin 2) (s s' : Fin 4),
      let z := RedundantGridTable.certifiedTable k i u v
      let B := RedundantGridTable.gridPolynomial (PellGateParameters.denominator k)
      Runs M (natBits (field z r s) ++ natBits (field z r' s'))
        (natBits (field z r s + field z r' s'))
        (c * (4 * B + 7) ^ 2) (c * (4 * B + 7) ^ 2) := by
  obtain ⟨q, c, M, hc, hM⟩ := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.raw_adder
  refine ⟨q, c, M, hc, ?_⟩
  intro k i u v r r' s s' z B
  have hl := input_length (RedundantGridTable.certified_bound k i u v) r r' s s'
  have hb := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hl 2)
  exact runs_mono (hM (field z r s) (field z r' s')) hb hb

theorem multiply_fields :
    ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧
      ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (u v r r' : Fin 2) (s s' : Fin 4),
      let z := RedundantGridTable.certifiedTable k i u v
      let B := RedundantGridTable.gridPolynomial (PellGateParameters.denominator k)
      Runs M (natBits (field z r s) ++ natBits (field z r' s'))
        (natBits (field z r s * field z r' s'))
        (c * (4 * B + 7) ^ 3) (c * (4 * B + 7) ^ 3) := by
  obtain ⟨q, c, M, hc, hM⟩ := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.raw_multiplier
  refine ⟨q, c, M, hc, ?_⟩
  intro k i u v r r' s s' z B
  have hl := input_length (RedundantGridTable.certified_bound k i u v) r r' s s'
  have hb := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hl 3)
  exact runs_mono (hM (field z r s) (field z r' s')) hb hb

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantPrimitiveCosts
