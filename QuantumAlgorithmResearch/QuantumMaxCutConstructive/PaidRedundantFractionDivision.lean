import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDivisionPreparation
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionProduct
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.PaidFractionInverse
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-!
# Actual raw-machine composition for complete unreduced rational division

A paid transformer retains x and produces the full inverse of y on the exact
middle tape consumed by multiplication. Frozen compose_runs joins those real
halting tapes, charges its bridge, and accounts for visited space. Neither the
inverse result nor a middle tape/cost witness is supplied by the caller.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionDivision
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

private theorem encode_inverse (y : Frac) :
    RedundantGridTable.encode (inv y) = Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.output y.num.1 y.num.2 y.den.1 y.den.2 := by
  by_cases hz : y.num.1 = y.num.2
  · simp only [RedundantGridTable.encode, inv, dif_pos hz, ofNat, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.output,
      if_pos hz, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.zeroCodec, List.append_assoc]
  · simp only [RedundantGridTable.encode, inv, dif_neg hz, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.output,
      if_neg hz, List.append_assoc]

private theorem encode_input (x y : Frac) :
    RedundantGridTable.encode x ++ RedundantGridTable.encode y =
      PaidDivisionPreparation.input x.num.1 x.num.2 x.den.1 x.den.2 y.num.1 y.num.2 y.den.1 y.den.2 := by
  simp only [RedundantGridTable.encode, PaidDivisionPreparation.input, PaidFractionMultiplication.input, List.append_assoc]

private theorem encode_output (x y : Frac) :
    RedundantGridTable.encode x ++ RedundantGridTable.encode (inv y) =
      PaidDivisionPreparation.output x.num.1 x.num.2 x.den.1 x.den.2 y.num.1 y.num.2 y.den.1 y.den.2 := by
  rw [encode_inverse]
  simp only [RedundantGridTable.encode, PaidDivisionPreparation.output, PaidDivisionPreparation.firstFields,
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.PaidFractionInverse.input, List.append_assoc]

theorem preparation :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧ ∀ x y : Frac,
      Runs M (RedundantGridTable.encode x ++ RedundantGridTable.encode y)
        (RedundantGridTable.encode x ++ RedundantGridTable.encode (inv y))
        (coef * (1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length) ^ 2)
        (coef * (1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length) ^ 2) := by
  obtain ⟨q, coef, M, hc, hM⟩ := PaidDivisionPreparation.raw_preparation
  refine ⟨q, coef, M, hc, ?_⟩
  intro x y
  have h := hM x.num.1 x.num.2 x.den.1 x.den.2 y.num.1 y.num.2 y.den.1 y.den.2
  rw [← encode_input x y, ← encode_output x y] at h
  exact h

theorem preparation_length (x y : Frac) :
    (RedundantGridTable.encode x ++ RedundantGridTable.encode (inv y)).length ≤
      (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length + 2 := by
  have h := PaidDivisionPreparation.output_length x.num.1 x.num.2 x.den.1 x.den.2
    y.num.1 y.num.2 y.den.1 y.den.2
  rw [← encode_input x y, ← encode_output x y] at h
  exact h

/-- One fixed raw machine for the exact original total division. The middle
word is actually prepared and the physical tape-preserving bridge is charged. -/
theorem raw_division :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧ ∀ x y : Frac,
      Runs M (RedundantGridTable.encode x ++ RedundantGridTable.encode y)
        (RedundantGridTable.encode (div x y))
        (coef * (1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length) ^ 3)
        (coef * (1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length) ^ 3) := by
  obtain ⟨qP, cp, P, hcp, hP⟩ := preparation
  obtain ⟨qM, cm, M, hcm, hM⟩ := PaidRedundantFractionProduct.raw_product
  let C := cp + 27 * cm + 1
  refine ⟨(qP + 1) + qM, C, @composeMachine qP qM P M, (by dsimp [C]; omega), ?_⟩
  intro x y
  let L := (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length
  let B := 1 + L
  have hp := hP x y
  have hm := hM x (inv y)
  have hl := preparation_length x y
  have hlen : 1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode (inv y)).length ≤ 3 * B := by
    dsimp only [B, L]
    omega
  have hpow := Nat.pow_le_pow_left hlen 3
  have hmFee : cm * (1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode (inv y)).length) ^ 3 ≤
      27 * cm * B ^ 3 := (Nat.mul_le_mul_left cm hpow).trans_eq (by ring)
  have hm' := runs_mono hm hmFee hmFee
  have h23 : B ^ 2 ≤ B ^ 3 := Nat.pow_le_pow_right (by dsimp only [B]; omega) (by decide : 2 ≤ 3)
  have hf := Nat.mul_le_mul_left cp h23
  have hb : 0 < B ^ 3 := pow_pos (by dsimp only [B]; omega : 0 < B) 3
  have ht : cp * B ^ 2 + 27 * cm * B ^ 3 + 1 ≤ C * B ^ 3 := by
    dsimp only [C]
    nlinarith only [hf, hb]
  change Runs P (RedundantGridTable.encode x ++ RedundantGridTable.encode y)
    (RedundantGridTable.encode x ++ RedundantGridTable.encode (inv y)) (cp * B ^ 2) (cp * B ^ 2) at hp
  have hc := compose_runs P M
    (RedundantGridTable.encode x ++ RedundantGridTable.encode y)
    (RedundantGridTable.encode x ++ RedundantGridTable.encode (inv y))
    (RedundantGridTable.encode (mul x (inv y)))
    (cp * B ^ 2) (cp * B ^ 2) (27 * cm * B ^ 3) (27 * cm * B ^ 3) (C * B ^ 3) (C * B ^ 3)
    hp hm' ht (by omega) (by omega)
  change @Runs ((qP + 1) + qM) (@composeMachine qP qM P M) (RedundantGridTable.encode x ++ RedundantGridTable.encode y)
    (RedundantGridTable.encode (mul x (inv y))) (C * B ^ 3) (C * B ^ 3)
  exact hc

/-- The same complete raw machine on actual certified-table fractions,
including zero divisors; external coordinate extraction is not charged here. -/
theorem grid_division :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧
      ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (u v r r' : Fin 2),
      let z := RedundantGridTable.certifiedTable k i u v
      let x := PaidRedundantFractionProduct.fracAt z r
      let y := PaidRedundantFractionProduct.fracAt z r'
      let H := RedundantGridTable.gridPolynomial (PellGateParameters.denominator k)
      Runs M (RedundantGridTable.encode x ++ RedundantGridTable.encode y)
        (RedundantGridTable.encode (div x y))
        (coef * (16 * H + 25) ^ 3) (coef * (16 * H + 25) ^ 3) := by
  obtain ⟨q, coef, M, hc, hM⟩ := raw_division
  refine ⟨q, coef, M, hc, ?_⟩
  intro k i u v r r' z x y H
  have h := RedundantGridTable.certified_bound k i u v
  have hl := PaidRedundantFractionProduct.input_length
    (PaidRedundantFractionProduct.fracAt_bound h r) (PaidRedundantFractionProduct.fracAt_bound h r')
  change 1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length ≤ 8 * H + 8 * H + 25 at hl
  have hl' : 1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length ≤ 16 * H + 25 := by omega
  have hf := Nat.mul_le_mul_left coef (Nat.pow_le_pow_left hl' 3)
  exact runs_mono (hM x y) hf hf

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionDivision
