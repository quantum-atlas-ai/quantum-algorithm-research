import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidResidualCompiler
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianSquareSource
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
/-! A clean raw machine for the original eight-field Gaussian square.
The body is constructed before all runtime values; all residual banks are
physically erased by the paid residual compiler. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianSquareResources
def rawCoefficient (R D : ℕ) : ℕ :=
  1 + D + 41 * 89 ^ 2 + R * ((D + 1) ^ 2 + 3 * (D + 1) + 3) + 2
private theorem raw_budget_bound {K : Type} [Fintype K] (input output : Bits) (B D : ℕ)
    (ho : output.length ≤ 64 * input.length + 88)
    (hb : B ≤ D * (1 + input.length) ^ 3) :
    PaidResidualCompiler.rawBudget (K := K) input output B ≤
      rawCoefficient (Fintype.card K) D * (1 + input.length) ^ 6 := by
  let u := 1 + input.length
  have hu : 1 ≤ u := by dsimp [u]; omega
  have h13 : u ≤ u ^ 3 := by simpa using (Nat.pow_le_pow_right hu (by decide : 1 ≤ 3))
  have h26 : u ^ 2 ≤ u ^ 6 := Nat.pow_le_pow_right hu (by decide : 2 ≤ 6)
  have h36 : u ^ 3 ≤ u ^ 6 := Nat.pow_le_pow_right hu (by decide : 3 ≤ 6)
  have h16 : 1 ≤ u ^ 6 := Nat.one_le_pow 6 u hu
  have hb' : B ≤ D * u ^ 6 := hb.trans (Nat.mul_le_mul_left D h36)
  have hw : input.length + B ≤ (D + 1) * u ^ 3 := by dsimp [u] at *; nlinarith only [hb, h13]
  have hws := Nat.mul_le_mul hw hw
  have hws' : (input.length + B) ^ 2 ≤ (D + 1) ^ 2 * u ^ 6 := by
    calc
      _ = (input.length + B) * (input.length + B) := by ring
      _ ≤ ((D + 1) * u ^ 3) * ((D + 1) * u ^ 3) := hws
      _ = _ := by ring
  have hw' : input.length + B ≤ (D + 1) * u ^ 6 := hw.trans (Nat.mul_le_mul_left _ h36)
  have hot : 1 + output.length ≤ 89 * u := by dsimp [u]; omega
  have hos := Nat.mul_le_mul hot hot
  have hos' : (1 + output.length) ^ 2 ≤ 89 ^ 2 * u ^ 6 := by
    have h : (1 + output.length) ^ 2 ≤ 89 ^ 2 * u ^ 2 := by nlinarith only [hos]
    exact h.trans (Nat.mul_le_mul_left _ h26)
  have hc : (input.length + B) ^ 2 + 3 * (input.length + B) + 3 ≤
      ((D + 1) ^ 2 + 3 * (D + 1) + 3) * u ^ 6 := by
    nlinarith only [hws', hw', h16]
  have hcm := Nat.mul_le_mul_left (Fintype.card K) hc
  unfold PaidResidualCompiler.rawBudget PaidResidualCompiler.sourceBudget rawCoefficient
  change u ^ 2 + (B + 40 * (1 + output.length) ^ 2 +
    Fintype.card K * ((input.length + B) ^ 2 + 3 * (input.length + B) + 3) + 2) +
    (1 + output.length) ^ 2 ≤
      (1 + D + 41 * 89 ^ 2 + Fintype.card K * ((D + 1) ^ 2 + 3 * (D + 1) + 3) + 2) * u ^ 6
  nlinarith only [h26, hb', hos', hcm, h16]

theorem output_length (z : RedundantCayley.Gaussian) :
    (GaussianCodec.encode (RedundantCayley.square z)).length ≤
      64 * (GaussianCodec.encode z).length + 88 := by
  have h := GaussianCodec.encode_length
    (RedundantCayley.square_bound (GaussianCodec.encode_bound z))
  omega

/-- The fixed raw machine accepts every original Gaussian codec, including
zero numerators, signed denominators and unreduced representations. -/
theorem raw_square :
    ∃ (q H : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < H ∧
      ∀ z : RedundantCayley.Gaussian,
        Runs M (GaussianCodec.encode z) (GaussianCodec.encode (RedundantCayley.square z))
          (H * (1 + (GaussianCodec.encode z).length) ^ 6)
          (H * (1 + (GaussianCodec.encode z).length) ^ 6) := by
  obtain ⟨q, M, C, hC, hM⟩ := PaidResidualCompiler.raw_residual_compiler
    PaidGaussianSquareSource.program PaidGaussianSquareSource.inputSlot PaidGaussianSquareSource.outputSlot
  let D := 10000000000000000
  let R := Fintype.card PaidGaussianSquareSource.Slot
  refine ⟨q, C * rawCoefficient R D, M, Nat.mul_pos hC (by dsimp [rawCoefficient]; omega), ?_⟩
  intro z
  have e := PaidGaussianSquareSource.source_exec z
  have hr := hM (GaussianCodec.encode z) (GaussianCodec.encode (RedundantCayley.square z))
    (PaidGaussianSquareSource.budget z) default (PaidGaussianSquareSource.finalState z)
    e (PaidGaussianSquareSource.output z)
  have hb : PaidGaussianSquareSource.budget z ≤ D * (1 + (GaussianCodec.encode z).length) ^ 3 :=
    (PaidGaussianSquareSource.budget_bound (GaussianCodec.encode_bound z)).trans
      (PaidGaussianSquareSource.inputBudget_cubic _)
  have hf := Nat.mul_le_mul_left C (raw_budget_bound (K := PaidGaussianSquareSource.Slot)
    (GaussianCodec.encode z) (GaussianCodec.encode (RedundantCayley.square z))
    (PaidGaussianSquareSource.budget z) D (output_length z) hb)
  have he : C * (rawCoefficient R D * (1 + (GaussianCodec.encode z).length) ^ 6) =
      C * rawCoefficient R D * (1 + (GaussianCodec.encode z).length) ^ 6 := by ring
  exact runs_mono hr (hf.trans_eq he) (hf.trans_eq he)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianSquareResources
