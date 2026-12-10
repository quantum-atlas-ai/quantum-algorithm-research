import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianSquareResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianIterationSize
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidCanonicalIteration
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! A fixed runtime-counted machine for the original Gaussian square loop.
The input contains the actual count and a framed original Gaussian codec.
The loop body and its correctness are constructed internally.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianIteration

/-- Time and space retain the original unreduced `8 ^ n` field growth. -/
theorem raw_iterates :
    ∃ (q H C : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < H ∧ 0 < C ∧
      ∀ (n b : ℕ) (z : RedundantCayley.Gaussian), RedundantCayley.PairBound b z →
        Runs M (natBits n ++ framed (GaussianCodec.encode z))
          (GaussianCodec.encode (RedundantCayley.loop z n))
          (C * (GaussianIterationSize.sizeBase H b n) ^ 2)
          (C * (GaussianIterationSize.sizeBase H b n) ^ 2) := by
  obtain ⟨r, H, body, hH, hbody⟩ := PaidGaussianSquareResources.raw_square
  obtain ⟨q, M, C, hC, hM⟩ := Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.uniform_iterates body
    GaussianCodec.encode RedundantCayley.square (GaussianIterationSize.bodyCost H)
    (GaussianIterationSize.bodyCost H) hbody
  refine ⟨q, H, C, M, hH, hC, ?_⟩
  intro n b z hz
  have hr := hM n z
  rw [GaussianIterationSize.iterate_eq_loop] at hr
  have hb := Nat.mul_le_mul_left C (Nat.pow_le_pow_left
    (GaussianIterationSize.budgetBase_bound H hz n) 2)
  exact runs_mono hr hb hb

/-- The same fixed machine works for every original codec without a supplied
stored-field bound. The bound is recovered from the actual input length. -/
theorem raw_iterates_from_codec :
    ∃ (q H C : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < H ∧ 0 < C ∧
      ∀ (n : ℕ) (z : RedundantCayley.Gaussian),
        Runs M (natBits n ++ framed (GaussianCodec.encode z))
          (GaussianCodec.encode (RedundantCayley.loop z n))
          (C * (GaussianIterationSize.sizeBase H (GaussianCodec.encode z).length n) ^ 2)
          (C * (GaussianIterationSize.sizeBase H (GaussianCodec.encode z).length n) ^ 2) := by
  obtain ⟨q, H, C, M, hH, hC, hM⟩ := raw_iterates
  exact ⟨q, H, C, M, hH, hC, fun n z => hM n _ z (GaussianCodec.encode_bound z)⟩

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianIteration
