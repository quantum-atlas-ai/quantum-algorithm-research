import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyInitSource
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyDenominator
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidResidualCompiler
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionDivision
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Full original Cayley initialization from the four actual natural fields.
All numerical machines are constructed internally, before the runtime input.
The explicit budget includes copies, branch calls, arithmetic and all erasure.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyInitResources
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational CayleyInitData

def sourceSize (D K H q r t d : ℕ) : ℕ :=
  let W := width q r t d
  10500 * (1 + W) ^ 2 +
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (PaidCayleyInitSource.angleTime D K H q r t d) +
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (PaidCayleyInitSource.denominatorTime H d) +
    PaidCayleyNumerators.sizeBudget (argBound q r t d) +
    3 * Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2 * W) (H * (1 + 2 * W) ^ 3) + 4
def scratchWidth (D K H q r t d : ℕ) : ℕ := width q r t d + sourceSize D K H q r t d
def sizeBudget (D K H q r t d : ℕ) : ℕ :=
  42 * (1 + width q r t d) ^ 2 + sourceSize D K H q r t d +
    Fintype.card PaidCayleyInitSource.Slot *
      (scratchWidth D K H q r t d ^ 2 + 3 * scratchWidth D K H q r t d + 3) + 2

private theorem call_mono {a b s t : ℕ} (hab : a ≤ b) (hst : s ≤ t) :
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget a s ≤ Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget b t := by
  unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
  gcongr

private theorem binary_bound {x y : Frac} {W H : ℕ}
    (hx : (RedundantGridTable.encode x).length ≤ W)
    (hy : (RedundantGridTable.encode y).length ≤ W) :
    PaidBinaryMachineCall.budget (RedundantGridTable.encode x) (RedundantGridTable.encode y)
        (PaidCayleyInitSource.divTime H x y) ≤
      100 * (1 + W) ^ 2 + Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2 * W) (H * (1 + 2 * W) ^ 3) + 1 := by
  have htime : PaidCayleyInitSource.divTime H x y ≤ H * (1 + 2 * W) ^ 3 := by
    unfold PaidCayleyInitSource.divTime
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    simp only [List.length_append]
    omega
  have hh := PaidBinaryMachineCall.budget_bound (time := PaidCayleyInitSource.divTime H x y) hx hy
  have hc := call_mono (le_refl (2 * W)) htime
  omega

theorem source_budget_bound (D K H q r t d : ℕ) :
    PaidCayleyInitSource.budget D K H q r t d ≤ sourceSize D K H q r t d := by
  let W := width q r t d
  obtain ⟨ha, hp, ht, hden, hrn, hin, hr, hi, ho⟩ := codec_lengths q r t d
  have hinput : (PaidCayleyInitSource.input q r t d).length ≤ W := input_length_bound q r t d
  have hinputF : (PaidCayleyInput.input q r t d).length ≤ W := input_length_bound q r t d
  have hd : (natBits d).length ≤ W := by
    apply (PaidMachinPiResources.natBits_length_bound d).trans
    dsimp [W, width]
    omega
  have hf : PaidCayleyInput.budget q r t d ≤ 10000 * (1 + W) ^ 2 :=
    (PaidCayleyInput.budget_bound q r t d).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hangle := call_mono hinput (le_refl (PaidCayleyInitSource.angleTime D K H q r t d))
  have hpower := call_mono hd (le_refl (PaidCayleyInitSource.denominatorTime H d))
  have hscale := binary_bound (W := W) (H := H) ha hp
  have hcore := PaidCayleyNumerators.budget_bound (argument_bound q r t d)
  have hcopy : PaidWordCopy.budget (RedundantGridTable.encode (PaidCayleyNumerators.den (argument q r t d))) ≤
      100 * (1 + W) ^ 2 :=
    (PaidWordCopy.budget_bound _).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hreal := binary_bound (W := W) (H := H) hrn hden
  have himag := binary_bound (W := W) (H := H) hin hden
  have hhand := PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths (L := W)
    (RedundantGridTable.encode (realValue q r t d)).reverse
    (RedundantGridTable.encode (imagValue q r t d)).reverse
    (by simpa only [List.length_reverse] using hr)
    (by simpa only [List.length_reverse] using hi)
  unfold PaidCayleyInitSource.budget sourceSize
  change _ ≤ 10500 * (1 + W) ^ 2 +
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (PaidCayleyInitSource.angleTime D K H q r t d) +
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (PaidCayleyInitSource.denominatorTime H d) +
    PaidCayleyNumerators.sizeBudget (argBound q r t d) +
    3 * Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2 * W) (H * (1 + 2 * W) ^ 3) + 4
  omega

theorem rawBudget_bound (D K H q r t d : ℕ) :
    PaidResidualCompiler.rawBudget (K := PaidCayleyInitSource.Slot) (PaidCayleyInitSource.input q r t d)
      (GaussianCodec.encode (model q r t d)) (PaidCayleyInitSource.budget D K H q r t d) ≤
        sizeBudget D K H q r t d := by
  have hi : (PaidCayleyInitSource.input q r t d).length ≤ width q r t d := input_length_bound q r t d
  have hb := source_budget_bound D K H q r t d
  have ho := (codec_lengths q r t d).2.2.2.2.2.2.2.2
  have hmain :
      (1 + (PaidCayleyInitSource.input q r t d).length) ^ 2 + PaidCayleyInitSource.budget D K H q r t d +
        41 * (1 + (GaussianCodec.encode (model q r t d)).length) ^ 2 +
        Fintype.card PaidCayleyInitSource.Slot *
          (((PaidCayleyInitSource.input q r t d).length + PaidCayleyInitSource.budget D K H q r t d) ^ 2 +
            3 * ((PaidCayleyInitSource.input q r t d).length + PaidCayleyInitSource.budget D K H q r t d) + 3) + 2 ≤
      sizeBudget D K H q r t d := by
    unfold sizeBudget scratchWidth
    calc
      _ ≤ (1 + width q r t d) ^ 2 + sourceSize D K H q r t d +
          41 * (1 + width q r t d) ^ 2 +
          Fintype.card PaidCayleyInitSource.Slot *
            ((width q r t d + sourceSize D K H q r t d) ^ 2 +
              3 * (width q r t d + sourceSize D K H q r t d) + 3) + 2 := by
        gcongr
      _ = _ := by ring
  calc
    _ = (1 + (PaidCayleyInitSource.input q r t d).length) ^ 2 + PaidCayleyInitSource.budget D K H q r t d +
        41 * (1 + (GaussianCodec.encode (model q r t d)).length) ^ 2 +
        Fintype.card PaidCayleyInitSource.Slot *
          (((PaidCayleyInitSource.input q r t d).length + PaidCayleyInitSource.budget D K H q r t d) ^ 2 +
            3 * ((PaidCayleyInitSource.input q r t d).length + PaidCayleyInitSource.budget D K H q r t d) + 3) + 2 := by
      unfold PaidResidualCompiler.rawBudget PaidResidualCompiler.sourceBudget
      ring
    _ ≤ _ := hmain

/-- One fixed actual machine starts with the original q/r/t/d fields and
returns both original unreduced Cayley initialization fractions. -/
theorem raw_init :
    ∃ (states D K H C : ℕ) (M : TM0.Machine Symbol (Fin (states + 1))),
      0 < D ∧ 0 < K ∧ 0 < H ∧ 0 < C ∧ ∀ q r t d : ℕ,
        Runs M (PaidCayleyInput.input q r t d)
          (GaussianCodec.encode (RedundantCayley.init (PaidSmallAngleSource.angle q r t d) d))
          (C * sizeBudget D K H q r t d) (C * sizeBudget D K H q r t d) := by
  obtain ⟨qA, D, K, cA, A, hD, hK, hcA, hA⟩ := PaidSmallAngleResources.raw_angle
  obtain ⟨qP, cP, P, hcP, hP⟩ := PaidCayleyDenominator.raw_denominator
  obtain ⟨qV, cV, V, hcV, hV⟩ := PaidRedundantFractionDivision.raw_division
  let H := cA + cP + cV + 1
  have hH : 0 < H := by dsimp [H]; omega
  have ha : ∀ q r t d, Runs A (PaidCayleyInitSource.input q r t d)
      (RedundantGridTable.encode (angle q r t d))
      (PaidCayleyInitSource.angleTime D K H q r t d)
      (PaidCayleyInitSource.angleTime D K H q r t d) := by
    intro q r t d
    have hf := Nat.mul_le_mul_right (PaidSmallAngleResources.sizeBudget D K q r t d)
      (show cA ≤ H by dsimp [H]; omega)
    exact runs_mono (hA q r t d) hf hf
  have hp : ∀ d, Runs P (natBits d) (RedundantGridTable.encode (denominator d))
      (PaidCayleyInitSource.denominatorTime H d) (PaidCayleyInitSource.denominatorTime H d) := by
    intro d
    have hf := Nat.mul_le_mul_right ((d + 4) ^ 3) (show cP ≤ H by dsimp [H]; omega)
    exact runs_mono (hP d) hf hf
  have hv : ∀ x y : Frac, Runs V (RedundantGridTable.encode x ++ RedundantGridTable.encode y)
      (RedundantGridTable.encode (div x y))
      (PaidCayleyInitSource.divTime H x y) (PaidCayleyInitSource.divTime H x y) := by
    intro x y
    have hf := Nat.mul_le_mul_right ((1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length) ^ 3)
      (show cV ≤ H by dsimp [H]; omega)
    exact runs_mono (hV x y) hf hf
  obtain ⟨states, M, C, hC, hM⟩ := PaidResidualCompiler.raw_residual_compiler
    (PaidCayleyInitSource.program A P V) PaidCayleyInitSource.rawSlot PaidCayleyInitSource.outputSlot
  refine ⟨states, D, K, H, C, M, hD, hK, hH, hC, ?_⟩
  intro q r t d
  have e := PaidCayleyInitSource.source_exec A P V D K H ha hp hv q r t d
  have hr := hM (PaidCayleyInitSource.input q r t d) (GaussianCodec.encode (model q r t d))
    (PaidCayleyInitSource.budget D K H q r t d) default (PaidCayleyInitSource.finalState q r t d)
    e (PaidCayleyInitSource.output q r t d)
  have hf := Nat.mul_le_mul_left C (rawBudget_bound D K H q r t d)
  exact runs_mono hr hf hf

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyInitResources
