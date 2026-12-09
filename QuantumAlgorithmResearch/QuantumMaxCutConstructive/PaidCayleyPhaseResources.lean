import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyPhaseSource
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyInitResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianIteration
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! The original phase data from the four actual natural input fields.
The count increment, framing of the actual initialized word, runtime loop,
all residual erasure and raw input/output belong to the same execution.
The bound retains the original unreduced exponential precision dependence.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyPhaseResources
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

def sourceSize (D K H J G q r t d : ℕ) : ℕ :=
  let W := CayleyPhaseData.width q r t d
  PaidCayleyInitResources.sourceSize D K H q r t d + PaidCayleyPhaseInput.sizeBudget W +
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (PaidCayleyPhaseSource.loopTime J G q r t d) + 1
def scratchWidth (D K H J G q r t d : ℕ) : ℕ :=
  CayleyPhaseData.width q r t d + sourceSize D K H J G q r t d
def sizeBudget (D K H J G q r t d : ℕ) : ℕ :=
  42 * (1 + CayleyPhaseData.width q r t d) ^ 2 + sourceSize D K H J G q r t d +
    Fintype.card PaidCayleyPhaseSource.Slot *
      (scratchWidth D K H J G q r t d ^ 2 + 3 * scratchWidth D K H J G q r t d + 3) + 2

theorem source_budget_bound (D K H J G q r t d : ℕ) :
    PaidCayleyPhaseSource.budget D K H J G q r t d ≤ sourceSize D K H J G q r t d := by
  obtain ⟨_, hc, hz, hl, _⟩ := CayleyPhaseData.codec_lengths q r t d
  have hi := PaidCayleyInitResources.source_budget_bound D K H q r t d
  have hp : PaidCayleyPhaseInput.budget d (GaussianCodec.encode (CayleyInitData.model q r t d)) ≤
      PaidCayleyPhaseInput.sizeBudget (CayleyPhaseData.width q r t d) :=
    PaidCayleyPhaseInput.budget_bound hc hz
  have hlc : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (CayleyPhaseData.loopInput q r t d).length
      (PaidCayleyPhaseSource.loopTime J G q r t d) ≤
      Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (CayleyPhaseData.width q r t d)
        (PaidCayleyPhaseSource.loopTime J G q r t d) := by
    unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
    gcongr
  dsimp only [PaidCayleyPhaseSource.budget, sourceSize]
  omega

theorem rawBudget_bound (D K H J G q r t d : ℕ) :
    PaidResidualCompiler.rawBudget (K := PaidCayleyPhaseSource.Slot)
      (CayleyPhaseData.originalInput q r t d) (GaussianCodec.encode (CayleyPhaseData.model q r t d))
      (PaidCayleyPhaseSource.budget D K H J G q r t d) ≤ sizeBudget D K H J G q r t d := by
  have hi := CayleyPhaseData.input_length_bound q r t d
  have ho := CayleyPhaseData.output_length_bound q r t d
  have hb := source_budget_bound D K H J G q r t d
  calc
    _ = (1 + (CayleyPhaseData.originalInput q r t d).length) ^ 2 +
        PaidCayleyPhaseSource.budget D K H J G q r t d +
        41 * (1 + (GaussianCodec.encode (CayleyPhaseData.model q r t d)).length) ^ 2 +
        Fintype.card PaidCayleyPhaseSource.Slot *
          (((CayleyPhaseData.originalInput q r t d).length + PaidCayleyPhaseSource.budget D K H J G q r t d) ^ 2 +
            3 * ((CayleyPhaseData.originalInput q r t d).length + PaidCayleyPhaseSource.budget D K H J G q r t d) + 3) + 2 := by
      unfold PaidResidualCompiler.rawBudget PaidResidualCompiler.sourceBudget
      ring
    _ ≤ (1 + CayleyPhaseData.width q r t d) ^ 2 + sourceSize D K H J G q r t d +
        41 * (1 + CayleyPhaseData.width q r t d) ^ 2 +
        Fintype.card PaidCayleyPhaseSource.Slot *
          ((CayleyPhaseData.width q r t d + sourceSize D K H J G q r t d) ^ 2 +
            3 * (CayleyPhaseData.width q r t d + sourceSize D K H J G q r t d) + 3) + 2 := by
      gcongr
    _ = _ := by unfold sizeBudget scratchWidth; ring

/-- All actual numerical machines and positive coefficients precede every
runtime parameter. No phase, count, framing or execution is supplied. -/
theorem raw_phase :
    ∃ (states D K H J G C : ℕ) (M : TM0.Machine Symbol (Fin (states + 1))),
      0 < D ∧ 0 < K ∧ 0 < H ∧ 0 < J ∧ 0 < G ∧ 0 < C ∧ ∀ q r t d : ℕ,
        Runs M (PaidCayleyInput.input q r t d)
          (GaussianCodec.encode (RedundantCayley.phaseData q ((r : ℤ) - t) d))
          (C * sizeBudget D K H J G q r t d) (C * sizeBudget D K H J G q r t d) := by
  obtain ⟨qA, D, K, cA, A, hD, hK, hcA, hA⟩ := PaidSmallAngleResources.raw_angle
  obtain ⟨qP, cP, P, hcP, hP⟩ := PaidCayleyDenominator.raw_denominator
  obtain ⟨qV, cV, V, hcV, hV⟩ := PaidRedundantFractionDivision.raw_division
  obtain ⟨qL, G, J, L, hG, hJ, hL⟩ := PaidGaussianIteration.raw_iterates
  let H := cA + cP + cV + 1
  have hH : 0 < H := by dsimp [H]; omega
  have ha : ∀ q r t d, Runs A (PaidCayleyInitSource.input q r t d)
      (RedundantGridTable.encode (CayleyInitData.angle q r t d))
      (PaidCayleyInitSource.angleTime D K H q r t d)
      (PaidCayleyInitSource.angleTime D K H q r t d) := by
    intro q r t d
    have hf := Nat.mul_le_mul_right (PaidSmallAngleResources.sizeBudget D K q r t d)
      (show cA ≤ H by dsimp [H]; omega)
    exact runs_mono (hA q r t d) hf hf
  have hp : ∀ d, Runs P (natBits d) (RedundantGridTable.encode (CayleyInitData.denominator d))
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
    (PaidCayleyPhaseSource.program A P V L) PaidCayleyPhaseSource.rawSlot PaidCayleyPhaseSource.outputSlot
  refine ⟨states, D, K, H, J, G, C, M, hD, hK, hH, hJ, hG, hC, ?_⟩
  intro q r t d
  have e := PaidCayleyPhaseSource.source_exec A P V L D K H J G ha hp hv hL q r t d
  have hr := hM (CayleyPhaseData.originalInput q r t d)
    (GaussianCodec.encode (CayleyPhaseData.model q r t d))
    (PaidCayleyPhaseSource.budget D K H J G q r t d) default (PaidCayleyPhaseSource.finalState q r t d)
    e (PaidCayleyPhaseSource.output q r t d)
  have hf := Nat.mul_le_mul_left C (rawBudget_bound D K H J G q r t d)
  exact runs_mono hr hf hf

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyPhaseResources
