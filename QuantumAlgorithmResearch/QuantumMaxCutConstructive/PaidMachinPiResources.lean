import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinPiSource
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidResidualCompiler
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! A real original Machin pi machine from the sole precision field.
Both branch machines are obtained from their actual scaled-atan constructions.
The final contract has no supplied branch execution or intermediate codec.
All polynomial bounds here are in the numerical precision d.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinPiResources
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

def leftBound (d : ℕ) : ℕ := 4 + MachinStateSize.accBound 3 (d + 3) + 1
def rightBound (d : ℕ) : ℕ := 2 + MachinStateSize.accBound 8 (d + 3) + 1
def countWidth (d : ℕ) : ℕ := 2 * (d + 3) + 1
def sourceSize (D d : ℕ) : ℕ :=
  400000 * (2 * d + 2) ^ 2 +
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (countWidth d) (PaidMachinPiSource.time5 D (d + 3)) +
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (countWidth d) (PaidMachinPiSource.time239 D (d + 3)) +
    PaidFractionSubtraction.inputBudget (leftBound d) (rightBound d) + 1
def outWidth (d : ℕ) : ℕ := 8 * RedundantCayley.piBudget d + 12
def scratchWidth (D d : ℕ) : ℕ := 2 * d + 1 + sourceSize D d
def sizeBudget (D d : ℕ) : ℕ :=
  (1 + (2 * d + 1)) ^ 2 + sourceSize D d + 41 * (1 + outWidth d) ^ 2 +
    Fintype.card PaidMachinPiSource.Slot *
      (scratchWidth D d ^ 2 + 3 * scratchWidth D d + 3) + 2

theorem natBits_length_bound (n : ℕ) : (natBits n).length ≤ 2 * n + 1 := by
  have h := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le n
  rw [natBits_length]
  omega

theorem left_bound (d : ℕ) : Bound (leftBound d) (PaidMachinPiSource.left d) := by
  have hs : Bound 4 (ofNat 16) := ofNat_bound (by decide)
  have ha := MachinStateSize.acc_bound (v := 5) (b := 3) (by decide) (d + 3)
  exact mul_bound hs ha

theorem right_bound (d : ℕ) : Bound (rightBound d) (PaidMachinPiSource.right d) := by
  have hs : Bound 2 (ofNat 4) := ofNat_bound (by decide)
  have ha := MachinStateSize.acc_bound (v := 239) (b := 8) (by decide) (d + 3)
  exact mul_bound hs ha

theorem source_budget_bound (D d : ℕ) : PaidMachinPiSource.budget D d ≤ sourceSize D d := by
  have hn := natBits_length_bound d
  have hc : (natBits (d + 3)).length ≤ countWidth d := natBits_length_bound (d + 3)
  have hp := PaidMachinCountPreparation.budget_bound d
  change PaidMachinCountPreparation.budget d ≤ 400000 * (1 + (natBits d).length) ^ 2 at hp
  have hfront : PaidMachinCountPreparation.budget d ≤ 400000 * (2 * d + 2) ^ 2 := by
    apply hp.trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    omega
  have h5 : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits (d + 3)).length (PaidMachinPiSource.time5 D (d + 3)) ≤
      Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (countWidth d) (PaidMachinPiSource.time5 D (d + 3)) := by
    unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
    gcongr
  have h239 : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits (d + 3)).length (PaidMachinPiSource.time239 D (d + 3)) ≤
      Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (countWidth d) (PaidMachinPiSource.time239 D (d + 3)) := by
    unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
    gcongr
  have hsub := PaidFractionSubtraction.budget_bound (left_bound d) (right_bound d)
  unfold PaidMachinPiSource.budget sourceSize
  omega

theorem output_length_bound (d : ℕ) :
    (RedundantGridTable.encode (RedundantCayley.pi d)).length ≤ outWidth d :=
  RedundantGridTable.encode_length (RedundantCayley.pi_bound d)

theorem rawBudget_bound (D d : ℕ) :
    PaidResidualCompiler.rawBudget (K := PaidMachinPiSource.Slot) (natBits d)
      (RedundantGridTable.encode (RedundantCayley.pi d)) (PaidMachinPiSource.budget D d) ≤
        sizeBudget D d := by
  have hi := natBits_length_bound d
  have hb := source_budget_bound D d
  have ho := output_length_bound d
  have hmain :
      (1 + (natBits d).length) ^ 2 + PaidMachinPiSource.budget D d +
        41 * (1 + (RedundantGridTable.encode (RedundantCayley.pi d)).length) ^ 2 +
        Fintype.card PaidMachinPiSource.Slot *
          (((natBits d).length + PaidMachinPiSource.budget D d) ^ 2 +
            3 * ((natBits d).length + PaidMachinPiSource.budget D d) + 3) + 2 ≤ sizeBudget D d := by
    unfold sizeBudget scratchWidth
    gcongr
  calc
    _ = (1 + (natBits d).length) ^ 2 + PaidMachinPiSource.budget D d +
        41 * (1 + (RedundantGridTable.encode (RedundantCayley.pi d)).length) ^ 2 +
        Fintype.card PaidMachinPiSource.Slot *
          (((natBits d).length + PaidMachinPiSource.budget D d) ^ 2 +
            3 * ((natBits d).length + PaidMachinPiSource.budget D d) + 3) + 2 := by
      unfold PaidResidualCompiler.rawBudget PaidResidualCompiler.sourceBudget
      ring
    _ ≤ _ := hmain

/-- Both fixed branch machines are constructed before the precision input.
The input is literally natBits d and the output is the original unreduced pi.
The budget is a numerical-d polynomial, including actual residual cleanup. -/
theorem raw_pi :
    ∃ (q D C : ℕ) (M : TM0.Machine TM.Symbol (Fin (q + 1))), 0 < D ∧ 0 < C ∧
      ∀ d : ℕ, Runs M (natBits d) (RedundantGridTable.encode (RedundantCayley.pi d))
        (C * sizeBudget D d) (C * sizeBudget D d) := by
  obtain ⟨q5, coef5, C5, M5, hc5, hC5, h5⟩ :=
    PaidMachinScaledAtan.raw_scaled 5 (by decide) 3 (by decide) 16
  obtain ⟨q239, coef239, C239, M239, hc239, hC239, h239⟩ :=
    PaidMachinScaledAtan.raw_scaled 239 (by decide) 8 (by decide) 4
  let D := coef5 + coef239 + C5 + C239 + 1
  have hD : 0 < D := by dsimp [D]; omega
  have hcoef5 : coef5 ≤ D := by dsimp [D]; omega
  have hcoef239 : coef239 ≤ D := by dsimp [D]; omega
  have hC5D : C5 ≤ D := by dsimp [D]; omega
  have hC239D : C239 ≤ D := by dsimp [D]; omega
  have hb5 (n : ℕ) :
      C5 * PaidMachinScaledAtan.sizeBudget 5 coef5 3 16 n ≤ PaidMachinPiSource.time5 D n :=
    Nat.mul_le_mul hC5D (PaidMachinScaledAtan.sizeBudget_mono_coef hcoef5)
  have hb239 (n : ℕ) :
      C239 * PaidMachinScaledAtan.sizeBudget 239 coef239 8 4 n ≤ PaidMachinPiSource.time239 D n :=
    Nat.mul_le_mul hC239D (PaidMachinScaledAtan.sizeBudget_mono_coef hcoef239)
  have hbranch5 (n : ℕ) : Runs M5 (natBits n)
      (RedundantGridTable.encode (PaidMachinScaledAtan.scaled 5 16 n))
      (PaidMachinPiSource.time5 D n) (PaidMachinPiSource.time5 D n) :=
    runs_mono (h5 n) (hb5 n) (hb5 n)
  have hbranch239 (n : ℕ) : Runs M239 (natBits n)
      (RedundantGridTable.encode (PaidMachinScaledAtan.scaled 239 4 n))
      (PaidMachinPiSource.time239 D n) (PaidMachinPiSource.time239 D n) :=
    runs_mono (h239 n) (hb239 n) (hb239 n)
  obtain ⟨q, M, C, hC, hM⟩ := PaidResidualCompiler.raw_residual_compiler
    (PaidMachinPiSource.program M5 M239) (.front PaidMachinCountPreparation.rawSlot) PaidMachinPiSource.outputSlot
  refine ⟨q, D, C, M, hD, hC, ?_⟩
  intro d
  have e := PaidMachinPiSource.source_exec M5 M239 D hbranch5 hbranch239 d
  have hr := hM (natBits d) (RedundantGridTable.encode (RedundantCayley.pi d))
    (PaidMachinPiSource.budget D d) default (PaidMachinPiSource.finalState d) e (PaidMachinPiSource.output d)
  have hf := Nat.mul_le_mul_left C (rawBudget_bound D d)
  exact runs_mono hr hf hf

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinPiResources
