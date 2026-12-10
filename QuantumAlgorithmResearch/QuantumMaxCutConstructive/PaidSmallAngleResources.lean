import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSmallAngleSource
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCanonicalIntegerDifference
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidResidualCompiler
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! A fixed original small-angle machine from the four actual natural fields.
The canonical signed difference and all numerical intermediates are constructed
internally. The explicit polynomial bounds are in numerical q/r/t/d.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSmallAngleResources
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

def width (q r t d : ℕ) : ℕ := 8 * (RedundantCayley.piBudget d + q + r + t + d + 10) + 20
def sourceSize (D K q r t d : ℕ) : ℕ :=
  let W := width q r t d
  12200 * (1 + W) ^ 2 +
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (PaidSmallAngleSource.piTime D K d) +
    2 * Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (K * (1 + W) ^ 3) +
    2 * Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2 * W) (K * (1 + 2 * W) ^ 3) + 3
def scratchWidth (D K q r t d : ℕ) : ℕ := width q r t d + sourceSize D K q r t d
def sizeBudget (D K q r t d : ℕ) : ℕ :=
  (1 + width q r t d) ^ 2 + sourceSize D K q r t d +
    41 * (1 + width q r t d) ^ 2 +
    Fintype.card PaidSmallAngleSource.Slot *
      (scratchWidth D K q r t d ^ 2 + 3 * scratchWidth D K q r t d + 3) + 2

theorem index_bound (r t : ℕ) : Bound (r + t) (PaidSmallAngleSource.indexFrac r t) := by
  apply ofInt_bound
  have h : ((r : ℤ) - t).natAbs ≤ r + t := by
    simpa using Int.natAbs_sub_le (r : ℤ) (t : ℤ)
  exact h.trans (Nat.lt_two_pow_self (n := r + t)).le

theorem divisor_bound (q : ℕ) : Bound (q + 3) (PaidSmallAngleSource.divisor q) := by
  apply ofNat_bound
  have h := Nat.mul_le_mul_left 8 (Nat.lt_two_pow_self (n := q)).le
  simpa only [Nat.pow_add, Nat.reducePow, Nat.mul_comm] using h

theorem numerator_bound (r t d : ℕ) :
    Bound (RedundantCayley.piBudget d + (r + t) + 1) (PaidSmallAngleSource.numerator r t d) :=
  mul_bound (neg_bound (RedundantCayley.pi_bound d)) (index_bound r t)

theorem angle_bound (q r t d : ℕ) :
    Bound (RedundantCayley.piBudget d + q + r + t + 5) (PaidSmallAngleSource.angle q r t d) := by
  exact mono (div_bound (numerator_bound r t d) (divisor_bound q)) (by omega)

theorem input_length_bound (q r t d : ℕ) :
    (PaidAngleInput.input q r t d).length ≤ width q r t d := by
  have hq := PaidMachinPiResources.natBits_length_bound q
  have hr := PaidMachinPiResources.natBits_length_bound r
  have ht := PaidMachinPiResources.natBits_length_bound t
  have hd := PaidMachinPiResources.natBits_length_bound d
  simp only [PaidAngleInput.input, List.length_append]
  unfold width
  omega

theorem codec_lengths (q r t d : ℕ) :
    (RedundantGridTable.encode (RedundantCayley.pi d)).length ≤ width q r t d ∧
    (RedundantGridTable.encode (neg (RedundantCayley.pi d))).length ≤ width q r t d ∧
    (RedundantGridTable.encode (PaidSmallAngleSource.indexFrac r t)).length ≤ width q r t d ∧
    (RedundantGridTable.encode (PaidSmallAngleSource.divisor q)).length ≤ width q r t d ∧
    (RedundantGridTable.encode (PaidSmallAngleSource.numerator r t d)).length ≤ width q r t d ∧
    (RedundantGridTable.encode (PaidSmallAngleSource.angle q r t d)).length ≤ width q r t d := by
  have hp := RedundantGridTable.encode_length (RedundantCayley.pi_bound d)
  have hn := RedundantGridTable.encode_length (neg_bound (RedundantCayley.pi_bound d))
  have hi := RedundantGridTable.encode_length (index_bound r t)
  have hv := RedundantGridTable.encode_length (divisor_bound q)
  have hm := RedundantGridTable.encode_length (numerator_bound r t d)
  have ha := RedundantGridTable.encode_length (angle_bound q r t d)
  unfold width
  omega

private theorem call_mono {a b s t : ℕ} (hab : a ≤ b) (hst : s ≤ t) :
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget a s ≤ Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget b t := by
  unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
  gcongr

theorem source_budget_bound (D K q r t d : ℕ) :
    PaidSmallAngleSource.budget D K q r t d ≤ sourceSize D K q r t d := by
  let W := width q r t d
  obtain ⟨hp, hn, hi, hv, hm, ha⟩ := codec_lengths q r t d
  have hinput := input_length_bound q r t d
  have hq : (natBits q).length ≤ W := by
    simp only [PaidAngleInput.input, List.length_append] at hinput
    omega
  have hrt : (natBits r ++ natBits t).length ≤ W := by
    simp only [PaidAngleInput.input, List.length_append] at hinput
    simp only [List.length_append]
    omega
  have hd : (natBits d).length ≤ W := by
    simp only [PaidAngleInput.input, List.length_append] at hinput
    omega
  have hf : PaidAngleInput.budget q r t d ≤ 2000 * (1 + W) ^ 2 :=
    (PaidAngleInput.budget_bound q r t d).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hneg : PaidFractionNegation.budget (RedundantCayley.pi d) ≤ 10000 * (1 + W) ^ 2 := by
    apply (PaidFractionNegation.budget_bound (RedundantCayley.pi_bound d)).trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    dsimp [W, width]
    omega
  have hpi := call_mono hd (le_refl (PaidSmallAngleSource.piTime D K d))
  have hiTime : PaidSmallAngleSource.indexTime K r t ≤ K * (1 + W) ^ 3 := by
    unfold PaidSmallAngleSource.indexTime
    gcongr
  have hnTime : PaidSmallAngleSource.denTime K q ≤ K * (1 + W) ^ 3 := by
    unfold PaidSmallAngleSource.denTime
    gcongr
  have hindex := call_mono hrt hiTime
  have hden := call_mono hq hnTime
  have hmulTime : PaidSmallAngleSource.mulTime K r t d ≤ K * (1 + 2 * W) ^ 3 := by
    unfold PaidSmallAngleSource.mulTime
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    simp only [List.length_append]
    omega
  have hdivTime : PaidSmallAngleSource.divTime K q r t d ≤ K * (1 + 2 * W) ^ 3 := by
    unfold PaidSmallAngleSource.divTime
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    simp only [List.length_append]
    omega
  have hmul := PaidBinaryMachineCall.budget_bound (time := PaidSmallAngleSource.mulTime K r t d) hn hi
  have hdiv := PaidBinaryMachineCall.budget_bound (time := PaidSmallAngleSource.divTime K q r t d) hm hv
  change PaidBinaryMachineCall.budget (RedundantGridTable.encode (neg (RedundantCayley.pi d)))
    (RedundantGridTable.encode (PaidSmallAngleSource.indexFrac r t)) (PaidSmallAngleSource.mulTime K r t d) ≤
      100 * (1 + W) ^ 2 + Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2 * W) (PaidSmallAngleSource.mulTime K r t d) + 1 at hmul
  change PaidBinaryMachineCall.budget (RedundantGridTable.encode (PaidSmallAngleSource.numerator r t d))
    (RedundantGridTable.encode (PaidSmallAngleSource.divisor q)) (PaidSmallAngleSource.divTime K q r t d) ≤
      100 * (1 + W) ^ 2 + Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2 * W) (PaidSmallAngleSource.divTime K q r t d) + 1 at hdiv
  have hmulCall := call_mono (le_refl (2 * W)) hmulTime
  have hdivCall := call_mono (le_refl (2 * W)) hdivTime
  unfold PaidSmallAngleSource.budget sourceSize
  change _ ≤ 12200 * (1 + W) ^ 2 +
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (PaidSmallAngleSource.piTime D K d) +
    2 * Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (K * (1 + W) ^ 3) +
    2 * Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2 * W) (K * (1 + 2 * W) ^ 3) + 3
  omega

theorem rawBudget_bound (D K q r t d : ℕ) :
    PaidResidualCompiler.rawBudget (K := PaidSmallAngleSource.Slot) (PaidAngleInput.input q r t d)
      (RedundantGridTable.encode (PaidSmallAngleSource.angle q r t d))
      (PaidSmallAngleSource.budget D K q r t d) ≤ sizeBudget D K q r t d := by
  have hi := input_length_bound q r t d
  have hb := source_budget_bound D K q r t d
  have ho := (codec_lengths q r t d).2.2.2.2.2
  have hmain :
      (1 + (PaidAngleInput.input q r t d).length) ^ 2 + PaidSmallAngleSource.budget D K q r t d +
        41 * (1 + (RedundantGridTable.encode (PaidSmallAngleSource.angle q r t d)).length) ^ 2 +
        Fintype.card PaidSmallAngleSource.Slot *
          (((PaidAngleInput.input q r t d).length + PaidSmallAngleSource.budget D K q r t d) ^ 2 +
            3 * ((PaidAngleInput.input q r t d).length + PaidSmallAngleSource.budget D K q r t d) + 3) + 2 ≤
      sizeBudget D K q r t d := by
    unfold sizeBudget scratchWidth
    gcongr
  calc
    _ = (1 + (PaidAngleInput.input q r t d).length) ^ 2 + PaidSmallAngleSource.budget D K q r t d +
        41 * (1 + (RedundantGridTable.encode (PaidSmallAngleSource.angle q r t d)).length) ^ 2 +
        Fintype.card PaidSmallAngleSource.Slot *
          (((PaidAngleInput.input q r t d).length + PaidSmallAngleSource.budget D K q r t d) ^ 2 +
            3 * ((PaidAngleInput.input q r t d).length + PaidSmallAngleSource.budget D K q r t d) + 3) + 2 := by
      unfold PaidResidualCompiler.rawBudget PaidResidualCompiler.sourceBudget
      ring
    _ ≤ _ := hmain

/-- Every numerical subroutine is constructed internally, before all four
runtime fields. The output preserves the original total division at q=0. -/
theorem raw_angle :
    ∃ (states D K C : ℕ) (A : TM0.Machine Symbol (Fin (states + 1))),
      0 < D ∧ 0 < K ∧ 0 < C ∧ ∀ q r t d : ℕ,
        Runs A (PaidAngleInput.input q r t d)
          (RedundantGridTable.encode (RedundantCayley.smallAngle q ((r : ℤ) - t) d))
          (C * sizeBudget D K q r t d) (C * sizeBudget D K q r t d) := by
  obtain ⟨qP, D, cP, P, hD, hcP, hP⟩ := PaidMachinPiResources.raw_pi
  obtain ⟨qI, cI, I, hcI, hI⟩ := PaidCanonicalIntegerDifference.raw_difference
  obtain ⟨qN, cN, N, hcN, hN⟩ := PaidNaturalFraction.raw_scaled 8
  obtain ⟨qM, cM, M, hcM, hM⟩ := PaidRedundantFractionProduct.raw_product
  obtain ⟨qV, cV, V, hcV, hV⟩ := PaidRedundantFractionDivision.raw_division
  let K := cP + cI + cN + cM + cV + 1
  have hK : 0 < K := by dsimp [K]; omega
  have hp : ∀ d, Runs P (natBits d) (RedundantGridTable.encode (RedundantCayley.pi d))
      (PaidSmallAngleSource.piTime D K d) (PaidSmallAngleSource.piTime D K d) := by
    intro d
    have hf := Nat.mul_le_mul_right (PaidMachinPiResources.sizeBudget D d)
      (show cP ≤ K by dsimp [K]; omega)
    exact runs_mono (hP d) hf hf
  have hi : ∀ r t, Runs I (natBits r ++ natBits t)
      (RedundantGridTable.encode (PaidSmallAngleSource.indexFrac r t))
      (PaidSmallAngleSource.indexTime K r t) (PaidSmallAngleSource.indexTime K r t) := by
    intro r t
    have hf := Nat.mul_le_mul (show cI ≤ K by dsimp [K]; omega)
      (Nat.pow_le_pow_right (by omega : 0 < 1 + (natBits r ++ natBits t).length)
        (by decide : 2 ≤ 3))
    exact runs_mono (hI r t) hf hf
  have hn : ∀ q, Runs N (natBits q) (RedundantGridTable.encode (PaidSmallAngleSource.divisor q))
      (PaidSmallAngleSource.denTime K q) (PaidSmallAngleSource.denTime K q) := by
    intro q
    have hf := Nat.mul_le_mul_right ((1 + (natBits q).length) ^ 3)
      (show cN ≤ K by dsimp [K]; omega)
    exact runs_mono (hN q) hf hf
  have hm : ∀ x y : Frac, Runs M (RedundantGridTable.encode x ++ RedundantGridTable.encode y)
      (RedundantGridTable.encode (mul x y))
      (K * (1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length) ^ 3)
      (K * (1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length) ^ 3) := by
    intro x y
    have hf := Nat.mul_le_mul_right ((1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length) ^ 3)
      (show cM ≤ K by dsimp [K]; omega)
    exact runs_mono (hM x y) hf hf
  have hv : ∀ x y : Frac, Runs V (RedundantGridTable.encode x ++ RedundantGridTable.encode y)
      (RedundantGridTable.encode (div x y))
      (K * (1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length) ^ 3)
      (K * (1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length) ^ 3) := by
    intro x y
    have hf := Nat.mul_le_mul_right ((1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length) ^ 3)
      (show cV ≤ K by dsimp [K]; omega)
    exact runs_mono (hV x y) hf hf
  obtain ⟨states, A, C, hC, hA⟩ := PaidResidualCompiler.raw_residual_compiler
    (PaidSmallAngleSource.program P I N M V) (.front .raw) PaidSmallAngleSource.outputSlot
  refine ⟨states, D, K, C, A, hD, hK, hC, ?_⟩
  intro q r t d
  have e := PaidSmallAngleSource.source_exec P I N M V D K hp hi hn hm hv q r t d
  have hr := hA (PaidAngleInput.input q r t d)
    (RedundantGridTable.encode (PaidSmallAngleSource.angle q r t d))
    (PaidSmallAngleSource.budget D K q r t d) default (PaidSmallAngleSource.finalState q r t d)
    e (PaidSmallAngleSource.output q r t d)
  have hf := Nat.mul_le_mul_left C (rawBudget_bound D K q r t d)
  exact runs_mono hr hf hf

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSmallAngleResources
