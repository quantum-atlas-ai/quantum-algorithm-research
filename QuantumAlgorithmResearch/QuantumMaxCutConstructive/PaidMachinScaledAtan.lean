import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinAtan
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionProduct
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Scale the original atan codec using actual suffix emission and multiplication.

One machine reads the sole count field, computes the unreduced original atan,
physically appends the fixed scale codec, and runs the full fraction product.
Both composition bridges are charged.  Stored-field commutativity, rather than
rational interpretation, aligns the output with the original Machin ordering.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinScaledAtan
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

def atanTerm (base n : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := RedundantCayley.atan (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat base)) n
def scaled (base scale n : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat scale) (atanTerm base n)
def accLength (b n : ℕ) : ℕ := 8 * MachinStateSize.accBound b n + 12
def sizeBudget (base coef b scale n : ℕ) : ℕ :=
  PaidMachinAtan.polynomialBudget base coef b n + (1 + accLength b n) ^ 2 +
    (1 + accLength b n + (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat scale)).length) ^ 3 + 2

private theorem frac_ext {x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac} (hn : x.num = y.num) (hd : x.den = y.den) : x = y := by
  cases x
  cases y
  cases hn
  cases hd
  rfl

theorem mul_ofNat_comm (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (scale : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat scale) = Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat scale) x := by
  apply frac_ext <;> simp [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.mul, Nat.mul_comm]

theorem acc_length_bound {base b : ℕ} (hbase : base ≤ 2 ^ b) (n : ℕ) :
    (RedundantGridTable.encode (atanTerm base n)).length ≤ accLength b n :=
  RedundantGridTable.encode_length (MachinStateSize.acc_bound hbase n)

theorem sizeBudget_mono_coef {base b scale n coef coef' : ℕ} (hcoef : coef ≤ coef') :
    sizeBudget base coef b scale n ≤ sizeBudget base coef' b scale n := by
  unfold sizeBudget PaidMachinAtan.polynomialBudget PaidMachinStateIteration.polynomialBudget
  dsimp only
  gcongr

theorem raw_scaled (base : ℕ) (hb : 0 < base) (b : ℕ) (hbase : base ≤ 2 ^ b) (scale : ℕ) :
    ∃ (r coef C : ℕ) (N : TM0.Machine Symbol (Fin (r + 1))), 0 < coef ∧ 0 < C ∧
      ∀ n : ℕ, Runs N (natBits n) (RedundantGridTable.encode (scaled base scale n))
        (C * sizeBudget base coef b scale n) (C * sizeBudget base coef b scale n) := by
  obtain ⟨rA, coef, CA, A, hc, hCA, hA⟩ := PaidMachinAtan.bounded_atan base hb
  obtain ⟨rP, CP, P, hCP, hP⟩ := PaidFixedSuffix.raw_append (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat scale))
  obtain ⟨rM, CM, M, hCM, hM⟩ := PaidRedundantFractionProduct.raw_product
  let C := CA + CP + CM + 2
  let AP := @composeMachine rA rP A P
  let N := @composeMachine ((rA + 1) + rP) rM AP M
  refine ⟨(((rA + 1) + rP) + 1) + rM, coef, C, N, hc, by dsimp [C]; omega, ?_⟩
  intro n
  let x := RedundantGridTable.encode (atanTerm base n)
  let k := RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat scale)
  let BA := PaidMachinAtan.polynomialBudget base coef b n
  let BP := (1 + accLength b n) ^ 2
  let BM := (1 + accLength b n + k.length) ^ 3
  have hx : x.length ≤ accLength b n := acc_length_bound hbase n
  have hpfee := Nat.mul_le_mul_left CP (Nat.pow_le_pow_left
    (show 1 + x.length ≤ 1 + accLength b n by omega) 2)
  have hplen : 1 + (x ++ k).length ≤ 1 + accLength b n + k.length := by
    simp only [List.length_append]
    omega
  have hmfee := Nat.mul_le_mul_left CM (Nat.pow_le_pow_left hplen 3)
  have hAr : Runs A (natBits n) x (CA * BA) (CA * BA) := hA b n hbase
  have hPr : Runs P x (x ++ k) (CP * BP) (CP * BP) :=
    runs_mono (hP x) hpfee hpfee
  have hMr : Runs M (x ++ k) (RedundantGridTable.encode (scaled base scale n))
      (CM * BM) (CM * BM) := by
    have he := hM (atanTerm base n) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat scale)
    rw [mul_ofNat_comm] at he
    exact runs_mono he hmfee hmfee
  have hAP : Runs AP (natBits n) (x ++ k) (CA * BA + CP * BP + 1)
      (CA * BA + CP * BP + 1) :=
    compose_runs A P (natBits n) x (x ++ k) _ _ _ _ _ _ hAr hPr
      (by omega) (by omega) (by omega)
  have hCA' : CA * BA ≤ C * BA := Nat.mul_le_mul_right _ (by dsimp [C]; omega)
  have hCP' : CP * BP ≤ C * BP := Nat.mul_le_mul_right _ (by dsimp [C]; omega)
  have hCM' : CM * BM ≤ C * BM := Nat.mul_le_mul_right _ (by dsimp [C]; omega)
  have hC : 1 ≤ C := by dsimp [C]; omega
  have htime : (CA * BA + CP * BP + 1) + CM * BM + 1 ≤ C * (BA + BP + BM + 2) := by
    simp only [Nat.mul_add]
    omega
  have hspaceAP : CA * BA + CP * BP + 1 ≤ C * (BA + BP + BM + 2) := by omega
  have hspaceM : CM * BM ≤ C * (BA + BP + BM + 2) := by omega
  exact compose_runs AP M (natBits n) (x ++ k) (RedundantGridTable.encode (scaled base scale n))
    _ _ _ _ _ _ hAP hMr htime hspaceAP hspaceM

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinScaledAtan
