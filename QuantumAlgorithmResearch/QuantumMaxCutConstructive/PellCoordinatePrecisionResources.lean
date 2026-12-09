import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellCoordinatePrecisionData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellParameters
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalSquare
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionProduct
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionInverse
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Actual coordinate precision from the sole original Pell index. Five fixed
raw machines produce the denominator, its square, a physically appended scale,
the exact unreduced product and its original total inverse. Each composition
bridge and both resource allowances are included. The allowance is polynomial
in the numerical index, not its binary input length. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellCoordinatePrecisionResources

def sizeBudget (H k : ℕ) : ℕ :=
 PaidPellParameters.sizeBudget H k+(1+PellCoordinatePrecisionData.width k)^3+1

theorem sizeBudget_mono (H : ℕ) {k l : ℕ} (hk : k≤l) :
 sizeBudget H k ≤ sizeBudget H l := by
 dsimp only [sizeBudget,PaidPellParameters.sizeBudget,PellRuntimeData.sizeBase,
  PellRuntimeData.width,PellCoordinatePrecisionData.width]
 gcongr

private theorem compose_same_envelope {q₁ q₂ : ℕ}
 (M₁ : TM0.Machine Symbol (Fin (q₁+1))) (M₂ : TM0.Machine Symbol (Fin (q₂+1)))
 (a b c : Bits) (c₁ c₂ B : ℕ) (hB : 1≤B)
 (h₁ : Runs M₁ a b (c₁*B) (c₁*B))
 (h₂ : Runs M₂ b c (c₂*B) (c₂*B)) :
 Runs (@composeMachine q₁ q₂ M₁ M₂) a c ((c₁+c₂+1)*B) ((c₁+c₂+1)*B) := by
 have ht : c₁*B+c₂*B+1≤(c₁+c₂+1)*B := by
  simp only [Nat.add_mul,Nat.one_mul]
  omega
 have hs₁ : c₁*B≤(c₁+c₂+1)*B := by
  simp only [Nat.add_mul,Nat.one_mul]
  omega
 have hs₂ : c₂*B≤(c₁+c₂+1)*B := by
  simp only [Nat.add_mul,Nat.one_mul]
  omega
 exact compose_runs M₁ M₂ a b c _ _ _ _ _ _ h₁ h₂ ht hs₁ hs₂

/-- The machine is fixed before every original runtime index. Neither the
denominator, the scale codec nor the precision fraction is an input. -/
theorem raw_precision :
 ∃ (states H coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),
 0<H ∧ 0<coef ∧ ∀ k : ℕ, Runs M (natBits k)
  (RedundantGridTable.encode (PellCoordinatePrecisionData.delta k))
  (coef*sizeBudget H k) (coef*sizeBudget H k) := by
 obtain ⟨qP,H,cP,P,hH,hcP,hP⟩:=PaidPellParameters.raw_denominator
 obtain ⟨qS,cS,S,hcS,hS⟩:=PaidNaturalSquare.raw_fraction_square
 obtain ⟨qF,cF,F,hcF,hF⟩:=PaidFixedSuffix.raw_append
  (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1000))
 obtain ⟨qM,cM,M,hcM,hM⟩:=PaidRedundantFractionProduct.raw_product
 obtain ⟨qI,cI,I,hcI,hI⟩:=PaidRedundantFractionInverse.raw_inverse
 let PS:=@composeMachine qP qS P S
 let qPS:=(qP+1)+qS
 let PSF:=@composeMachine qPS qF PS F
 let qPSF:=(qPS+1)+qF
 let PSFM:=@composeMachine qPSF qM PSF M
 let qPSFM:=(qPSF+1)+qM
 let coef:=(((cP+cS+1)+cF+1)+cM+1)+cI+1
 refine ⟨(qPSFM+1)+qI,H,coef,@composeMachine qPSFM qI PSFM I,hH,
  by dsimp [coef];omega,?_⟩
 intro k
 let B:=sizeBudget H k
 have hB : 1≤B := by dsimp [B,sizeBudget];omega
 have hp : PaidPellParameters.sizeBudget H k≤B := by dsimp [B,sizeBudget];omega
 have hw : (1+PellCoordinatePrecisionData.width k)^3≤B := by dsimp [B,sizeBudget];omega
 have h23 : (1+PellCoordinatePrecisionData.width k)^2≤(1+PellCoordinatePrecisionData.width k)^3 :=
  Nat.pow_le_pow_right (by omega) (by decide : 2≤3)
 have lift3 : ∀ {n : ℕ}, n≤PellCoordinatePrecisionData.width k → (1+n)^3≤B := by
  intro n hn
  exact (Nat.pow_le_pow_left (Nat.add_le_add_left hn 1) 3).trans hw
 have lift2 : ∀ {n : ℕ}, n≤PellCoordinatePrecisionData.width k → (1+n)^2≤B := by
  intro n hn
  exact (Nat.pow_le_pow_left (Nat.add_le_add_left hn 1) 2).trans (h23.trans hw)
 have p : Runs P (natBits k) (natBits (PellCoordinatePrecisionData.q k)) (cP*B) (cP*B) :=
  runs_mono (hP k) (Nat.mul_le_mul_left cP hp) (Nat.mul_le_mul_left cP hp)
 have s : Runs S (natBits (PellCoordinatePrecisionData.q k)) (RedundantGridTable.encode (PellCoordinatePrecisionData.square k))
  (cS*B) (cS*B) :=
  runs_mono (hS (PellCoordinatePrecisionData.q k)) (Nat.mul_le_mul_left cS (lift3 (PellCoordinatePrecisionData.q_nat_length k)))
   (Nat.mul_le_mul_left cS (lift3 (PellCoordinatePrecisionData.q_nat_length k)))
 have f := runs_mono (hF (RedundantGridTable.encode (PellCoordinatePrecisionData.square k)))
  (Nat.mul_le_mul_left cF (lift2 (PellCoordinatePrecisionData.square_length k)))
  (Nat.mul_le_mul_left cF (lift2 (PellCoordinatePrecisionData.square_length k)))
 have m : Runs M
  (RedundantGridTable.encode (PellCoordinatePrecisionData.square k)++RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1000))
  (RedundantGridTable.encode (PellCoordinatePrecisionData.scaled k)) (cM*B) (cM*B) :=
  runs_mono (hM (PellCoordinatePrecisionData.square k) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1000))
   (Nat.mul_le_mul_left cM (lift3 (PellCoordinatePrecisionData.scaled_input_length k)))
   (Nat.mul_le_mul_left cM (lift3 (PellCoordinatePrecisionData.scaled_input_length k)))
 have i : Runs I (RedundantGridTable.encode (PellCoordinatePrecisionData.scaled k))
  (RedundantGridTable.encode (PellCoordinatePrecisionData.delta k)) (cI*B) (cI*B) :=
  runs_mono (hI (PellCoordinatePrecisionData.scaled k)) (Nat.mul_le_mul_left cI (lift2 (PellCoordinatePrecisionData.scaled_length k)))
   (Nat.mul_le_mul_left cI (lift2 (PellCoordinatePrecisionData.scaled_length k)))
 have ps:=compose_same_envelope P S _ _ _ cP cS B hB p s
 have psf:=compose_same_envelope PS F _ _ _ (cP+cS+1) cF B hB ps f
 have psfm:=compose_same_envelope PSF M _ _ _ ((cP+cS+1)+cF+1) cM B hB psf m
 exact compose_same_envelope PSFM I _ _ _ (((cP+cS+1)+cF+1)+cM+1) cI B hB psfm i

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellCoordinatePrecisionResources
