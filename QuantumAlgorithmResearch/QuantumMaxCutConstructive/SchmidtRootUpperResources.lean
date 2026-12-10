import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtRootUpperData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionInverse
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedSuffix
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionProduct
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ClogCeilResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ScaledDyadicSqrtResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Actual original Schmidt root from the sole tolerance fraction. The total
inverse and its physically appended scale feed the actual product and ceiling
logarithm; a second literal suffix supplies the fixed radicand and scale to the
existing cold scaled-square-root machine. All six machines are fixed before
runtime input, and the five ordinary composition bridges are charged. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtRootUpperResources
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
structure Constants where
 clog : ClogCeilResources.Constants
 scaled : ScaledDyadicSqrtResources.Constants

def sizeBudget (P : Constants) (n : ℕ) :=
 (1+SchmidtRootUpperData.scaledWidth n)^3+
 ClogCeilResources.sizeBudget P.clog (SchmidtRootUpperData.width n)+
 ScaledDyadicSqrtResources.sizeBudget P.scaled (SchmidtRootUpperData.scaledWidth n) (SchmidtRootUpperData.width n)+1

theorem sizeBudget_mono (P : Constants) {m n : ℕ} (h:m≤n) : sizeBudget P m ≤ sizeBudget P n := by
 have hw:=SchmidtRootUpperData.width_mono h
 have hs:=SchmidtRootUpperData.scaledWidth_mono h
 have hc:=ClogCeilResources.sizeBudget_mono P.clog hw
 have hu:=ScaledDyadicSqrtResources.sizeBudget_mono P.scaled hs hw
 unfold sizeBudget
 gcongr

private theorem compose_same_envelope {q₁ q₂ : ℕ}
 (M₁ : TM0.Machine Symbol (Fin (q₁+1))) (M₂ : TM0.Machine Symbol (Fin (q₂+1)))
 (a b c : Bits) (c₁ c₂ B : ℕ) (hB : 1≤B)
 (h₁ : Runs M₁ a b (c₁*B) (c₁*B)) (h₂ : Runs M₂ b c (c₂*B) (c₂*B)) :
 Runs (@composeMachine q₁ q₂ M₁ M₂) a c ((c₁+c₂+1)*B) ((c₁+c₂+1)*B) := by
 have ht : c₁*B+c₂*B+1≤(c₁+c₂+1)*B := by simp only [Nat.add_mul,Nat.one_mul];omega
 have hs₁ : c₁*B≤(c₁+c₂+1)*B := by simp only [Nat.add_mul,Nat.one_mul];omega
 have hs₂ : c₂*B≤(c₁+c₂+1)*B := by simp only [Nat.add_mul,Nat.one_mul];omega
 exact compose_runs M₁ M₂ a b c _ _ _ _ _ _ h₁ h₂ ht hs₁ hs₂

/-- One actual machine before every stored tolerance, including cancellation
zero and negative denominators. Its endpoint is the original rootUpper value;
positive-tolerance accuracy is a separate interpretation of this same output. -/
theorem raw_upper :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac,Runs M (RedundantGridTable.encode delta) (SchmidtRootUpperData.output delta)
  (coef*sizeBudget P (RedundantGridTable.encode delta).length)
  (coef*sizeBudget P (RedundantGridTable.encode delta).length) := by
 obtain ⟨qI,cI,I,hcI,hI⟩:=PaidRedundantFractionInverse.raw_inverse
 obtain ⟨qA,cA,A,hcA,hA⟩:=PaidFixedSuffix.raw_append (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 128))
 obtain ⟨qM,cM,M,hcM,hM⟩:=PaidRedundantFractionProduct.raw_product
 obtain ⟨qC,PC,cC,C,hcC,hC⟩:=ClogCeilResources.raw_clog_ceil
 obtain ⟨qS,cS,S,hcS,hS⟩:=PaidFixedSuffix.raw_append
  (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 50)++RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 8))
 obtain ⟨qU,PU,cU,U,hcU,hU⟩:=ScaledDyadicSqrtResources.raw_upper
 let P:Constants:=⟨PC,PU⟩
 let IA:=@composeMachine qI qA I A
 let qIA:=(qI+1)+qA
 let IAM:=@composeMachine qIA qM IA M
 let qIAM:=(qIA+1)+qM
 let IAMC:=@composeMachine qIAM qC IAM C
 let qIAMC:=(qIAM+1)+qC
 let IAMCS:=@composeMachine qIAMC qS IAMC S
 let qIAMCS:=(qIAMC+1)+qS
 let coef:=((((cI+cA+1)+cM+1)+cC+1)+cS+1)+cU+1
 refine ⟨(qIAMCS+1)+qU,P,coef,@composeMachine qIAMCS qU IAMCS U,by dsimp [coef];omega,?_⟩
 intro delta
 let n:=(RedundantGridTable.encode delta).length
 let W:=SchmidtRootUpperData.width n
 let L:=SchmidtRootUpperData.scaledWidth n
 let B:=sizeBudget P n
 have hB:1≤B:=by dsimp [B,sizeBudget];omega
 have hbdef:B=(1+L)^3+ClogCeilResources.sizeBudget PC W+ScaledDyadicSqrtResources.sizeBudget PU L W+1:=rfl
 have hcube:(1+L)^3≤B:=by rw [hbdef];omega
 have h23:(1+L)^2≤(1+L)^3:=Nat.pow_le_pow_right (by omega) (by decide : 2≤3)
 have hWL:W≤L:=by dsimp [W,L,SchmidtRootUpperData.scaledWidth];omega
 have hn:n≤L:=by dsimp [L,SchmidtRootUpperData.scaledWidth,SchmidtRootUpperData.width];omega
 have lift3:∀{m:ℕ},m≤L→(1+m)^3≤B:=by
  intro m hm
  exact (Nat.pow_le_pow_left (Nat.add_le_add_left hm 1) 3).trans hcube
 have lift2:∀{m:ℕ},m≤L→(1+m)^2≤B:=by
  intro m hm
  exact (Nat.pow_le_pow_left (Nat.add_le_add_left hm 1) 2).trans (h23.trans hcube)
 have hi:Runs I (RedundantGridTable.encode delta) (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv delta)) (cI*B) (cI*B):=
  runs_mono (hI delta) (Nat.mul_le_mul_left cI (lift2 hn)) (Nat.mul_le_mul_left cI (lift2 hn))
 have hinv:(RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv delta)).length ≤ L:=
  (SchmidtRootUpperData.inverse_length delta).trans hWL
 have ha:=runs_mono (hA (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv delta)))
  (Nat.mul_le_mul_left cA (lift2 hinv)) (Nat.mul_le_mul_left cA (lift2 hinv))
 have hprod:(SchmidtRootUpperData.productInput delta).length≤L:=
  (SchmidtRootUpperData.inversion_input_length delta).trans hWL
 have hm:Runs M (SchmidtRootUpperData.productInput delta) (RedundantGridTable.encode (SchmidtRootUpperData.ratio delta))
  (cM*B) (cM*B):=runs_mono (hM (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.inv delta) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 128))
   (Nat.mul_le_mul_left cM (lift3 hprod)) (Nat.mul_le_mul_left cM (lift3 hprod))
 have hclog:=ClogCeilResources.sizeBudget_mono PC (SchmidtRootUpperData.ratio_length delta)
 have hcCap:ClogCeilResources.sizeBudget PC W≤B:=by rw [hbdef];omega
 have hcfee:ClogCeilResources.sizeBudget PC (RedundantGridTable.encode (SchmidtRootUpperData.ratio delta)).length≤B:=
  hclog.trans hcCap
 have hc:Runs C (RedundantGridTable.encode (SchmidtRootUpperData.ratio delta))
  (natBits (SchmidtRootUpperData.fuel delta)) (cC*B) (cC*B):=
  runs_mono (hC (SchmidtRootUpperData.ratio delta)) (Nat.mul_le_mul_left cC hcfee) (Nat.mul_le_mul_left cC hcfee)
 have hcount:(natBits (SchmidtRootUpperData.fuel delta)).length≤L:=by
  have h:=SchmidtRootUpperData.fuel_length delta
  change (natBits (SchmidtRootUpperData.fuel delta)).length ≤ 2*W+1 at h
  change (natBits (SchmidtRootUpperData.fuel delta)).length ≤ 2*W+33
  omega
 have hs:Runs S (natBits (SchmidtRootUpperData.fuel delta)) (SchmidtRootUpperData.scaledInput delta)
  (cS*B) (cS*B):=runs_mono (hS (natBits (SchmidtRootUpperData.fuel delta)))
   (Nat.mul_le_mul_left cS (lift2 hcount)) (Nat.mul_le_mul_left cS (lift2 hcount))
 have hu0:=ScaledDyadicSqrtResources.sizeBudget_mono PU
  (SchmidtRootUpperData.scaledInput_length delta) (SchmidtRootUpperData.fuel_bound delta)
 have huCap:ScaledDyadicSqrtResources.sizeBudget PU L W≤B:=by rw [hbdef];omega
 have hufee:ScaledDyadicSqrtResources.sizeBudget PU (SchmidtRootUpperData.scaledInput delta).length
  (SchmidtRootUpperData.fuel delta)≤B:=hu0.trans huCap
 have hu:Runs U (SchmidtRootUpperData.scaledInput delta) (SchmidtRootUpperData.output delta) (cU*B) (cU*B):=
  runs_mono (hU (SchmidtRootUpperData.fuel delta) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 50) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 8))
   (Nat.mul_le_mul_left cU hufee) (Nat.mul_le_mul_left cU hufee)
 have hia:=compose_same_envelope I A _ _ _ cI cA B hB hi ha
 have hiam:=compose_same_envelope IA M _ _ _ (cI+cA+1) cM B hB hia hm
 have hiamc:=compose_same_envelope IAM C _ _ _ ((cI+cA+1)+cM+1) cC B hB hiam hc
 have hiamcs:=compose_same_envelope IAMC S _ _ _ (((cI+cA+1)+cM+1)+cC+1) cS B hB hiamc hs
 exact compose_same_envelope IAMCS U _ _ _ ((((cI+cA+1)+cM+1)+cC+1)+cS+1) cU B hB hiamcs hu

/-- Total production and the positive-tolerance quality concern the same word
and the same fixed machine. The phase/root interpretation never selects it. -/
theorem raw_certified :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ delta : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac,Runs M (RedundantGridTable.encode delta) (SchmidtRootUpperData.output delta)
  (coef*sizeBudget P (RedundantGridTable.encode delta).length)
  (coef*sizeBudget P (RedundantGridTable.encode delta).length) ∧
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (SchmidtRootUpperData.endpoint delta)=RationalSchmidtCoordinates.rootUpper (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta) ∧
 (0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta→1≤(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (SchmidtRootUpperData.endpoint delta):ℝ) ∧
  |(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (SchmidtRootUpperData.endpoint delta):ℝ)-RationalSchmidtCoordinates.root|≤(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value delta:ℝ)/16) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_upper
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro delta
 exact ⟨hM delta,SchmidtRootUpperData.endpoint_value delta,SchmidtRootUpperData.endpoint_accuracy delta⟩
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtRootUpperResources
