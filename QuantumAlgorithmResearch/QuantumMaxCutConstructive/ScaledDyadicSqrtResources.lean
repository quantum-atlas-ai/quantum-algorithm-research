import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidScaledDyadicSqrt
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionSquareRaw
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionDivision
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionProduct
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.ScaledSqrt.SqrtBounds

/-! Complete actual scaled upper bracket. All four child machines are selected
internally before every count and fraction pair. Both arithmetic stored widths
and the extra simulation square around the cold unit machine are retained. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ScaledDyadicSqrtResources
structure Constants where
 square : ℕ
 divide : ℕ
 unit : DyadicSqrtColdUpper.Constants
 unitCoef : ℕ
 product : ℕ

def squareTime (P : Constants) (s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := P.square*(1+(RedundantGridTable.encode s).length)^3
def divisionTime (P : Constants) (q s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :=
 P.divide*(1+(ScaledDyadicSqrtData.divisionInput q s).length)^3
def productTime (P : Constants) (q s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) :=
 P.product*(1+(ScaledDyadicSqrtData.productInput q s j).length)^3
def unitTime (P : Constants) (n j : ℕ) :=
 P.unitCoef*DyadicSqrtColdUpper.sizeBudget P.unit (ScaledDyadicSqrtData.width n 0) j

def sourceSize (P : Constants) (n j : ℕ) :=
 let W:=ScaledDyadicSqrtData.width n j
 20000*(1+n)^2+500*(1+W)^2+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (P.square*(1+W)^3)+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (P.divide*(1+W)^3)+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (unitTime P n j)+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (P.product*(1+W)^3)+3

def sizeBudget (P : Constants) (n j : ℕ) := (1+n)^2+sourceSize P n j+(1+ScaledDyadicSqrtData.width n j)^2

private theorem raw_budget_mono {m n t u : ℕ} (hm:m ≤ n) (ht:t ≤ u) :
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget m t ≤ Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n u := by
 unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

private theorem binary_budget_bound (left right : Bits) (time cap W : ℕ)
 (hl:left.length ≤ W) (hr:right.length ≤ W) (hj:(left++right).length ≤ W) (ht:time ≤ cap) :
 PaidBinaryMachineCall.budget left right time ≤ 100*(1+W)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W cap+1 := by
 have hh:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths left.reverse right.reverse
  (by simpa only [List.length_reverse] using hl) (by simpa only [List.length_reverse] using hr)
 have hc:=raw_budget_mono (by simpa only [List.length_append] using hj) ht
 unfold PaidBinaryMachineCall.budget
 omega

theorem source_budget_bound (P : Constants) (j : ℕ) (q s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 PaidScaledDyadicSqrt.budget j q s (squareTime P s) (divisionTime P q s)
  (unitTime P (ScaledDyadicSqrtData.input j q s).length j) (productTime P q s j) ≤
 sourceSize P (ScaledDyadicSqrtData.input j q s).length j := by
 let n:=(ScaledDyadicSqrtData.input j q s).length
 let W:=ScaledDyadicSqrtData.width n j
 have hW0:ScaledDyadicSqrtData.width n 0 ≤ W:=ScaledDyadicSqrtData.width_mono le_rfl (Nat.zero_le j)
 obtain ⟨hj,hq,hs⟩:=ScaledDyadicSqrtData.input_lengths j q s
 have hn:n ≤ W:=by dsimp [W,ScaledDyadicSqrtData.width];omega
 have hjW:(natBits j).length ≤ W:=hj.trans hn
 have hqW:(RedundantGridTable.encode q).length ≤ W:=hq.trans hn
 have hsW:(RedundantGridTable.encode s).length ≤ W:=hs.trans hn
 have hsq: (RedundantGridTable.encode (ScaledDyadicSqrtData.squareS s)).length ≤ W:=
  (ScaledDyadicSqrtData.squareS_length j q s).trans hW0
 have hd:(ScaledDyadicSqrtData.divisionInput q s).length ≤ W:=
  (ScaledDyadicSqrtData.division_input_length j q s).trans hW0
 have hu:(ScaledDyadicSqrtData.unitInput j q s).length ≤ W:=
  (ScaledDyadicSqrtData.unit_input_length j q s).trans hW0
 have he:(RedundantGridTable.encode (ScaledDyadicSqrtData.unitEndpoint q s j)).length ≤ W:=
  ScaledDyadicSqrtData.unitEndpoint_length j q s
 have hp:(ScaledDyadicSqrtData.productInput q s j).length ≤ W:=
  ScaledDyadicSqrtData.product_input_length j q s
 have hf:PaidScaledDyadicInput.budget j q s ≤ 20000*(1+n)^2:=le_rfl
 have hc:PaidWordCopy.budget (RedundantGridTable.encode s) ≤ 100*(1+W)^2:=
  (PaidWordCopy.budget_bound _).trans (Nat.mul_le_mul_left 100
   (Nat.pow_le_pow_left (Nat.add_le_add_left hsW 1) 2))
 have hA:=raw_budget_mono hsW (Nat.mul_le_mul_left P.square
  (Nat.pow_le_pow_left (Nat.add_le_add_left hsW 1) 3))
 have hD:=binary_budget_bound (RedundantGridTable.encode q) (RedundantGridTable.encode (ScaledDyadicSqrtData.squareS s))
  (divisionTime P q s) (P.divide*(1+W)^3) W hqW hsq hd
  (Nat.mul_le_mul_left P.divide (Nat.pow_le_pow_left (Nat.add_le_add_left hd 1) 3))
 have hK:PaidIndexedScoreInputPack.budget (natBits j) (RedundantGridTable.encode (ScaledDyadicSqrtData.normalized q s)) [] [] ≤
  200*(1+W)^2:=by
  unfold PaidIndexedScoreInputPack.budget PaidIndexedScoreInputPack.sizeBudget
  apply Nat.mul_le_mul_left 200
  apply Nat.pow_le_pow_left _ 2
  simp only [List.length_nil,Nat.add_zero]
  have hh:=(ScaledDyadicSqrtData.unit_input_length j q s).trans hW0
  simp only [ScaledDyadicSqrtData.unitInput,List.length_append] at hh
  omega
 have hU:=raw_budget_mono hu (le_refl (unitTime P n j))
 change Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (ScaledDyadicSqrtData.unitInput j q s).length
  (unitTime P (ScaledDyadicSqrtData.input j q s).length j) ≤
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (unitTime P n j) at hU
 have hP:=binary_budget_bound (RedundantGridTable.encode s) (RedundantGridTable.encode (ScaledDyadicSqrtData.unitEndpoint q s j))
  (productTime P q s j) (P.product*(1+W)^3) W hsW he hp
  (Nat.mul_le_mul_left P.product (Nat.pow_le_pow_left (Nat.add_le_add_left hp 1) 3))
 change Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (RedundantGridTable.encode s).length (squareTime P s) ≤
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (P.square*(1+W)^3) at hA
 unfold PaidScaledDyadicSqrt.budget sourceSize
 change _ ≤ 20000*(1+n)^2+500*(1+W)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (P.square*(1+W)^3)+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (P.divide*(1+W)^3)+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (unitTime P n j)+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (P.product*(1+W)^3)+3
 omega

/-- A single fixed actual machine before all original counts and fractions.
The normalized argument, unit answer and retained scale are all produced or
preserved during this run, with no child execution supplied by the caller. -/
theorem raw_upper :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (j : ℕ) (q s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac),
 Runs M (ScaledDyadicSqrtData.input j q s) (ScaledDyadicSqrtData.output q s j)
  (coef*sizeBudget P (ScaledDyadicSqrtData.input j q s).length j)
  (coef*sizeBudget P (ScaledDyadicSqrtData.input j q s).length j) := by
 obtain ⟨qA,CA,A,hCA,hA⟩:=PaidFractionSquareRaw.raw_square
 obtain ⟨qD,CD,D,hCD,hD⟩:=PaidRedundantFractionDivision.raw_division
 obtain ⟨qU,PU,CU,U,hCU,hU⟩:=DyadicSqrtColdUpper.raw_certified_upper
 obtain ⟨qP,CP,R,hCP,hR⟩:=PaidRedundantFractionProduct.raw_product
 let P:Constants:=⟨CA,CD,PU,CU,CP⟩
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (PaidScaledDyadicSqrt.program A D U R)
  PaidScaledDyadicSqrt.rawSlot PaidScaledDyadicSqrt.outputSlot
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro j q s
 let n:=(ScaledDyadicSqrtData.input j q s).length
 let tA:=squareTime P s
 let tD:=divisionTime P q s
 let tU:=unitTime P n j
 let tP:=productTime P q s j
 have hUF:CU*DyadicSqrtColdUpper.sizeBudget PU (ScaledDyadicSqrtData.unitInput j q s).length j ≤ tU:=by
  exact Nat.mul_le_mul_left CU (DyadicSqrtColdUpper.sizeBudget_mono PU
   (ScaledDyadicSqrtData.unit_input_length j q s) le_rfl)
 have hUnit:=runs_mono (hU (ScaledDyadicSqrtData.normalized q s) j).1 hUF hUF
 obtain ⟨ticks,hr,hclock⟩:=PaidScaledDyadicSqrt.source_exec A D U R j q s tA tA tD tD tU tU tP tP
  (hA s) (hD q (ScaledDyadicSqrtData.squareS s)) hUnit (hR s (ScaledDyadicSqrtData.unitEndpoint q s j))
 have h:=hM (ScaledDyadicSqrtData.input j q s) (ScaledDyadicSqrtData.output q s j) ticks default hr
 have hb:=source_budget_bound P j q s
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidScaledDyadicSqrt.program A D U R) ticks
  (TM2.init PaidScaledDyadicSqrt.rawSlot (ScaledDyadicSqrtData.input j q s).reverse) ≤
  PaidScaledDyadicSqrt.budget j q s tA tD tU tP at hclock
 change PaidScaledDyadicSqrt.budget j q s tA tD tU tP ≤ sourceSize P n j at hb
 have ho:=Nat.pow_le_pow_left (Nat.add_le_add_left (ScaledDyadicSqrtData.output_length j q s) 1) 2
 have hf:(1+(ScaledDyadicSqrtData.input j q s).length)^2+
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidScaledDyadicSqrt.program A D U R) ticks
   (TM2.init PaidScaledDyadicSqrt.rawSlot (ScaledDyadicSqrtData.input j q s).reverse)+
  (1+(ScaledDyadicSqrtData.output q s j).length)^2 ≤ sizeBudget P n j:=by
  unfold sizeBudget
  dsimp only [n] at *
  omega
 exact runs_mono h (Nat.mul_le_mul_left coef hf) (Nat.mul_le_mul_left coef hf)

theorem raw_certified_upper :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (j : ℕ) (q s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac),
 Runs M (ScaledDyadicSqrtData.input j q s) (ScaledDyadicSqrtData.output q s j)
  (coef*sizeBudget P (ScaledDyadicSqrtData.input j q s).length j)
  (coef*sizeBudget P (ScaledDyadicSqrtData.input j q s).length j) ∧
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (ScaledDyadicSqrtData.endpoint q s j)=
  (Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value s) j).2.1 := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_upper
 exact ⟨states,P,coef,M,hcoef,fun j q s=>⟨hM j q s,ScaledDyadicSqrtData.endpoint_value q s j⟩⟩

theorem raw_accurate_upper :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (j : ℕ) (q s : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac),0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value s →
 0 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q → Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value s*Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value s →
 Runs M (ScaledDyadicSqrtData.input j q s) (ScaledDyadicSqrtData.output q s j)
  (coef*sizeBudget P (ScaledDyadicSqrtData.input j q s).length j)
  (coef*sizeBudget P (ScaledDyadicSqrtData.input j q s).length j) ∧
 0 ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (ScaledDyadicSqrtData.endpoint q s j):ℝ)-Real.sqrt (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q:ℝ) ∧
 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (ScaledDyadicSqrtData.endpoint q s j):ℝ)-Real.sqrt (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q:ℝ) ≤
  (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value s:ℝ)/(2:ℝ)^j := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_upper
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro j q s hs hq hqs
 have h:=ScaledDyadicSqrtData.endpoint_accuracy q s j hs hq hqs
 exact ⟨hM j q s,h.2.2.2.1,h.2.2.2.2⟩

theorem unitTime_mono (P : Constants) {m n i j : ℕ} (hm:m ≤ n) (hi:i ≤ j) :
 unitTime P m i ≤ unitTime P n j := by
 unfold unitTime
 exact Nat.mul_le_mul_left P.unitCoef (DyadicSqrtColdUpper.sizeBudget_mono P.unit
  (ScaledDyadicSqrtData.width_mono hm le_rfl) hi)

theorem sourceSize_mono (P : Constants) {m n i j : ℕ} (hm:m ≤ n) (hi:i ≤ j) :
 sourceSize P m i ≤ sourceSize P n j := by
 have hW:=ScaledDyadicSqrtData.width_mono hm hi
 have hU:=unitTime_mono P hm hi
 unfold sourceSize
 dsimp only
 unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

theorem sizeBudget_mono (P : Constants) {m n i j : ℕ} (hm:m ≤ n) (hi:i ≤ j) :
 sizeBudget P m i ≤ sizeBudget P n j := by
 unfold sizeBudget
 exact Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_left (Nat.add_le_add_left hm 1) 2)
  (sourceSize_mono P hm hi)) (Nat.pow_le_pow_left
   (Nat.add_le_add_left (ScaledDyadicSqrtData.width_mono hm hi) 1) 2)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ScaledDyadicSqrtResources
