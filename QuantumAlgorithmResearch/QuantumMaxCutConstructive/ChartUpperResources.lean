import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidChartUpper
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionAbsolute
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionAddition
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionProduct
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ScaledDyadicSqrtResources
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.ScaledSqrt.SqrtBounds

/-! A fixed raw chart producer from count and the original three fractions.
All four arithmetic machines are selected internally, before all runtime data.
Their complete costs remain under the actual outer stack-machine simulation. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ChartUpperResources
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational DirectionChartData
structure Constants where
 sign : ℕ
 absolute : ℕ
 addition : ℕ
 product : ℕ
 scaled : ScaledDyadicSqrtResources.Constants
 scaledCoef : ℕ

def absTime (P : Constants) (n j : ℕ) := P.absolute*PaidFractionAbsolute.sizeBudget P.sign (width n j)
def addTime (P : Constants) (n j : ℕ) := P.addition*(1+width n j)^6
def productTime (P : Constants) (n j : ℕ) := P.product*(1+width n j)^3
def scaledTime (P : Constants) (n j : ℕ) :=
 P.scaledCoef*ScaledDyadicSqrtResources.sizeBudget P.scaled (width n 0) j

def sourceSize (P : Constants) (n j : ℕ) :=
 30000*(1+n)^2+10000*(1+width n j)^2+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (width n j) (absTime P n j)+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (width n j) (addTime P n j)+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (width n j) (productTime P n j)+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (width n j) (scaledTime P n j)+1000

def sizeBudget (P : Constants) (n j : ℕ) :=
 (1+n)^2+sourceSize P n j+(1+width n j)^2

private theorem raw_budget_mono {m n t u : ℕ} (hm:m≤ n) (ht:t≤ u) :
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget m t≤ Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n u := by
 unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget;gcongr

private theorem binary_budget_bound (left right : Bits) (time W : ℕ) (h:(left++right).length≤ W) :
 PaidBinaryMachineCall.budget left right time≤100*(1+W)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W time+1 := by
 have hl:left.length≤ W:=by simp only [List.length_append] at h;omega
 have hr:right.length≤ W:=by simp only [List.length_append] at h;omega
 have hh:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths left.reverse right.reverse
  (by simpa only [List.length_reverse] using hl) (by simpa only [List.length_reverse] using hr)
 have hc:=raw_budget_mono (by simpa only [List.length_append] using h) (le_refl time)
 unfold PaidBinaryMachineCall.budget
 omega

theorem source_budget_bound (P : Constants) (j : ℕ) (y : VectorNormRadiusData.Vec) :
 PaidChartUpper.budget j y (absTime P (input j y).length j) (addTime P (input j y).length j)
  (productTime P (input j y).length j) (scaledTime P (input j y).length j)≤ sourceSize P (input j y).length j := by
 let n:=(input j y).length
 let W:=width n j
 let U:=(1+W)^2
 change PaidChartUpper.budget j y (absTime P n j) (addTime P n j)
  (productTime P n j) (scaledTime P n j)≤ sourceSize P n j
 have h0:width n 0≤ W:=width_mono (le_refl n) (Nat.zero_le j)
 have hn:n≤ W:=by unfold W width;omega
 have hy (i : Fin 3) : (RedundantGridTable.encode (y i)).length≤ n:=
  (VectorNormRadiusData.coordinate_length y i).trans (input_lengths j y).2
 have hd (i : Fin 3) : PaidChartUpper.drainFee (RedundantGridTable.encode (y i))≤6*U := by
  have hi: (RedundantGridTable.encode (y i)).length≤ W:=(hy i).trans hn
  have hsq:=Nat.pow_le_pow_left hi 2
  unfold PaidChartUpper.drainFee U
  nlinarith only [hi,hsq,Nat.zero_le W,Nat.zero_le (W^2)]
 have hd0:=hd 0
 have hd1:=hd 1
 have hf:=PaidCountVectorInput.budget_bound j y
 have ha:=raw_budget_mono ((hy 2).trans hn) (le_refl (absTime P n j))
 have hD:=binary_budget_bound (RedundantGridTable.encode (ofNat 1)) (RedundantGridTable.encode (chartAbs y))
  (addTime P n j) W ((chart_add_input_length j y).trans h0)
 have hP:=binary_budget_bound (RedundantGridTable.encode (ofNat 2)) (RedundantGridTable.encode (chartSum y))
  (productTime P n j) W ((chart_mul_input_length j y).trans h0)
 have hS:=raw_budget_mono ((chart_scaled_input_length j y).trans h0) (le_refl (scaledTime P n j))
 have hp:PaidIndexedScoreInputPack.budget (natBits j) (RedundantGridTable.encode (chartSquare y))
  (RedundantGridTable.encode (ofNat 2)) []≤200*U := by
  have hh:1+(natBits j).length+(RedundantGridTable.encode (chartSquare y)).length+
   (RedundantGridTable.encode (ofNat 2)).length≤1+W:=by
   have he:=(chart_scaled_input_length j y).trans h0
   simp only [chartScaledInput,ScaledDyadicSqrtData.input,List.length_append] at he
   omega
  have hsq:=Nat.pow_le_pow_left hh 2
  unfold PaidIndexedScoreInputPack.budget PaidIndexedScoreInputPack.sizeBudget
  simp only [List.length_nil,Nat.add_zero]
  exact Nat.mul_le_mul_left 200 hsq
 have hL:PaidChartUpper.literalFee 0+PaidChartUpper.literalFee 1+PaidChartUpper.literalFee 2=326:=by rfl
 unfold PaidChartUpper.budget sourceSize
 change _≤30000*(1+n)^2+10000*U+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (absTime P n j)+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (addTime P n j)+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (productTime P n j)+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (scaledTime P n j)+1000
 change PaidCountVectorInput.budget j y≤30000*(1+n)^2 at hf
 have hU:0≤ U:=Nat.zero_le _
 omega

/-- Sole count plus the original twelve coordinate fields. No sign, chart
polynomial, scale, intermediate execution or endpoint is supplied. -/
theorem raw_upper :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (j : ℕ) (y : VectorNormRadiusData.Vec),Runs M (input j y) (chartOutput j y)
  (coef*sizeBudget P (input j y).length j) (coef*sizeBudget P (input j y).length j) := by
 obtain ⟨qA,CA,AA,A,hCA,hAA,hA⟩:=PaidFractionAbsolute.raw_abs
 obtain ⟨qD,CD,D,hCD,hD⟩:=PaidRedundantFractionAddition.raw_addition
 obtain ⟨qP,CP,R,hCP,hR⟩:=PaidRedundantFractionProduct.raw_product
 obtain ⟨qS,PS,CS,S,hCS,hS⟩:=ScaledDyadicSqrtResources.raw_upper
 let P:Constants:=⟨CA,AA,CD,CP,PS,CS⟩
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (PaidChartUpper.program A D R S)
  PaidChartUpper.rawSlot PaidChartUpper.outputSlot
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro j y
 let n:=(input j y).length
 let W:=width n j
 have h0:width n 0≤ W:=width_mono (le_refl n) (Nat.zero_le j)
 have hn:n≤ W:=by unfold W width;omega
 have hy:(RedundantGridTable.encode (y 2)).length≤ W:=
  ((VectorNormRadiusData.coordinate_length y 2).trans (input_lengths j y).2).trans hn
 have hAF:=Nat.mul_le_mul_left AA (PaidFractionAbsolute.sizeBudget_mono CA hy)
 have hDF:=Nat.mul_le_mul_left CD (Nat.pow_le_pow_left (Nat.add_le_add_left ((chart_add_input_length j y).trans h0) 1) 6)
 have hPF:=Nat.mul_le_mul_left CP (Nat.pow_le_pow_left (Nat.add_le_add_left ((chart_mul_input_length j y).trans h0) 1) 3)
 have hSF:=Nat.mul_le_mul_left CS (ScaledDyadicSqrtResources.sizeBudget_mono PS
  (chart_scaled_input_length j y) (le_refl j))
 have ha:Runs A (RedundantGridTable.encode (y 2)) (RedundantGridTable.encode (chartAbs y))
  (absTime P n j) (absTime P n j):=runs_mono (hA (y 2)) hAF hAF
 have hd:Runs D (chartAddInput y) (RedundantGridTable.encode (chartSum y))
  (addTime P n j) (addTime P n j):=runs_mono (hD (ofNat 1) (chartAbs y)) hDF hDF
 have hp:Runs R (chartMulInput y) (RedundantGridTable.encode (chartSquare y))
  (productTime P n j) (productTime P n j):=runs_mono (hR (ofNat 2) (chartSum y)) hPF hPF
 have hs:Runs S (chartScaledInput j y) (chartOutput j y)
  (scaledTime P n j) (scaledTime P n j):=runs_mono (hS j (chartSquare y) (ofNat 2)) hSF hSF
 obtain ⟨ticks,hr,hclock⟩:=PaidChartUpper.source_exec A D R S j y _ _ _ _ _ _ _ _ ha hd hp hs
 have h:=hM (input j y) (chartOutput j y) ticks default hr
 have hb:=source_budget_bound P j y
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidChartUpper.program A D R S) ticks
  (TM2.init PaidChartUpper.rawSlot (input j y).reverse)≤
  PaidChartUpper.budget j y (absTime P n j) (addTime P n j) (productTime P n j) (scaledTime P n j) at hclock
 have ho:=Nat.pow_le_pow_left (Nat.add_le_add_left (chart_output_length j y) 1) 2
 have hf:(1+(input j y).length)^2+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidChartUpper.program A D R S) ticks
  (TM2.init PaidChartUpper.rawSlot (input j y).reverse)+(1+(chartOutput j y).length)^2≤ sizeBudget P n j:=by
  unfold sizeBudget
  dsimp only [n] at hclock ⊢
  omega
 exact runs_mono h (Nat.mul_le_mul_left coef hf) (Nat.mul_le_mul_left coef hf)

theorem absTime_mono (P : Constants) {m n i j : ℕ} (hn:m≤ n) (hi:i≤ j) : absTime P m i≤ absTime P n j :=
 Nat.mul_le_mul_left P.absolute (PaidFractionAbsolute.sizeBudget_mono P.sign (width_mono hn hi))
theorem scaledTime_mono (P : Constants) {m n i j : ℕ} (hn:m≤ n) (hi:i≤ j) : scaledTime P m i≤ scaledTime P n j :=
 Nat.mul_le_mul_left P.scaledCoef (ScaledDyadicSqrtResources.sizeBudget_mono P.scaled
  (width_mono hn (le_refl 0)) hi)
theorem sizeBudget_mono (P : Constants) {m n i j : ℕ} (hn:m≤ n) (hi:i≤ j) : sizeBudget P m i≤ sizeBudget P n j := by
 have hw:=width_mono hn hi
 have ha:=absTime_mono P hn hi
 have hs:=scaledTime_mono P hn hi
 unfold sizeBudget sourceSize addTime productTime Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

theorem raw_certified :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (j : ℕ) (y : VectorNormRadiusData.Vec),Runs M (input j y) (chartOutput j y)
  (coef*sizeBudget P (input j y).length j) (coef*sizeBudget P (input j y).length j) ∧
  value (chartEndpoint y j)=(Qatlib.Concepts.ScaledSqrt.SqrtBounds.bracket (2*(1+|value (y 2)|)) 2 j).2.1 ∧
  0<value (chartEndpoint y j) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_upper
 exact ⟨states,P,coef,M,hcoef,fun j y=>⟨hM j y,chartEndpoint_value y j,chartEndpoint_pos y j⟩⟩

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ChartUpperResources
