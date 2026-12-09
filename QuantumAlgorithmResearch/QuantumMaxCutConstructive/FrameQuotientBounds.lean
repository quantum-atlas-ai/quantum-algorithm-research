import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFrameQuotients
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ChartUpperResources
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! Paid resource envelope for the actual multiple-bank frame quotient source.
The chart's complete runtime remains inside its real outer raw-call square.
These are source bounds; no new raw machine or free output banks are asserted. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.FrameQuotientBounds
open VectorNormRadiusData (Vec)
open FrameMatrixData
structure Constants where
 chart : ChartUpperResources.Constants
 chartCoef : ℕ
 sign : ℕ
 division : ℕ

def chartTime (P : Constants) (n j : ℕ) := P.chartCoef*ChartUpperResources.sizeBudget P.chart n j
def signTime (P : Constants) (n j : ℕ) := P.sign*(1+width n j)^2
def divisionTime (P : Constants) (n j : ℕ) := P.division*(1+2*width n j)^3
def sourceSize (P : Constants) (n j : ℕ) :=
 30100*(1+n)^2+5000*(1+width n j)^2+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (chartTime P n j)+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (width n j) (signTime P n j)+
 3*Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*width n j) (divisionTime P n j)+200

private theorem raw_budget_mono {m n t u : ℕ} (hm:m ≤ n) (ht:t ≤ u) :
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget m t ≤ Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n u := by
 unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

private theorem binary_budget_bound (left right : Bits) (time W : ℕ)
 (hj:(left++right).length ≤ W) :
 PaidBinaryMachineCall.budget left right time ≤ 100*(1+W)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*W) time+1 := by
 have hl:left.length ≤ W:=by simp only [List.length_append] at hj;omega
 have hr:right.length ≤ W:=by simp only [List.length_append] at hj;omega
 have hh:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths left.reverse right.reverse
  (by simpa only [List.length_reverse] using hl) (by simpa only [List.length_reverse] using hr)
 have hc:=raw_budget_mono (by omega : left.length+right.length ≤ 2*W) (le_refl time)
 unfold PaidBinaryMachineCall.budget
 omega

theorem source_budget_bound (P : Constants) (j : ℕ) (y : Vec) :
 PaidFrameQuotients.budget j y (chartTime P (input j y).length j) (signTime P (input j y).length j)
  (fun _=>divisionTime P (input j y).length j) ≤ sourceSize P (input j y).length j := by
 let n:=(input j y).length
 let W:=width n j
 let T:=(1+W)^2
 have hn:n ≤ W:=by unfold W width DirectionChartData.width;omega
 have hj:(natBits j).length ≤ W:=((input_lengths j y).1).trans hn
 have hy:(RedundantGridTable.encode (y 2)).length ≤ W:=
  ((VectorNormRadiusData.coordinate_length y 2).trans (input_lengths j y).2).trans hn
 have hd:(RedundantGridTable.encode (D j y)).length ≤ W:=D_length j y
 have hc:=PaidWordCopy.budget_bound (input j y)
 have hf:PaidCountVectorInput.budget j y ≤ 30000*(1+n)^2:=le_rfl
 have hdc:PaidFrameQuotients.drainFee (natBits j) ≤ 6*T := by
  have hsq:=Nat.pow_le_pow_left hj 2
  unfold PaidFrameQuotients.drainFee T
  nlinarith only [hj,hsq,Nat.zero_le W,Nat.zero_le (W^2)]
 have hs:=raw_budget_mono hy (le_refl (signTime P n j))
 have hcopy:PaidWordCopy.budget (RedundantGridTable.encode (D j y)) ≤ 100*T:=
  (PaidWordCopy.budget_bound _).trans
   (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (Nat.add_le_add_left hd 1) 2))
 have hb (i : Fin 3) :=binary_budget_bound (RedundantGridTable.encode (divisionLeft j y i))
  (RedundantGridTable.encode (divisionRight j y i)) (divisionTime P n j) W (division_input_length j y i)
 have hsum:(∑i : Fin 3,PaidBinaryMachineCall.budget (RedundantGridTable.encode (divisionLeft j y i))
  (RedundantGridTable.encode (divisionRight j y i)) (divisionTime P n j)) ≤
  3*(100*T+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*W) (divisionTime P n j)+1) := by
  calc
   _ ≤ ∑_i : Fin 3,(100*T+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*W) (divisionTime P n j)+1) :=
    Finset.sum_le_sum (by intro i _;exact hb i)
   _ = _ := by simp
 have hL:PaidFrameQuotients.literalFee=122:=rfl
 unfold PaidFrameQuotients.budget sourceSize
 rw [hL]
 change PaidWordCopy.budget (input j y)+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (chartTime P n j)+
  PaidCountVectorInput.budget j y+PaidFrameQuotients.drainFee (natBits j)+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (RedundantGridTable.encode (y 2)).length (signTime P n j)+
  2*PaidWordCopy.budget (RedundantGridTable.encode (D j y))+
  (∑i : Fin 3,PaidBinaryMachineCall.budget (RedundantGridTable.encode (divisionLeft j y i))
   (RedundantGridTable.encode (divisionRight j y i)) (divisionTime P n j))+122+1 ≤
  30100*(1+n)^2+5000*T+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (chartTime P n j)+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (signTime P n j)+3*Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*W) (divisionTime P n j)+200
 change PaidWordCopy.budget (input j y) ≤ 100*(1+n)^2 at hc
 omega

theorem sourceSize_mono (P : Constants) {m n i j : ℕ} (hm:m ≤ n) (hi:i ≤ j) :
 sourceSize P m i ≤ sourceSize P n j := by
 have hc:=ChartUpperResources.sizeBudget_mono P.chart hm hi
 have hw:=FrameMatrixData.width_mono hm hi
 unfold sourceSize chartTime signTime divisionTime Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.FrameQuotientBounds
