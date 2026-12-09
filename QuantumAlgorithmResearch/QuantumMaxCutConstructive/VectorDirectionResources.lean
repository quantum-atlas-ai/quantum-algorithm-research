import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidVectorDirection
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionDivision
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! The original count and twelve vector fields produce the exact redundant
normalized direction. The actual upper-norm and division implementations are
selected once, before every input. Whole-input preservation, two denominator
copies, three handoffs, every raw-call square, assembly and raw I/O are paid. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.VectorDirectionResources
open VectorNormRadiusData (Vec values)
open DirectionChartData
structure Constants where
 upper : VectorNormUpperResources.Constants
 upperCoef : ℕ
 division : ℕ

def upperTime (P : Constants) (n j : ℕ) := P.upperCoef*VectorNormUpperResources.sizeBudget P.upper n j
def divisionTime (P : Constants) (n j : ℕ) := P.division*(1+2*width n j)^3
def sourceSize (P : Constants) (n j : ℕ) :=
 30100*(1+n)^2+5000*(1+width n j)^2+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (upperTime P n j)+
 3*Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*width n j) (divisionTime P n j)+4

def sizeBudget (P : Constants) (n j : ℕ) := (1+n)^2+sourceSize P n j+(1+width n j)^2

private theorem raw_budget_mono {m n t u : ℕ} (hm:m ≤ n) (ht:t ≤ u) :
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget m t ≤ Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n u := by
 unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

private theorem binary_budget_bound (left right : Bits) (time W : ℕ)
 (hl:left.length ≤ W) (hr:right.length ≤ W) :
 PaidBinaryMachineCall.budget left right time ≤ 100*(1+W)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*W) time+1 := by
 have hh:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths left.reverse right.reverse
  (by simpa only [List.length_reverse] using hl) (by simpa only [List.length_reverse] using hr)
 have hc:=raw_budget_mono (by omega : left.length+right.length ≤ 2*W) (le_refl time)
 unfold PaidBinaryMachineCall.budget
 omega

theorem source_budget_bound (P : Constants) (j : ℕ) (x : Vec) :
 PaidVectorDirection.budget j x (upperTime P (input j x).length j)
  (fun _=>divisionTime P (input j x).length j) ≤ sourceSize P (input j x).length j := by
 let n:=(input j x).length
 let W:=width n j
 let T:=(1+W)^2
 have hn:n ≤ W:=by unfold W width;omega
 have hj:(natBits j).length ≤ W:=((input_lengths j x).1).trans hn
 have hx (i : Fin 3) : (RedundantGridTable.encode (x i)).length ≤ W :=
  ((VectorNormRadiusData.coordinate_length x i).trans (input_lengths j x).2).trans hn
 have hu:(RedundantGridTable.encode (upper x j)).length ≤ W:=upper_length j x
 have hd (i : Fin 3) : (RedundantGridTable.encode (direction x j i)).length ≤ W:=direction_length j x i
 have hc:=PaidWordCopy.budget_bound (input j x)
 have hf:PaidCountVectorInput.budget j x ≤ 30000*(1+n)^2:=le_rfl
 have huc : PaidWordCopy.budget (RedundantGridTable.encode (upper x j)) ≤ 100*T :=
  (PaidWordCopy.budget_bound _).trans
   (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (Nat.add_le_add_left hu 1) 2))
 have hb (i : Fin 3) := binary_budget_bound (RedundantGridTable.encode (x i))
  (RedundantGridTable.encode (upper x j)) (divisionTime P n j) W (hx i) hu
 have hs : (∑i : Fin 3,PaidBinaryMachineCall.budget (RedundantGridTable.encode (x i))
  (RedundantGridTable.encode (upper x j)) (divisionTime P n j)) ≤
  3*(100*T+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*W) (divisionTime P n j)+1) := by
  calc
   _ ≤ ∑_i : Fin 3,(100*T+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*W) (divisionTime P n j)+1) :=
    Finset.sum_le_sum (by intro i _;exact hb i)
   _ = _ := by simp
 have hp : PaidIndexedScoreInputPack.budget (natBits j) (RedundantGridTable.encode (direction x j 1))
  (RedundantGridTable.encode (direction x j 2)) (RedundantGridTable.encode (direction x j 0)) ≤ 3200*T := by
  have hlen:1+(natBits j).length+(RedundantGridTable.encode (direction x j 1)).length+
   (RedundantGridTable.encode (direction x j 2)).length+(RedundantGridTable.encode (direction x j 0)).length ≤
   4*(1+W) := by have h0:=hd 0;have h1:=hd 1;have h2:=hd 2;omega
  have h2:=Nat.pow_le_pow_left hlen 2
  unfold PaidIndexedScoreInputPack.budget PaidIndexedScoreInputPack.sizeBudget
  change _ ≤ 3200*(1+W)^2
  nlinarith only [h2]
 unfold PaidVectorDirection.budget sourceSize
 change PaidWordCopy.budget (input j x)+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (upperTime P n j)+
  PaidCountVectorInput.budget j x+2*PaidWordCopy.budget (RedundantGridTable.encode (upper x j))+
  (∑i : Fin 3,PaidBinaryMachineCall.budget (RedundantGridTable.encode (x i))
   (RedundantGridTable.encode (upper x j)) (divisionTime P n j))+
  PaidIndexedScoreInputPack.budget (natBits j) (RedundantGridTable.encode (direction x j 1))
   (RedundantGridTable.encode (direction x j 2)) (RedundantGridTable.encode (direction x j 0))+1 ≤
  30100*(1+n)^2+5000*T+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (upperTime P n j)+
  3*Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*W) (divisionTime P n j)+4
 change PaidWordCopy.budget (input j x) ≤ 100*(1+n)^2 at hc
 omega

theorem sizeBudget_mono (P : Constants) {m n i j : ℕ} (hm:m ≤ n) (hi:i ≤ j) :
 sizeBudget P m i ≤ sizeBudget P n j := by
 have hu:=VectorNormUpperResources.sizeBudget_mono P.upper hm hi
 have hw:=DirectionChartData.width_mono hm hi
 unfold sizeBudget sourceSize upperTime divisionTime Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

/-- A single actual finite machine precedes all runtime counts and original
vectors. No upper norm, divided component, bank or child run is supplied. -/
theorem raw_direction :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (j : ℕ) (x : Vec),Runs M (input j x) (directionOutput j x)
  (coef*sizeBudget P (input j x).length j) (coef*sizeBudget P (input j x).length j) := by
 obtain ⟨qU,PU,CU,U,hCU,hU⟩:=VectorNormUpperResources.raw_upper
 obtain ⟨qD,CD,D,hCD,hD⟩:=PaidRedundantFractionDivision.raw_division
 let P:Constants:=⟨PU,CU,CD⟩
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (PaidVectorDirection.program U D)
  PaidVectorDirection.rawSlot PaidVectorDirection.outputSlot
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro j x
 let n:=(input j x).length
 let W:=width n j
 let tU:=upperTime P n j
 let tD:=divisionTime P n j
 have hu:Runs U (input j x) (RedundantGridTable.encode (upper x j)) tU tU:=hU j x
 have hd (i : Fin 3) : Runs D (RedundantGridTable.encode (x i)++RedundantGridTable.encode (upper x j))
  (RedundantGridTable.encode (direction x j i)) tD tD := by
  have hx:=(VectorNormRadiusData.coordinate_length x i).trans (input_lengths j x).2
  have hn:n ≤ W:=by unfold W width;omega
  have hl:(RedundantGridTable.encode (x i)).length ≤ W:=hx.trans hn
  have hr:(RedundantGridTable.encode (upper x j)).length ≤ W:=upper_length j x
  have hlen:(RedundantGridTable.encode (x i)++RedundantGridTable.encode (upper x j)).length ≤ 2*W:=by
   simp only [List.length_append];omega
  have hf:=Nat.mul_le_mul_left CD (Nat.pow_le_pow_left (Nat.add_le_add_left hlen 1) 3)
  exact runs_mono (hD (x i) (upper x j)) hf hf
 obtain ⟨ticks,hrun,hclock⟩:=PaidVectorDirection.source_exec U D j x tU tU (fun _=>tD) (fun _=>tD) hu hd
 have hh:=hM (input j x) (directionOutput j x) ticks default hrun
 have hb:=source_budget_bound P j x
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidVectorDirection.program U D) ticks
  (TM2.init PaidVectorDirection.rawSlot (input j x).reverse) ≤ PaidVectorDirection.budget j x tU (fun _=>tD) at hclock
 have ho:=Nat.pow_le_pow_left (Nat.add_le_add_left (direction_output_length j x) 1) 2
 have hf:(1+(input j x).length)^2+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidVectorDirection.program U D) ticks
  (TM2.init PaidVectorDirection.rawSlot (input j x).reverse)+(1+(directionOutput j x).length)^2 ≤ sizeBudget P n j := by
  unfold sizeBudget
  dsimp only [n,tU,tD] at hclock ⊢
  omega
 exact runs_mono hh (Nat.mul_le_mul_left coef hf) (Nat.mul_le_mul_left coef hf)

/-- Value, range and sign certificates are attached to exactly the same
redundant words produced by the run, for every coordinate and arbitrary count. -/
theorem raw_certified :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (j : ℕ) (x : Vec),Runs M (input j x) (directionOutput j x)
  (coef*sizeBudget P (input j x).length j) (coef*sizeBudget P (input j x).length j) ∧
 ∀ i : Fin 3,
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (direction x j i)=
  RationalFrameCoordinates.scaled (values x) (RationalFrameCoordinates.radius (values x)) j i ∧
 |Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (direction x j i)| ≤ 1 ∧
 RedundantOrder.negative (direction x j i)=RedundantOrder.negative (x i) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_direction
 exact ⟨states,P,coef,M,hcoef,fun j x=>⟨hM j x,fun i=>⟨direction_value x j i,direction_abs_le_one x j i,direction_sign x j i⟩⟩⟩

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.VectorDirectionResources
