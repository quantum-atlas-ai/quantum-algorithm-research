import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidOriginalFrame
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidGaussianSecond
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.VectorNormRadiusResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FuelResources
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Papers.OverlapGapGoh26.MainResults.RawNoGo
open Qatlib.Papers.OverlapGapGoh26.MainResults.RawNoGo
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! The original rational frame caller, from rho/delta and the original vector.
The actual preparation preserves the vector, produces the original radius and
fuel, and physically builds the frame input. Ordinary raw composition with the
actual frame avoids an extra simulation square for the complete frame child. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.OriginalFrameResources
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational OriginalFrameData
structure PreparationConstants where
 normRadius : VectorNormRadiusResources.Constants
 normCoefficient : ℕ
 secondCoefficient : ℕ
 fuel : FuelResources.Constants
 fuelCoefficient : ℕ
structure Constants where
 preparation : PreparationConstants
 frame : VectorFrameResources.Constants

def normTime (P : PreparationConstants) (n : ℕ) :=
 P.normCoefficient*VectorNormRadiusResources.sizeBudget P.normRadius n
def secondTime (P : PreparationConstants) (n : ℕ) := P.secondCoefficient*(1+2*width n)^2
def fuelTime (P : PreparationConstants) (n : ℕ) :=
 P.fuelCoefficient*FuelResources.sizeBudget P.fuel (2*width n)
def sourceSize (P : PreparationConstants) (n : ℕ) :=
 10120*(1+n)^2+2000*(1+width n)^2+100*(1+frameWidth n)^2+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (normTime P n)+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*width n) (secondTime P n)+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*width n) (fuelTime P n)+100

def preparationSize (P : PreparationConstants) (n : ℕ) :=
 (1+n)^2+sourceSize P n+(1+frameWidth n)^2
def sizeBudget (P : Constants) (n : ℕ) := preparationSize P.preparation n+
 VectorFrameResources.sizeBudget P.frame (frameWidth n) (fuelBound n)+1

private theorem raw_budget_mono {m n t u : ℕ} (hm:m ≤ n) (ht:t ≤ u) :
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget m t ≤ Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n u := by
 unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

private theorem pack_budget_bound (a b c : Bits) (W : ℕ)
 (ha:a.length ≤ W) (hb:b.length ≤ W) (hc:c.length ≤ W) :
 PaidIndexedScoreInputPack.budget a b c [] ≤ 1800*(1+W)^2 := by
 have h:1+a.length+b.length+c.length ≤ 3*(1+W):=by omega
 have h2:=Nat.pow_le_pow_left h 2
 unfold PaidIndexedScoreInputPack.budget PaidIndexedScoreInputPack.sizeBudget
 simp only [List.length_nil,Nat.add_zero]
 nlinarith only [h2]

/-- This is a bound on the actual preparation source, including both physical
orientations of the vector and the final real count/vector handoff. -/
theorem source_budget_bound (P : PreparationConstants) (rho delta : Frac) (x : Vec) :
 PaidOriginalFrame.budget rho delta x (normTime P (input rho delta x).length)
  (secondTime P (input rho delta x).length) (fuelTime P (input rho delta x).length) ≤
 sourceSize P (input rho delta x).length := by
 let n:=(input rho delta x).length
 let W:=width n
 let F:=frameWidth n
 obtain ⟨hr,hd,hx⟩:=input_lengths rho delta x
 have hn:n ≤ W:=by unfold W width VectorNormRadiusData.width;omega
 have hfw:n ≤ F:=by unfold F frameWidth;omega
 have hrW:=hr.trans hn
 have hdW:=hd.trans hn
 have hR:(RedundantGridTable.encode (radiusFrac x)).length ≤ W:=radius_length rho delta x
 have hNR:(VectorNormRadiusData.output x).length ≤ 2*W:=normRadius_length rho delta x
 have hFuel:(fuelInput rho delta x).length ≤ 2*W:=fuelInput_length rho delta x
 have hc:(natBits (count rho delta x)).length ≤ F:=by
  have h:=count_length rho delta x
  change (natBits (count rho delta x)).length ≤ 2*fuelBound n+1 at h
  unfold F frameWidth
  omega
 have hCopy:PaidWordCopy.budget (VectorNormRadiusData.encode x) ≤ 100*(1+n)^2:=
  (PaidWordCopy.budget_bound _).trans (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (Nat.add_le_add_left hx 1) 2))
 have hTransfer:20*(1+(VectorNormRadiusData.encode x).length)^2 ≤ 20*(1+n)^2:=
  Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left (Nat.add_le_add_left hx 1) 2)
 have hN:Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (VectorNormRadiusData.encode x).length (normTime P n) ≤
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (normTime P n):=raw_budget_mono hx (le_refl (normTime P n))
 have hS:=raw_budget_mono hNR (le_refl (secondTime P n))
 have hU:=raw_budget_mono hFuel (le_refl (fuelTime P n))
 have hPack:=pack_budget_bound (RedundantGridTable.encode rho)
  (RedundantGridTable.encode (radiusFrac x)) (RedundantGridTable.encode delta) W hrW hR hdW
 have hHand:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths
  (natBits (count rho delta x)).reverse (VectorNormRadiusData.encode x).reverse
  (by simpa only [List.length_reverse] using hc)
  (by simpa only [List.length_reverse] using hx.trans hfw)
 unfold PaidOriginalFrame.budget sourceSize
 change 10000*(1+n)^2+20*(1+(VectorNormRadiusData.encode x).length)^2+
  PaidWordCopy.budget (VectorNormRadiusData.encode x)+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (VectorNormRadiusData.encode x).length (normTime P n)+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (VectorNormRadiusData.output x).length (secondTime P n)+
  PaidIndexedScoreInputPack.budget (RedundantGridTable.encode rho)
   (RedundantGridTable.encode (radiusFrac x)) (RedundantGridTable.encode delta) []+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (fuelInput rho delta x).length (fuelTime P n)+
  PaidFractionMultiplicationAdditionHandoff.handoffBudget (natBits (count rho delta x)).reverse
   (VectorNormRadiusData.encode x).reverse+1 ≤
  10120*(1+n)^2+2000*(1+W)^2+100*(1+F)^2+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (normTime P n)+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*W) (secondTime P n)+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*W) (fuelTime P n)+100
 omega

theorem preparationSize_mono (P : PreparationConstants) {m n : ℕ} (h:m ≤ n) :
 preparationSize P m ≤ preparationSize P n := by
 have hw:=width_mono h
 have hf:=frameWidth_mono h
 have hn:=VectorNormRadiusResources.sizeBudget_mono P.normRadius h
 have hu:=FuelResources.sizeBudget_mono P.fuel (Nat.mul_le_mul_left 2 hw)
 unfold preparationSize sourceSize normTime secondTime fuelTime Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

/-- All three actual children and the compiler are selected before rho,
delta or x. The output is the real prepared count/vector word, alone. -/
theorem raw_prepare :
 ∃ (states : ℕ) (P : PreparationConstants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (rho delta : Frac) (x : Vec),Runs M (input rho delta x) (frameInput rho delta x)
  (coef*preparationSize P (input rho delta x).length)
  (coef*preparationSize P (input rho delta x).length) := by
 obtain ⟨qN,PN,CN,N,hCN,hN⟩:=VectorNormRadiusResources.raw_output
 obtain ⟨qS,CS,S,hCS,hS⟩:=PaidGaussianSecond.raw_second
 obtain ⟨qU,PU,CU,U,hCU,hU⟩:=FuelResources.raw_fuel
 let P:PreparationConstants:=⟨PN,CN,CS,PU,CU⟩
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (PaidOriginalFrame.program N S U)
  PaidOriginalFrame.rawSlot PaidOriginalFrame.outputSlot
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro rho delta x
 let n:=(input rho delta x).length
 let tN:=normTime P n
 let tS:=secondTime P n
 let tU:=fuelTime P n
 have hNN:=Nat.mul_le_mul_left CN (VectorNormRadiusResources.sizeBudget_mono PN (input_lengths rho delta x).2.2)
 have hNR:Runs N (VectorNormRadiusData.encode x) (VectorNormRadiusData.output x) tN tN:=
  runs_mono (hN x) hNN hNN
 have hSS:=Nat.mul_le_mul_left CS (Nat.pow_le_pow_left
  (Nat.add_le_add_left (normRadius_length rho delta x) 1) 2)
 have hSecond:Runs S (VectorNormRadiusData.output x) (RedundantGridTable.encode (radiusFrac x)) tS tS:=
  runs_mono (hS (VectorNormRadiusData.norm x) (radiusFrac x)) hSS hSS
 have hUU:=Nat.mul_le_mul_left CU (FuelResources.sizeBudget_mono PU (fuelInput_length rho delta x))
 have hFuel:Runs U (fuelInput rho delta x) (natBits (count rho delta x)) tU tU:=
  runs_mono (hU (fuelTriplet rho delta x)) hUU hUU
 obtain ⟨ticks,hrun,hclock⟩:=PaidOriginalFrame.source_exec N S U rho delta x tN tN tS tS tU tU hNR hSecond hFuel
 have hh:=hM (input rho delta x) (frameInput rho delta x) ticks default hrun
 have hb:=source_budget_bound P rho delta x
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidOriginalFrame.program N S U) ticks
  (TM2.init PaidOriginalFrame.rawSlot (input rho delta x).reverse) ≤ PaidOriginalFrame.budget rho delta x tN tS tU at hclock
 have ho:=Nat.pow_le_pow_left (Nat.add_le_add_left (frameInput_length rho delta x) 1) 2
 have hf:(1+(input rho delta x).length)^2+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidOriginalFrame.program N S U) ticks
  (TM2.init PaidOriginalFrame.rawSlot (input rho delta x).reverse)+(1+(frameInput rho delta x).length)^2 ≤ preparationSize P n:=by
  unfold preparationSize
  dsimp only [n,tN,tS,tU] at hclock ⊢
  omega
 exact runs_mono hh (Nat.mul_le_mul_left coef hf) (Nat.mul_le_mul_left coef hf)

/-- A single machine from the original five fractions computes the original
frame data. Neither its radius nor fuel nor a child run is an input. -/
theorem raw_data :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (rho delta : Frac) (x : Vec),Runs M (input rho delta x) (output rho delta x)
  (coef*sizeBudget P (input rho delta x).length)
  (coef*sizeBudget P (input rho delta x).length) := by
 obtain ⟨qI,PI,CI,I,hCI,hI⟩:=raw_prepare
 obtain ⟨qF,PF,CF,F,hCF,hF⟩:=VectorFrameResources.raw_frame
 let P:Constants:=⟨PI,PF⟩
 let coef:=CI+CF+1
 refine ⟨(qI+1)+qF,P,coef,@composeMachine qI qF I F,by dsimp only [coef];omega,?_⟩
 intro rho delta x
 let n:=(input rho delta x).length
 let U:=preparationSize PI n
 let V:=VectorFrameResources.sizeBudget PF (frameWidth n) (fuelBound n)
 let B:=sizeBudget P n
 have hi:Runs I (input rho delta x) (frameInput rho delta x) (CI*U) (CI*U):=hI rho delta x
 have hfFee:=Nat.mul_le_mul_left CF (VectorFrameResources.sizeBudget_mono PF
  (frameInput_length rho delta x) (count_bound rho delta x))
 have hf:Runs F (frameInput rho delta x) (output rho delta x) (CF*V) (CF*V):=
  runs_mono (hF (count rho delta x) x) hfFee hfFee
 have hB:B=U+V+1:=rfl
 have hu:U ≤ B:=by omega
 have hv:V ≤ B:=by omega
 have hb:1 ≤ B:=by omega
 have ht:CI*U+CF*V+1 ≤ coef*B:=by
  calc
   _ ≤ CI*B+CF*B+B:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CI hu) (Nat.mul_le_mul_left CF hv)) hb
   _=coef*B:=by dsimp only [coef];ring
 have hsI:CI*U ≤ coef*B:=by omega
 have hsF:CF*V ≤ coef*B:=by omega
 exact compose_runs I F _ _ _ _ _ _ _ _ _ hi hf ht hsI hsF

/-- Correctness and the original conditional precision concern the exact
same output as the actual original-input machine. -/
theorem raw_certified :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (rho delta : Frac) (x : Vec),Runs M (input rho delta x) (output rho delta x)
  (coef*sizeBudget P (input rho delta x).length) (coef*sizeBudget P (input rho delta x).length) ∧
 matrixValues rho delta x=RationalFrameCoordinates.data (VectorNormRadiusData.values x) (value rho) (value delta) ∧
 (0<value rho→0<value delta→value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x)→
  PellRationalSelection.Approximates (matrixValues rho delta x)
   (spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))) (value delta:ℝ)) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_data
 exact ⟨states,P,coef,M,hcoef,fun rho delta x=>⟨hM rho delta x,valuesMatrix_eq_data rho delta x,accuracy rho delta x⟩⟩

theorem sizeBudget_mono (P : Constants) {m n : ℕ} (h:m ≤ n) : sizeBudget P m ≤ sizeBudget P n :=
 Nat.add_le_add_right (Nat.add_le_add (preparationSize_mono P.preparation h)
  (VectorFrameResources.sizeBudget_mono P.frame (frameWidth_mono h) (fuelBound_mono h))) 1
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.OriginalFrameResources
