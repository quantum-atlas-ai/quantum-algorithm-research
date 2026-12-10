import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSchmidtSpinors
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMatrixFirstColumn
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.OriginalFrameResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionDivision
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Two actual original Schmidt spinors from rho, delta and the two original
vectors. The same fixed raw machine internally computes delta/2048, both full
frames and both first-column projections, and writes only the two spinors.
The wedge, phase pair and complete Schmidt matrix are separate obligations. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtSpinorResources
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational SchmidtSpinorData
structure Constants where
 divisionCoef : ℕ
 frame : OriginalFrameResources.Constants
 frameCoef : ℕ
 columnCoef : ℕ

def divisionTime (P : Constants) (n : ℕ) := P.divisionCoef*(1+2*frameInputWidth n)^3
def frameTime (P : Constants) (n : ℕ) :=
 P.frameCoef*OriginalFrameResources.sizeBudget P.frame (frameInputWidth n)
def columnTime (P : Constants) (n : ℕ) := P.columnCoef*(1+frameOutputWidth n)^2

def sourceSize (P : Constants) (n : ℕ) :=
 50500*(1+n)^2+2000*(1+frameInputWidth n)^2+100*(1+frameOutputWidth n)^2+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*frameInputWidth n) (divisionTime P n)+
 2*Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (frameInputWidth n) (frameTime P n)+
 2*Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (frameOutputWidth n) (columnTime P n)+2000

def sizeBudget (P : Constants) (n : ℕ) :=
 (1+n)^2+sourceSize P n+(1+2*frameOutputWidth n)^2

private theorem raw_budget_mono {m n t u : ℕ} (hm:m ≤ n) (ht:t ≤ u) :
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget m t ≤ Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n u := by
 unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

private theorem pack_budget_le (a b c : Bits) (W : ℕ)
 (h:a.length+b.length+c.length ≤ W) :
 PaidIndexedScoreInputPack.budget a b c [] ≤ 200*(1+W)^2 := by
 have hsum:1+a.length+b.length+c.length ≤ 1+W:=by omega
 unfold PaidIndexedScoreInputPack.budget PaidIndexedScoreInputPack.sizeBudget
 simp only [List.length_nil,Nat.add_zero]
 exact Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left hsum 2)

/-- Every parser, copy, literal, packing operation and all five complete
child simulations are charged on widths derived from the original input. -/
theorem source_budget_bound (P : Constants) (rho delta : Frac) (x y : Vec) :
 PaidSchmidtSpinors.budget rho delta x y (divisionTime P (input rho delta x y).length)
  (frameTime P (input rho delta x y).length) (columnTime P (input rho delta x y).length) ≤
 sourceSize P (input rho delta x y).length := by
 let n:=(input rho delta x y).length
 let F:=frameInputWidth n
 let B:=frameOutputWidth n
 change PaidSchmidtSpinors.budget rho delta x y (divisionTime P n) (frameTime P n) (columnTime P n) ≤ sourceSize P n
 obtain ⟨hr,hd,hx,hy⟩:=input_lengths rho delta x y
 have hn:n ≤ F:=by unfold F frameInputWidth;omega
 have he:(RedundantGridTable.encode (epsilon delta)).length ≤ F:=by
  have h:(RedundantGridTable.encode (epsilon delta)).length ≤ 8*n+108:=epsilon_length rho delta x y
  unfold F frameInputWidth
  omega
 have hlit:(RedundantGridTable.encode (ofNat 2048)).length ≤ F:=by
  have hl:(RedundantGridTable.encode (ofNat 2048)).length=30:=by decide
  unfold F frameInputWidth
  omega
 have hxPack:PaidIndexedScoreInputPack.budget (RedundantGridTable.encode (x 0))
  (RedundantGridTable.encode (x 1)) (RedundantGridTable.encode (x 2)) [] ≤ 200*(1+n)^2:=by
  apply pack_budget_le
  simpa only [VectorNormRadiusData.encode,List.length_append,Nat.add_assoc] using hx
 have hyPack:PaidIndexedScoreInputPack.budget (RedundantGridTable.encode (y 0))
  (RedundantGridTable.encode (y 1)) (RedundantGridTable.encode (y 2)) [] ≤ 200*(1+n)^2:=by
  apply pack_budget_le
  simpa only [VectorNormRadiusData.encode,List.length_append,Nat.add_assoc] using hy
 have hrCopy:PaidWordCopy.budget (RedundantGridTable.encode rho) ≤ 100*(1+n)^2:=
  (PaidWordCopy.budget_bound _).trans (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (Nat.add_le_add_left hr 1) 2))
 have heCopy:PaidWordCopy.budget (RedundantGridTable.encode (epsilon delta)) ≤ 100*(1+F)^2:=
  (PaidWordCopy.budget_bound _).trans (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (Nat.add_le_add_left he 1) 2))
 have hBinary:=PaidBinaryMachineCall.budget_bound (time:=divisionTime P n) (hd.trans hn) hlit
 have hFx:(frameInput rho delta x).length ≤ F:=frameInput_length_x rho delta x y
 have hFy:(frameInput rho delta y).length ≤ F:=frameInput_length_y rho delta x y
 have hPackX:PaidIndexedScoreInputPack.budget (RedundantGridTable.encode rho)
  (RedundantGridTable.encode (epsilon delta)) (VectorNormRadiusData.encode x) [] ≤ 200*(1+F)^2:=by
  apply pack_budget_le
  simpa only [frameInput,OriginalFrameData.input,GaussianCodec.encode,List.length_append] using hFx
 have hPackY:PaidIndexedScoreInputPack.budget (RedundantGridTable.encode rho)
  (RedundantGridTable.encode (epsilon delta)) (VectorNormRadiusData.encode y) [] ≤ 200*(1+F)^2:=by
  apply pack_budget_le
  simpa only [frameInput,OriginalFrameData.input,GaussianCodec.encode,List.length_append] using hFy
 have hCallFx:Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (frameInput rho delta x).length (frameTime P n) ≤
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget F (frameTime P n):=raw_budget_mono hFx (le_refl (frameTime P n))
 have hCallFy:Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (frameInput rho delta y).length (frameTime P n) ≤
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget F (frameTime P n):=raw_budget_mono hFy (le_refl (frameTime P n))
 have hCallCx:Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (frameWord rho delta x).length (columnTime P n) ≤
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget B (columnTime P n):=raw_budget_mono (frameWord_length_x rho delta x y) (le_refl (columnTime P n))
 have hCallCy:Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (frameWord rho delta y).length (columnTime P n) ≤
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget B (columnTime P n):=raw_budget_mono (frameWord_length_y rho delta x y) (le_refl (columnTime P n))
 have hHand:PaidFractionMultiplicationAdditionHandoff.handoffBudget
  (columnWord (frameMatrix rho delta x)).reverse (columnWord (frameMatrix rho delta y)).reverse ≤
  100*(1+B)^2:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths
  (columnWord (frameMatrix rho delta x)).reverse (columnWord (frameMatrix rho delta y)).reverse
  (by simpa only [List.length_reverse] using column_length_x rho delta x y)
  (by simpa only [List.length_reverse] using column_length_y rho delta x y)
 have hFront:PaidMatrixPrefixInput.budget (carrier rho delta x y) []=50000*(1+n)^2:=by
  simp only [PaidMatrixPrefixInput.budget,PaidMatrixPrefixInput.input,List.append_nil]
  rfl
 unfold PaidSchmidtSpinors.budget
 rw [hFront]
 change _ ≤ 50500*(1+n)^2+2000*(1+F)^2+100*(1+B)^2+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*F) (divisionTime P n)+
  2*Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget F (frameTime P n)+2*Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget B (columnTime P n)+2000
 omega

theorem sizeBudget_mono (P : Constants) {m n : ℕ} (h:m ≤ n) :
 sizeBudget P m ≤ sizeBudget P n := by
 have hf:=frameInputWidth_mono h
 have hb:=frameOutputWidth_mono h
 have ht:=OriginalFrameResources.sizeBudget_mono P.frame hf
 unfold sizeBudget sourceSize divisionTime frameTime columnTime Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

/-- The full division, two frames and two first-column producers are fixed
before all eight original input fractions. Child runs are chosen internally. -/
theorem raw_spinors :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (rho delta : Frac) (x y : Vec),Runs M (input rho delta x y) (output rho delta x y)
  (coef*sizeBudget P (input rho delta x y).length)
  (coef*sizeBudget P (input rho delta x y).length) := by
 obtain ⟨qD,CD,D,hCD,hD⟩:=PaidRedundantFractionDivision.raw_division
 obtain ⟨qF,PF,CF,F,hCF,hF⟩:=OriginalFrameResources.raw_data
 obtain ⟨qC,CC,C,hCC,hC⟩:=PaidMatrixFirstColumn.raw_column
 let P:Constants:=⟨CD,PF,CF,CC⟩
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (PaidSchmidtSpinors.program D F C)
  PaidSchmidtSpinors.rawSlot PaidSchmidtSpinors.outputSlot
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro rho delta x y
 let n:=(input rho delta x y).length
 let tD:=divisionTime P n
 let tF:=frameTime P n
 let tC:=columnTime P n
 have hDivInput:(RedundantGridTable.encode delta++RedundantGridTable.encode (ofNat 2048)).length ≤
  2*frameInputWidth n:=by
  have hd:(RedundantGridTable.encode delta).length ≤ n:=delta_length rho delta x y
  have hc:(RedundantGridTable.encode (ofNat 2048)).length=30:=by decide
  unfold frameInputWidth
  simp only [List.length_append]
  omega
 have hdFee:=Nat.mul_le_mul_left CD (Nat.pow_le_pow_left (Nat.add_le_add_left hDivInput 1) 3)
 have hd:Runs D (RedundantGridTable.encode delta++RedundantGridTable.encode (ofNat 2048))
  (RedundantGridTable.encode (epsilon delta)) tD tD:=runs_mono (hD delta (ofNat 2048)) hdFee hdFee
 have hfxFee:=Nat.mul_le_mul_left CF (OriginalFrameResources.sizeBudget_mono PF (frameInput_length_x rho delta x y))
 have hfyFee:=Nat.mul_le_mul_left CF (OriginalFrameResources.sizeBudget_mono PF (frameInput_length_y rho delta x y))
 have hfx:Runs F (frameInput rho delta x) (frameWord rho delta x) tF tF:=
  runs_mono (hF rho (epsilon delta) x) hfxFee hfxFee
 have hfy:Runs F (frameInput rho delta y) (frameWord rho delta y) tF tF:=
  runs_mono (hF rho (epsilon delta) y) hfyFee hfyFee
 have hxMat:(MatrixCodec.encode (frameMatrix rho delta x)).length ≤ frameOutputWidth n:=by
  rw [←frameWord_eq_encode]
  exact frameWord_length_x rho delta x y
 have hyMat:(MatrixCodec.encode (frameMatrix rho delta y)).length ≤ frameOutputWidth n:=by
  rw [←frameWord_eq_encode]
  exact frameWord_length_y rho delta x y
 have hcxFee:=Nat.mul_le_mul_left CC (Nat.pow_le_pow_left (Nat.add_le_add_left hxMat 1) 2)
 have hcyFee:=Nat.mul_le_mul_left CC (Nat.pow_le_pow_left (Nat.add_le_add_left hyMat 1) 2)
 have hcx:Runs C (frameWord rho delta x) (columnWord (frameMatrix rho delta x)) tC tC:=by
  rw [frameWord_eq_encode]
  exact runs_mono (hC (frameMatrix rho delta x)) hcxFee hcxFee
 have hcy:Runs C (frameWord rho delta y) (columnWord (frameMatrix rho delta y)) tC tC:=by
  rw [frameWord_eq_encode]
  exact runs_mono (hC (frameMatrix rho delta y)) hcyFee hcyFee
 obtain ⟨ticks,hrun,hclock⟩:=PaidSchmidtSpinors.source_exec D F C rho delta x y
  tD tD tF tF tC tC hd hfx hfy hcx hcy
 have hh:=hM (input rho delta x y) (output rho delta x y) ticks default hrun
 have hb:=source_budget_bound P rho delta x y
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidSchmidtSpinors.program D F C) ticks
  (TM2.init PaidSchmidtSpinors.rawSlot (input rho delta x y).reverse) ≤
  PaidSchmidtSpinors.budget rho delta x y tD tF tC at hclock
 have ho:=Nat.pow_le_pow_left (Nat.add_le_add_left (output_length rho delta x y) 1) 2
 have hfRaw:(1+(input rho delta x y).length)^2+
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidSchmidtSpinors.program D F C) ticks
   (TM2.init PaidSchmidtSpinors.rawSlot (input rho delta x y).reverse)+
  (1+(output rho delta x y).length)^2 ≤ sizeBudget P n:=by
  unfold sizeBudget
  dsimp only [n,tD,tF,tC] at hclock ⊢
  change (1+(output rho delta x y).length)^2 ≤ (1+2*frameOutputWidth (input rho delta x y).length)^2 at ho
  omega
 exact runs_mono hh (Nat.mul_le_mul_left coef hfRaw) (Nat.mul_le_mul_left coef hfRaw)

/-- Original spinor identities and their original conditional precision hold
for the exact two columns produced by the same original-input machine. -/
theorem raw_certified :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (rho delta : Frac) (x y : Vec),Runs M (input rho delta x y) (output rho delta x y)
  (coef*sizeBudget P (input rho delta x y).length) (coef*sizeBudget P (input rho delta x y).length) ∧
 (∀ (z : Vec), z=x ∨ z=y → ∀ (i : Fin 2),
  RedundantCayley.values (spinor rho delta z i)=RationalSchmidtCoordinates.spinorData
   (VectorNormRadiusData.values z) (value rho) (value delta/2048) i) ∧
 (0<value rho → 0<value delta →
  value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x) →
  value rho^2/4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y) →
  ∀ (z : Vec), z=x ∨ z=y → ∀ (i : Fin 2),
   ‖gaussianRatComplex (RedundantCayley.values (spinor rho delta z i))-
    cartesianSpinor (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values z)) i‖ ≤
    (value delta:ℝ)/1024) := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_spinors
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro rho delta x y
 refine ⟨hM rho delta x y,fun z _ i=>spinor_value rho delta z i,?_⟩
 intro hr hd hx hy z hz i
 rcases hz with hz | hz
 · simpa only [hz] using spinor_error rho delta x i hr hd hx
 · simpa only [hz] using spinor_error rho delta y i hr hd hy

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtSpinorResources
