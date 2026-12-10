import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFrameMatrix
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FrameQuotientBounds
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantSign
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionDivision
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidResidualCompiler
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Actual clean matrix production from the original count and chart vector.
The chart, sign and division machines are selected internally. Actual assembly
retains its honest residue; the residual compiler copies the result and drains
all original banks. Every nested simulation and the cleanup square are paid. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.FrameMatrixResources
open VectorNormRadiusData (Vec)
open FrameMatrixData
abbrev Constants := FrameQuotientBounds.Constants

def sourceSize (P : Constants) (n j : ℕ) := FrameQuotientBounds.sourceSize P n j+
 PaidFrameMatrixAssembly.sizeBudget (partBound n j)+1
def sizeBudget (P : Constants) (n j : ℕ) :=
 (1+n)^2+sourceSize P n j+40*(1+width n j)^2+
 Fintype.card PaidFrameMatrix.Slot*((n+sourceSize P n j)^2+3*(n+sourceSize P n j)+3)+2+
 (1+width n j)^2

theorem source_budget_bound (P : Constants) (j : ℕ) (y : Vec) :
 PaidFrameMatrix.budget j y
  (PaidFrameQuotients.budget j y (FrameQuotientBounds.chartTime P (input j y).length j)
   (FrameQuotientBounds.signTime P (input j y).length j)
   (fun _=>FrameQuotientBounds.divisionTime P (input j y).length j)) ≤ sourceSize P (input j y).length j := by
 have hq:=FrameQuotientBounds.source_budget_bound P j y
 have ha:=PaidFrameMatrixAssembly.budget_bound
  (quotient_bound j y 0) (quotient_bound j y 1) (quotient_bound j y 2) (south y)
 change PaidFrameMatrixAssembly.budget (r0 j y) (r1 j y) (major j y) (south y) ≤
  PaidFrameMatrixAssembly.sizeBudget (partBound (input j y).length j) at ha
 unfold PaidFrameMatrix.budget sourceSize
 omega

theorem raw_budget_bound (P : Constants) (j : ℕ) (y : Vec) (B : ℕ)
 (hB:B ≤ sourceSize P (input j y).length j) :
 PaidResidualCompiler.rawBudget (K:=PaidFrameMatrix.Slot) (input j y) (FrameMatrixData.encode j y) B ≤
  sizeBudget P (input j y).length j := by
 have ho:=FrameMatrixData.encode_length j y
 unfold PaidResidualCompiler.rawBudget PaidResidualCompiler.sourceBudget sizeBudget
 simp only [Nat.add_assoc]
 gcongr

/-- One fixed machine precedes all runtime counts and original chart vectors.
The three arithmetic implementations and actual whole-program cleanup are
internal, with no prepared quotient, branch, parts or run supplied. -/
theorem raw_frame :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (j : ℕ) (y : Vec),Runs M (input j y) (FrameMatrixData.encode j y)
  (coef*sizeBudget P (input j y).length j) (coef*sizeBudget P (input j y).length j) := by
 obtain ⟨qC,PC,CC,C,hCC,hC⟩:=ChartUpperResources.raw_upper
 obtain ⟨qS,CS,S,hCS,hS⟩:=PaidRedundantSign.raw_negative
 obtain ⟨qV,CV,V,hCV,hV⟩:=PaidRedundantFractionDivision.raw_division
 let P:Constants:=⟨PC,CC,CS,CV⟩
 obtain ⟨states,M,coef,hcoef,hM⟩:=PaidResidualCompiler.raw_residual_compiler
  (PaidFrameMatrix.program C S V) PaidFrameMatrix.rawSlot PaidFrameMatrix.outputSlot
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro j y
 let n:=(input j y).length
 let W:=width n j
 let tC:=FrameQuotientBounds.chartTime P n j
 let tS:=FrameQuotientBounds.signTime P n j
 let tV:=FrameQuotientBounds.divisionTime P n j
 have hc:Runs C (input j y) (RedundantGridTable.encode (D j y)) tC tC:=hC j y
 have hy:(RedundantGridTable.encode (y 2)).length ≤ W:=by
  have h:=((VectorNormRadiusData.coordinate_length y 2).trans (input_lengths j y).2)
  have hn:n ≤ W:=by unfold W width DirectionChartData.width;omega
  exact h.trans hn
 have hs0:Runs S (RedundantGridTable.encode (y 2)) [south y]
  (CS*(1+(RedundantGridTable.encode (y 2)).length)^2)
  (CS*(1+(RedundantGridTable.encode (y 2)).length)^2):=by
  simpa only [south,RedundantGridTable.encode,PaidRedundantSign.input,List.append_assoc,
   RedundantOrder.negative_spec,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value] using
   hS (y 2).num.1 (y 2).num.2 (y 2).den.1 (y 2).den.2
 have hsfee:CS*(1+(RedundantGridTable.encode (y 2)).length)^2 ≤ tS:=
  Nat.mul_le_mul_left CS (Nat.pow_le_pow_left (Nat.add_le_add_left hy 1) 2)
 have hs:Runs S (RedundantGridTable.encode (y 2)) [south y] tS tS:=runs_mono hs0 hsfee hsfee
 have hv:∀i,Runs V (RedundantGridTable.encode (divisionLeft j y i)++RedundantGridTable.encode (divisionRight j y i))
  (RedundantGridTable.encode (quotient j y i)) tV tV:=by
  intro i
  have h:=hV (divisionLeft j y i) (divisionRight j y i)
  have hlen:(RedundantGridTable.encode (divisionLeft j y i)++RedundantGridTable.encode (divisionRight j y i)).length ≤ W:=
   division_input_length j y i
  have hl:(RedundantGridTable.encode (divisionLeft j y i)++RedundantGridTable.encode (divisionRight j y i)).length ≤ 2*W:=by omega
  have hf:CV*(1+(RedundantGridTable.encode (divisionLeft j y i)++RedundantGridTable.encode (divisionRight j y i)).length)^3 ≤ tV:=
   Nat.mul_le_mul_left CV (Nat.pow_le_pow_left (Nat.add_le_add_left hl 1) 3)
  rw [quotient_eq_div]
  exact runs_mono h hf hf
 have hq:=PaidFrameQuotients.source_exec C S V j y tC tC tS tS (fun _=>tV) (fun _=>tV) hc hs hv
 have he:=PaidFrameMatrix.source_exec C S V j y _ hq
 have hr:=hM (input j y) (FrameMatrixData.encode j y) _ default (PaidFrameMatrix.finalState j y) he (PaidFrameMatrix.output j y)
 have hb:=raw_budget_bound P j y _ (source_budget_bound P j y)
 exact runs_mono hr (Nat.mul_le_mul_left coef hb) (Nat.mul_le_mul_left coef hb)

theorem sourceSize_mono (P : Constants) {m n i j : ℕ} (hm:m ≤ n) (hi:i ≤ j) :
 sourceSize P m i ≤ sourceSize P n j := by
 unfold sourceSize
 exact Nat.add_le_add_right (Nat.add_le_add (FrameQuotientBounds.sourceSize_mono P hm hi)
  (PaidFrameMatrixAssembly.sizeBudget_mono (partBound_mono hm hi))) 1

theorem sizeBudget_mono (P : Constants) {m n i j : ℕ} (hm:m ≤ n) (hi:i ≤ j) :
 sizeBudget P m i ≤ sizeBudget P n j := by
 have hs:=sourceSize_mono P hm hi
 have hw:=FrameMatrixData.width_mono hm hi
 unfold sizeBudget
 gcongr
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.FrameMatrixResources
