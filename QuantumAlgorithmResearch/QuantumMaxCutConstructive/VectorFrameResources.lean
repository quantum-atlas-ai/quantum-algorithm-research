import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FrameMatrixResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.VectorDirectionResources
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! The original count/vector produces the original executed frame matrix.
The actual direction output is consumed by the actual frame machine; both
implementations and all coefficients precede the runtime input. Matrix fields
remain redundant, with their exact original interpreted frame values. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.VectorFrameResources
open VectorNormRadiusData (Vec values)
structure Constants where
 direction : VectorDirectionResources.Constants
 frame : FrameMatrixResources.Constants

def input (j : ℕ) (x : Vec) := DirectionChartData.input j x
def output (j : ℕ) (x : Vec) := FrameMatrixData.encode j (DirectionChartData.direction x j)
def directionSize (P : Constants) (n j : ℕ) := VectorDirectionResources.sizeBudget P.direction n j
def frameSize (P : Constants) (n j : ℕ) := FrameMatrixResources.sizeBudget P.frame (DirectionChartData.width n j) j
def sizeBudget (P : Constants) (n j : ℕ) := directionSize P n j+frameSize P n j+1

theorem output_entries (j : ℕ) (x : Vec) : output j x=
 GaussianCodec.encode (FrameMatrixData.matrixOfParts (FrameMatrixData.frameParts j (DirectionChartData.direction x j)) 0 0)++
 GaussianCodec.encode (FrameMatrixData.matrixOfParts (FrameMatrixData.frameParts j (DirectionChartData.direction x j)) 0 1)++
 GaussianCodec.encode (FrameMatrixData.matrixOfParts (FrameMatrixData.frameParts j (DirectionChartData.direction x j)) 1 0)++
 GaussianCodec.encode (FrameMatrixData.matrixOfParts (FrameMatrixData.frameParts j (DirectionChartData.direction x j)) 1 1) :=
 FrameMatrixData.encode_eq_entries j _

/-- Fixed actual machines before all original counts and vectors. The
intermediate direction has its true produced length; no chart answer,
quotient, branch, matrix parts or child execution is an input. -/
theorem raw_frame :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (j : ℕ) (x : Vec),Runs M (input j x) (output j x)
  (coef*sizeBudget P (input j x).length j) (coef*sizeBudget P (input j x).length j) := by
 obtain ⟨qD,PD,CD,D,hCD,hD⟩:=VectorDirectionResources.raw_direction
 obtain ⟨qF,PF,CF,F,hCF,hF⟩:=FrameMatrixResources.raw_frame
 let P:Constants:=⟨PD,PF⟩
 let coef:=CD+CF+1
 refine ⟨(qD+1)+qF,P,coef,@composeMachine qD qF D F,by dsimp [coef];omega,?_⟩
 intro j x
 let n:=(input j x).length
 let U:=directionSize P n j
 let V:=frameSize P n j
 let B:=sizeBudget P n j
 have hd:Runs D (input j x) (DirectionChartData.directionOutput j x) (CD*U) (CD*U):=hD j x
 have hl:(FrameMatrixData.input j (DirectionChartData.direction x j)).length ≤ DirectionChartData.width n j:=
  DirectionChartData.direction_output_length j x
 have hf:=hF j (DirectionChartData.direction x j)
 have hfee:=Nat.mul_le_mul_left CF (FrameMatrixResources.sizeBudget_mono PF (i:=j) (j:=j) hl le_rfl)
 have hframe:Runs F (DirectionChartData.directionOutput j x) (output j x) (CF*V) (CF*V):=runs_mono hf hfee hfee
 have hu:U ≤ B:=by dsimp [B,sizeBudget];omega
 have hv:V ≤ B:=by dsimp [B,sizeBudget];omega
 have hb:1 ≤ B:=by dsimp [B,sizeBudget];omega
 have ht:CD*U+CF*V+1 ≤ coef*B:=by
  calc
   _ ≤ CD*B+CF*B+B:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CD hu) (Nat.mul_le_mul_left CF hv)) hb
   _=coef*B:=by dsimp [coef];ring
 have hsd:CD*U ≤ coef*B:=by omega
 have hsf:CF*V ≤ coef*B:=by omega
 exact compose_runs D F _ _ _ _ _ _ _ _ _ hd hframe ht hsd hsf

/-- The same 32 natural fields written by the actual machine interpret to all
four entries of the original executed rational frame, at every runtime count.
Selecting and physically computing the original fuel remains a later caller. -/
theorem raw_certified :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (j : ℕ) (x : Vec),Runs M (input j x) (output j x)
  (coef*sizeBudget P (input j x).length j) (coef*sizeBudget P (input j x).length j) ∧
 ∀u v:Fin 2,RedundantCayley.values
  (FrameMatrixData.matrixOfParts (FrameMatrixData.frameParts j (DirectionChartData.direction x j)) u v)=
  RationalFrameCoordinates.frameData (values x) (RationalFrameCoordinates.radius (values x)) j u v := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_frame
 exact ⟨states,P,coef,M,hcoef,fun j x=>⟨hM j x,FrameMatrixData.valueMatrix j x⟩⟩

theorem sizeBudget_mono (P : Constants) {m n i j : ℕ} (hm:m ≤ n) (hi:i ≤ j) :
 sizeBudget P m i ≤ sizeBudget P n j := by
 have hd:directionSize P m i ≤ directionSize P n j:=VectorDirectionResources.sizeBudget_mono P.direction hm hi
 have hf:frameSize P m i ≤ frameSize P n j:=FrameMatrixResources.sizeBudget_mono P.frame (DirectionChartData.width_mono hm hi) hi
 unfold sizeBudget
 omega
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.VectorFrameResources
