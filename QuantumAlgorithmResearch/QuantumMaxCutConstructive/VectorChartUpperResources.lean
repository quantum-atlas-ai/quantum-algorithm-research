import QuantumAlgorithmResearch.QuantumMaxCutConstructive.VectorDirectionResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ChartUpperResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! A complete original-input chart-upper machine. The actual direction
machine writes the retained count followed by three real quotients; this is
exactly the input consumed by the actual chart machine. Both fixed machines
are chosen internally, and every nested invocation remains in the allowance. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.VectorChartUpperResources
open VectorNormRadiusData DirectionChartData
structure Constants where
 direction : VectorDirectionResources.Constants
 chart : ChartUpperResources.Constants

def input (j : ℕ) (x : Vec) := DirectionChartData.input j x
def endpoint (x : Vec) (j : ℕ) := chartEndpoint (direction x j) j
def output (j : ℕ) (x : Vec) := RedundantGridTable.encode (endpoint x j)
def directionSize (P : Constants) (n j : ℕ) := VectorDirectionResources.sizeBudget P.direction n j
def chartSize (P : Constants) (n j : ℕ) := ChartUpperResources.sizeBudget P.chart (DirectionChartData.width n j) j
def sizeBudget (P : Constants) (n j : ℕ) := directionSize P n j+chartSize P n j+1

theorem square_value (x : Vec) (j : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (chartSquare (direction x j))=
 RationalFrameCoordinates.chartSquare (values x) (RationalFrameCoordinates.radius (values x)) j := by
 rw [chartSquare_value,direction_value]
 rfl

theorem endpoint_value (x : Vec) (j : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint x j)=
 RationalFrameCoordinates.chartUpper (values x) (RationalFrameCoordinates.radius (values x)) j :=
 original_chart_value x j

theorem endpoint_pos (x : Vec) (j : ℕ) : 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint x j) := chartEndpoint_pos _ j

theorem endpoint_accuracy (x : Vec) (j : ℕ) :
 0 ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint x j):ℝ)-Real.sqrt
  (RationalFrameCoordinates.chartSquare (values x) (RationalFrameCoordinates.radius (values x)) j:ℝ) ∧
 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint x j):ℝ)-Real.sqrt
  (RationalFrameCoordinates.chartSquare (values x) (RationalFrameCoordinates.radius (values x)) j:ℝ) ≤ 2/(2:ℝ)^j := by
 have h:=chartEndpoint_accuracy x j
 rw [square_value] at h
 exact h

/-- A single fixed machine and pure coefficients precede all original counts
and vectors. No normalization, chart input or subroutine run is an argument. -/
theorem raw_upper :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (j : ℕ) (x : Vec),Runs M (input j x) (output j x)
  (coef*sizeBudget P (input j x).length j) (coef*sizeBudget P (input j x).length j) := by
 obtain ⟨qD,PD,CD,D,hCD,hD⟩:=VectorDirectionResources.raw_direction
 obtain ⟨qC,PC,CC,C,hCC,hC⟩:=ChartUpperResources.raw_upper
 let P:Constants:=⟨PD,PC⟩
 let coef:=CD+CC+1
 refine ⟨(qD+1)+qC,P,coef,@composeMachine qD qC D C,by dsimp [coef];omega,?_⟩
 intro j x
 let n:=(input j x).length
 let U:=directionSize P n j
 let V:=chartSize P n j
 let B:=sizeBudget P n j
 have hd:Runs D (input j x) (directionOutput j x) (CD*U) (CD*U):=hD j x
 have hl:(DirectionChartData.input j (direction x j)).length ≤ DirectionChartData.width n j:=
  direction_output_length j x
 have hc:=hC j (direction x j)
 have hcf:=Nat.mul_le_mul_left CC (ChartUpperResources.sizeBudget_mono PC (i:=j) (j:=j) hl le_rfl)
 have hchart:Runs C (directionOutput j x) (output j x) (CC*V) (CC*V):=runs_mono hc hcf hcf
 have hu:U≤B:=by dsimp [B,sizeBudget];omega
 have hv:V≤B:=by dsimp [B,sizeBudget];omega
 have hb:1≤B:=by dsimp [B,sizeBudget];omega
 have ht:CD*U+CC*V+1≤coef*B:=by
  calc
   _≤CD*B+CC*B+B:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CD hu) (Nat.mul_le_mul_left CC hv)) hb
   _=coef*B:=by dsimp [coef];ring
 have hsd:CD*U≤coef*B:=by omega
 have hsc:CC*V≤coef*B:=by omega
 exact compose_runs D C _ _ _ _ _ _ _ _ _ hd hchart ht hsd hsc

/-- The value, strict positivity and approximation certificate concern the
very same bytes written by the actual original-input machine. -/
theorem raw_accurate_upper :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (j : ℕ) (x : Vec),Runs M (input j x) (output j x)
  (coef*sizeBudget P (input j x).length j) (coef*sizeBudget P (input j x).length j) ∧
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint x j)=
  RationalFrameCoordinates.chartUpper (values x) (RationalFrameCoordinates.radius (values x)) j ∧
 0<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint x j) ∧
 0≤(Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint x j):ℝ)-Real.sqrt
  (RationalFrameCoordinates.chartSquare (values x) (RationalFrameCoordinates.radius (values x)) j:ℝ) ∧
 (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (endpoint x j):ℝ)-Real.sqrt
  (RationalFrameCoordinates.chartSquare (values x) (RationalFrameCoordinates.radius (values x)) j:ℝ)≤2/(2:ℝ)^j := by
 obtain ⟨states,P,coef,M,hcoef,hM⟩:=raw_upper
 exact ⟨states,P,coef,M,hcoef,fun j x=>⟨hM j x,endpoint_value x j,endpoint_pos x j,endpoint_accuracy x j⟩⟩

theorem sizeBudget_mono (P : Constants) {m n i j : ℕ} (hm:m≤n) (hi:i≤j) :
 sizeBudget P m i ≤ sizeBudget P n j := by
 have hd:directionSize P m i ≤ directionSize P n j:=VectorDirectionResources.sizeBudget_mono P.direction hm hi
 have hc:chartSize P m i ≤ chartSize P n j:=ChartUpperResources.sizeBudget_mono P.chart (DirectionChartData.width_mono hm hi) hi
 unfold sizeBudget
 omega
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.VectorChartUpperResources
