import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellWireMeshWordResources
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Actual original selected R05 word on one runtime wire. The wire prefix is
physically preserved around the complete selected-index machine, then passed
with those actual four fields to the actual arbitrary-wire mesh serializer.
The ambient dimension is a semantic type parameter, never another input word. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellSelectedR05WireWord

structure Constants where
 selection : PellScoredScanColdPipeline.Constants
 selectionCoef : ℕ
 mesh : PellWireMeshWordResources.Constants

def input (w : ℕ) (A : MatrixCodec.Matrix) (k : ℕ) := natBits w++(MatrixCodec.encode A++natBits k)
def selectorTime (P : Constants) (n q : ℕ) := P.selectionCoef*PellSelectedIndicesPipeline.budget P.selection n q
def stageBudget (P : Constants) (n q : ℕ) := PaidNaturalPrefixCall.sizeBudget n
 (PellSelectedR05Word.paramsWidth q) (selectorTime P n q)
def budget (P : Constants) (n q : ℕ) := stageBudget P n q+
 PellWireMeshWordResources.budget P.mesh (n+PellSelectedR05Word.paramsWidth q) q (3*q)+1

theorem budget_mono (P : Constants) {n N q Q : ℕ} (hn:n ≤ N) (hq:q ≤ Q) :
 budget P n q ≤ budget P N Q := by
 have hs:=PellSelectedR05BudgetMonotonicity.selection_budget_mono P.selection hn hq
 have hp:PellSelectedR05Word.paramsWidth q ≤ PellSelectedR05Word.paramsWidth Q := by
  unfold PellSelectedR05Word.paramsWidth;omega
 have hstage:=PaidNaturalPrefixCall.sizeBudget_mono hn hp (Nat.mul_le_mul_left P.selectionCoef hs)
 have hword:=PellWireMeshWordResources.budget_mono P.mesh (Nat.add_le_add hn hp) hq (Nat.mul_le_mul_left 3 hq)
 exact Nat.add_le_add_right (Nat.add_le_add hstage hword) 1

/-- One fixed actual machine before every ambient dimension, legal runtime
wire, original target and precision. The selector's sign is consumed according
to the original codes definition, which uses its selected triple alone. -/
theorem raw_word :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (d : ℕ) (w : Fin d) (k : ℕ) (A : MatrixCodec.Matrix),
 Runs M (input w.val A k)
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire w (RedundantPellSelection.codes k A)))
  (coef*budget P (input w.val A k).length (PellGateParameters.denominator k))
  (coef*budget P (input w.val A k).length (PellGateParameters.denominator k)) := by
 obtain ⟨qS,PS,CS,S,hCS,hS⟩:=PellSelectedIndicesPipeline.raw_selected_indices
 obtain ⟨qL,CL,Lift,hCL,hLift⟩:=PaidNaturalPrefixCall.raw_lift S
 obtain ⟨qW,PW,CW,W,hCW,hW⟩:=PellWireMeshWordResources.raw_word
 let P:Constants:=⟨PS,CS,PW⟩
 let coef:=CL+CW+1
 refine ⟨(qL+1)+qW,P,coef,@composeMachine qL qW Lift W,by dsimp [coef];omega,?_⟩
 intro d w k A
 let n:=(input w.val A k).length
 let q:=PellGateParameters.denominator k
 let i:=RedundantPellSelection.selected k A
 let child:=MatrixCodec.encode A++natBits k
 let params:=PellSelectedR05Word.paramsWord k i
 let time:=selectorTime P n q
 let U:=stageBudget P n q
 let V:=PellWireMeshWordResources.budget PW (n+PellSelectedR05Word.paramsWidth q) q (3*q)
 let D:=budget P n q
 have hn:child.length ≤ n := by
  dsimp only [child,n,input]
  simp only [List.length_append];omega
 have hsbound:=Nat.mul_le_mul_left CS
  (PellSelectedR05BudgetMonotonicity.selection_budget_mono PS hn (le_refl q))
 have hchild:=runs_mono (hS k A) hsbound hsbound
 have hp:params.length ≤ PellSelectedR05Word.paramsWidth q:=PellSelectedR05Word.params_length k i
 have hrawLift:=hLift w.val child params time time hchild
 have hLbound:=Nat.mul_le_mul_left CL
  (PaidNaturalPrefixCall.sizeBudget_mono (le_refl n) hp (le_refl time))
 have hL:=runs_mono hrawLift hLbound hLbound
 have hwire:(PellWireMeshWordResources.input w.val k i.1.1 i.1.2.1 i.1.2.2).length ≤ n+PellSelectedR05Word.paramsWidth q := by
  have hw:(natBits w.val).length ≤ n:=by
   dsimp only [n,input];simp only [List.length_append];omega
  change (natBits w.val++params).length ≤ _
  simp only [List.length_append];omega
 have hsum:(i.1.1:ℕ)+i.1.2.1+i.1.2.2 ≤ 3*q:=PellSelectedR05Word.coordinate_sum_bound k i
 have hWbound:=Nat.mul_le_mul_left CW
  (PellWireMeshWordResources.budget_mono PW hwire (le_refl q) hsum)
 have hword:=runs_mono (hW d w k i.1.1 i.1.2.1 i.1.2.2) hWbound hWbound
 have hU:U ≤ D:=by dsimp [D,budget,P,U,V];omega
 have hV:V ≤ D:=by dsimp [D,budget,P,U,V];omega
 have hD:1 ≤ D:=by dsimp [D,budget];omega
 have htime:CL*U+CW*V+1 ≤ coef*D:=by
  calc
   _ ≤ CL*D+CW*D+D:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CL hU) (Nat.mul_le_mul_left CW hV)) hD
   _ = coef*D:=by dsimp [coef];ring
 exact compose_runs Lift W (input w.val A k) (natBits w.val++params)
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire w (RedundantPellSelection.codes k A))) _ _ _ _ _ _
  hL hword htime (Nat.mul_le_mul (by dsimp [coef];omega) hU) (Nat.mul_le_mul (by dsimp [coef];omega) hV)
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellSelectedR05WireWord
