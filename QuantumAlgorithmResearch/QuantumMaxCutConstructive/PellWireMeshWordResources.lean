import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellThreeAddressesResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalPrefixCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellR05WireWordResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellSelectedR05BudgetMonotonicity
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Actual original mesh-code serialization on an arbitrary runtime wire.
The original wire prefix is physically retained around three address calls,
then consumed by the dynamic-wire record emitter. All raw costs remain paid. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellWireMeshWordResources
structure Constants where
 three : PellThreeAddressesBounds.Constants
 threeCoef : ℕ
abbrev width := PellThreeAddressesBounds.width

def input (w k r s t : ℕ) := natBits w++(natBits k++(natBits r++(natBits s++natBits t)))
def stageBudget (P : Constants) (n q m : ℕ) := PaidNaturalPrefixCall.sizeBudget n (3*width q)
 (P.threeCoef*PellThreeAddressesBounds.sizeBudget P.three n q m)
def budget (P : Constants) (n q m : ℕ) := stageBudget P n q m+
 PaidPellR05WireWordResources.sizeBudget (n+3*width q) (3*q)+1

theorem word_eq_meshCodes {n : ℕ} (w : Fin n) (k r s t : ℕ) :
 PaidPellR05WireWord.word w (PellGateParameters.meshIndex k t) (PellGateParameters.meshIndex k s) (PellGateParameters.meshIndex k r)=
 LocalMacroCompiler.onWire w (PellGateParameters.meshCodes k r s t) := by
 simp only [PaidPellR05WireWord.word,PaidPellR05WireWord.codes,PaidPellR05Word.codes,PellGateParameters.meshCodes,
  PellGateParameters.zCodes,PellGateParameters.yCodes,List.append_assoc]

theorem budget_mono (P : Constants) {n N q Q m M : ℕ} (hn:n≤N) (hq:q≤Q) (hm:m≤M) :
 budget P n q m≤budget P N Q M := by
 have ht:=PellSelectedR05BudgetMonotonicity.three_addresses_mono P.three hn hq hm
 have hw:width q≤width Q:=PellSelectedR05BudgetMonotonicity.coefficient_width_mono hq
 have hstage:=PaidNaturalPrefixCall.sizeBudget_mono hn (Nat.mul_le_mul_left 3 hw) (Nat.mul_le_mul_left P.threeCoef ht)
 have hword:=PaidPellR05WireWordResources.sizeBudget_mono (Nat.add_le_add hn (Nat.mul_le_mul_left 3 hw)) (Nat.mul_le_mul_left 3 hq)
 exact Nat.add_le_add_right (Nat.add_le_add hstage hword) 1

/-- One fixed raw machine before the wire, precision and coordinates. The
wire is an original runtime field, and every emitted gate uses that same wire. -/
theorem raw_word :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (n : ℕ) (w : Fin n) (k r s t : ℕ),
 Runs M (input w.val k r s t)
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire w (PellGateParameters.meshCodes k r s t)))
  (coef*budget P (input w.val k r s t).length (PellGateParameters.denominator k) (r+s+t))
  (coef*budget P (input w.val k r s t).length (PellGateParameters.denominator k) (r+s+t)) := by
 obtain ⟨qT,PT,CT,T,hCT,hT⟩:=PellThreeAddressesResources.raw_addresses
 obtain ⟨qL,CL,Lift,hCL,hLift⟩:=PaidNaturalPrefixCall.raw_lift T
 obtain ⟨qW,CW,W,hCW,hW⟩:=PaidPellR05WireWordResources.raw_wire_word_uniform
 let P:Constants:=⟨PT,CT⟩
 let coef:=CL+CW+1
 refine ⟨(qL+1)+qW,P,coef,@composeMachine qL qW Lift W,by dsimp [coef];omega,?_⟩
 intro n w k r s t
 let N:=(input w.val k r s t).length
 let q:=PellGateParameters.denominator k
 let m:=r+s+t
 let child:=PellThreeAddressesBounds.input k r s t
 let counts:=PellThreeAddressesBounds.output k r s t
 let time:=CT*PellThreeAddressesBounds.sizeBudget PT N q m
 let U:=stageBudget P N q m
 let V:=PaidPellR05WireWordResources.sizeBudget (N+3*width q) (3*q)
 let D:=budget P N q m
 have hn:child.length≤N:=by
  dsimp [child,N,input,PellThreeAddressesBounds.input,PellThreeAddressesBounds.tailWord]
  simp only [List.length_append];omega
 have ht:=Nat.mul_le_mul_left CT (PellSelectedR05BudgetMonotonicity.three_addresses_mono PT hn (le_refl q) (le_refl m))
 have hchild:=runs_mono (hT k r s t) ht ht
 have hcounts:counts.length≤3*width q:=PellThreeAddressesBounds.output_length k r s t
 have hrawLift:=hLift w.val child counts time time hchild
 have hLbound:=Nat.mul_le_mul_left CL (PaidNaturalPrefixCall.sizeBudget_mono (le_refl N) hcounts (le_refl time))
 have hL:=runs_mono hrawLift hLbound hLbound
 let a:=PellGateParameters.meshIndex k t
 let b:=PellGateParameters.meshIndex k s
 let c:=PellGateParameters.meshIndex k r
 have hwire:(PaidPellR05WireWord.input w.val a b c).length≤N+3*width q:=by
  have hw:(natBits w.val).length≤N:=by dsimp [N,input];simp only [List.length_append];omega
  change (natBits w.val++counts).length≤_
  simp only [List.length_append];omega
 have hsum:a+b+c≤3*q:=by
  have ha:=PellGateParameters.meshIndex_lt k t
  have hb:=PellGateParameters.meshIndex_lt k s
  have hc:=PellGateParameters.meshIndex_lt k r
  dsimp [a,b,c,q];omega
 have hWbound:=Nat.mul_le_mul_left CW (PaidPellR05WireWordResources.sizeBudget_mono hwire hsum)
 have hword:=runs_mono (hW n w a b c) hWbound hWbound
 rw [word_eq_meshCodes w k r s t] at hword
 have hU:U≤D:=by dsimp [D,budget,U,V];omega
 have hV:V≤D:=by dsimp [D,budget,U,V];omega
 have hD:1≤D:=by dsimp [D,budget];omega
 have htime:CL*U+CW*V+1≤coef*D:=by
  calc
   _≤CL*D+CW*D+D:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CL hU) (Nat.mul_le_mul_left CW hV)) hD
   _=coef*D:=by dsimp [coef];ring
 exact compose_runs Lift W (input w.val k r s t) (natBits w.val++counts)
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire w (PellGateParameters.meshCodes k r s t))) _ _ _ _ _ _
  hL hword htime (Nat.mul_le_mul (by dsimp [coef];omega) hU) (Nat.mul_le_mul (by dsimp [coef];omega) hV)
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellWireMeshWordResources
