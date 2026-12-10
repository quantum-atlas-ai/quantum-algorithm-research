import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellThreeAddressesResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellR05WordResources
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Original finite-gate R05 serialization from the original k/r/s/t fields.
Actual mesh-address computation and actual record/header emission are composed
without a supplied address, gate count, parameter table or machine execution. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshWordResources
abbrev Constants := PellThreeAddressesBounds.Constants

def budget (P : Constants) (n q m : ℕ) := PellThreeAddressesBounds.sizeBudget P n q m+
 PaidPellR05WordResources.sizeBudget (3*PellThreeAddressesBounds.width q) (3*q)+1

theorem word_eq_meshCodes (k r s t : ℕ) :
 PaidPellR05Word.word (PellGateParameters.meshIndex k t) (PellGateParameters.meshIndex k s) (PellGateParameters.meshIndex k r)=
 LocalMacroCompiler.onWire (0 : Fin 1) (PellGateParameters.meshCodes k r s t) := by
 simp only [PaidPellR05Word.word,PaidPellR05Word.codes,PellGateParameters.meshCodes,
  PellGateParameters.zCodes,PellGateParameters.yCodes,List.append_assoc]

theorem budget_mono (P : Constants) (q : ℕ) {n N a b : ℕ} (hn:n ≤ N) (ha:a ≤ b) :
 budget P n q a ≤ budget P N q b := by
 unfold budget
 exact Nat.add_le_add_right (Nat.add_le_add_right (PellThreeAddressesBounds.sizeBudget_mono P q hn ha) _) 1

theorem raw_word :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ k r s t : ℕ, Runs M (natBits k++(natBits r++(natBits s++natBits t)))
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire (0 : Fin 1) (PellGateParameters.meshCodes k r s t)))
  (coef*budget P (natBits k++(natBits r++(natBits s++natBits t))).length (PellGateParameters.denominator k) (r+s+t))
  (coef*budget P (natBits k++(natBits r++(natBits s++natBits t))).length (PellGateParameters.denominator k) (r+s+t)) := by
 obtain ⟨qA,P,CA,A,hCA,hA⟩:=PellThreeAddressesResources.raw_addresses
 obtain ⟨qW,CW,W,hCW,hW⟩:=PaidPellR05WordResources.raw_word_uniform
 let coef:=CA+CW+1
 refine ⟨(qA+1)+qW,P,coef,@composeMachine qA qW A W,by dsimp [coef];omega,?_⟩
 intro k r s t
 let n:=(PellThreeAddressesBounds.input k r s t).length
 let q:=PellGateParameters.denominator k
 let m:=r+s+t
 let a:=PellGateParameters.meshIndex k t
 let b:=PellGateParameters.meshIndex k s
 let c:=PellGateParameters.meshIndex k r
 let U:=PellThreeAddressesBounds.sizeBudget P n q m
 let V:=PaidPellR05WordResources.sizeBudget (3*PellThreeAddressesBounds.width q) (3*q)
 let D:=budget P n q m
 have hlen:(PellThreeAddressesBounds.output k r s t).length ≤ 3*PellThreeAddressesBounds.width q:=
  PellThreeAddressesBounds.output_length k r s t
 have hsum:a+b+c ≤ 3*q:=by
  have ha:=PellGateParameters.meshIndex_lt k t
  have hb:=PellGateParameters.meshIndex_lt k s
  have hc:=PellGateParameters.meshIndex_lt k r
  dsimp [a,b,c,q]
  omega
 have hbound:=Nat.mul_le_mul_left CW (PaidPellR05WordResources.sizeBudget_mono hlen hsum)
 have hw:=runs_mono (hW a b c) hbound hbound
 rw [word_eq_meshCodes k r s t] at hw
 have hU:U ≤ D:=by dsimp [D,budget,U,V];omega
 have hV:V ≤ D:=by dsimp [D,budget,U,V];omega
 have hD:1 ≤ D:=by dsimp [D,budget];omega
 have htime:CA*U+CW*V+1 ≤ coef*D:=by
  calc
   _ ≤ CA*D+CW*D+D:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CA hU) (Nat.mul_le_mul_left CW hV)) hD
   _ = coef*D:=by dsimp [coef];ring
 exact compose_runs A W (PellThreeAddressesBounds.input k r s t) (PellThreeAddressesBounds.output k r s t)
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire (0 : Fin 1) (PellGateParameters.meshCodes k r s t))) _ _ _ _ _ _
  (hA k r s t) hw htime (Nat.mul_le_mul (by dsimp [coef];omega) hU) (Nat.mul_le_mul (by dsimp [coef];omega) hV)
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshWordResources
