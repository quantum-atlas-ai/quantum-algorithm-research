import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellWireMeshWordResources
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- No address, gate count, record, wire-dependent machine, prepared bank or
-- child execution is supplied. The same machine precedes every valid wire.
example : ∃ (states : ℕ) (P : PellWireMeshWordResources.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧ ∀ (n : ℕ) (w : Fin n) (k r s t : ℕ),
 Runs M (natBits w.val++(natBits k++(natBits r++(natBits s++natBits t))))
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire w (PellGateParameters.meshCodes k r s t)))
  (coef*PellWireMeshWordResources.budget P
   (natBits w.val++(natBits k++(natBits r++(natBits s++natBits t)))).length
   (PellGateParameters.denominator k) (r+s+t))
  (coef*PellWireMeshWordResources.budget P
   (natBits w.val++(natBits k++(natBits r++(natBits s++natBits t)))).length
   (PellGateParameters.denominator k) (r+s+t)) := PellWireMeshWordResources.raw_word
example {n : ℕ} (w : Fin n) (k r s t : ℕ) :
 PaidPellR05WireWord.word w (PellGateParameters.meshIndex k t) (PellGateParameters.meshIndex k s)
  (PellGateParameters.meshIndex k r)=LocalMacroCompiler.onWire w (PellGateParameters.meshCodes k r s t) :=
 PellWireMeshWordResources.word_eq_meshCodes w k r s t
example (k r s t : ℕ) : PaidPellR05WireWord.word (2:Fin 3)
 (PellGateParameters.meshIndex k t) (PellGateParameters.meshIndex k s) (PellGateParameters.meshIndex k r)=
 LocalMacroCompiler.onWire (2:Fin 3) (PellGateParameters.meshCodes k r s t) :=
 PellWireMeshWordResources.word_eq_meshCodes _ k r s t
example {n : ℕ} (w : Fin n) (k r s t : ℕ) :
 FiniteAlgorithmContract.decodeWord n (FiniteAlgorithmContract.wordBits
  (LocalMacroCompiler.onWire w (PellGateParameters.meshCodes k r s t)))=
 some (LocalMacroCompiler.onWire w (PellGateParameters.meshCodes k r s t)) :=
 FiniteAlgorithmContract.decodeWord_wordBits _
example (P : PellWireMeshWordResources.Constants) {n N q Q m M : ℕ}
 (hn:n≤N) (hq:q≤Q) (hm:m≤M) : PellWireMeshWordResources.budget P n q m≤
 PellWireMeshWordResources.budget P N Q M := PellWireMeshWordResources.budget_mono P hn hq hm
example (P : PellWireMeshWordResources.Constants) (n q m : ℕ) : PellWireMeshWordResources.budget P n q m=
 PaidNaturalPrefixCall.sizeBudget n (3*PellThreeAddressesBounds.width q)
  (P.threeCoef*PellThreeAddressesBounds.sizeBudget P.three n q m)+
 PaidPellR05WireWordResources.sizeBudget (n+3*PellThreeAddressesBounds.width q) (3*q)+1 := rfl
