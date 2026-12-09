import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellR05WireWordResources
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
set_option autoImplicit false
open Turing

open QuantumAlgorithmResearch.QuantumMaxCutConstructive FixedGateExecution
namespace QuantumAlgorithmResearchTests.PaidPellR05WireWordResourcesRegression

example : ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))), 0<coef ∧
 ∀ (n : ℕ) (w : Fin n) a b c, Runs M (natBits w.val++(natBits a++(natBits b++natBits c)))
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire w
   (List.replicate a OneQubitOpcode.rz++(List.replicate b OneQubitOpcode.ry++List.replicate c OneQubitOpcode.rz))))
  (coef*PaidPellR05WireWordResources.sizeBudget (natBits w.val++(natBits a++(natBits b++natBits c))).length (a+b+c))
  (coef*PaidPellR05WireWordResources.sizeBudget (natBits w.val++(natBits a++(natBits b++natBits c))).length (a+b+c)) :=
 PaidPellR05WireWordResources.raw_wire_word_uniform

example {n n' m m' : ℕ} (hn : n ≤ n') (hm : m ≤ m') :
 PaidPellR05WireWordResources.sizeBudget n m ≤ PaidPellR05WireWordResources.sizeBudget n' m' :=
 PaidPellR05WireWordResources.sizeBudget_mono hn hm
example (w a b c : ℕ) : PaidPellR05WireWord.budget w a b c ≤
 1000000*(1+(PaidPellR05WireWord.input w a b c).length+(a+b+c))^5 :=
 PaidPellR05WireWordResources.budget_bound w a b c
example (w a b c : ℕ) : (PaidPellR05WireWord.output w a b c).length ≤
 2*(a+b+c)+1+((PaidPellR05WireWord.input w a b c).length+6)*(a+b+c) :=
 PaidPellR05WireWordResources.output_length_bound w a b c
example (w : Fin 0) : False := Fin.elim0 w

end QuantumAlgorithmResearchTests.PaidPellR05WireWordResourcesRegression
