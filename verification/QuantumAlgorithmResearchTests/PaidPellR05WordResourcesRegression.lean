import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellR05WordResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellGateParameters
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
set_option autoImplicit false
open Turing

open QuantumAlgorithmResearch.QuantumMaxCutConstructive FixedGateExecution
namespace QuantumAlgorithmResearchTests.PaidPellR05WordResourcesRegression

example : ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))), 0<coef ∧
 ∀ a b c, Runs M (natBits a++(natBits b++natBits c))
  (FiniteAlgorithmContract.wordBits (LocalMacroCompiler.onWire (0:Fin 1)
   (List.replicate a OneQubitOpcode.rz++(List.replicate b OneQubitOpcode.ry++List.replicate c OneQubitOpcode.rz))))
  (coef*PaidPellR05WordResources.sizeBudget (natBits a++(natBits b++natBits c)).length (a+b+c))
  (coef*PaidPellR05WordResources.sizeBudget (natBits a++(natBits b++natBits c)).length (a+b+c)) :=
 PaidPellR05WordResources.raw_word_uniform

example {n n' m m' : ℕ} (hn : n ≤ n') (hm : m ≤ m') :
 PaidPellR05WordResources.sizeBudget n m ≤ PaidPellR05WordResources.sizeBudget n' m' :=
 PaidPellR05WordResources.sizeBudget_mono hn hm
example (a b c : ℕ) : PaidPellR05Word.budget a b c ≤
 1000000*(1+(PaidPellR05Word.input a b c).length+(a+b+c))^3 :=
 PaidPellR05WordResources.budget_bound a b c
example (a b c : ℕ) : (PaidPellR05Word.output a b c).length ≤ 9*(a+b+c)+1 :=
 PaidPellR05WordResources.output_length_bound a b c

example (k r s t : ℕ) : PaidPellR05Word.word (PellGateParameters.meshIndex k t)
 (PellGateParameters.meshIndex k s) (PellGateParameters.meshIndex k r)=
 LocalMacroCompiler.onWire (0:Fin 1) (PellGateParameters.meshCodes k r s t) := by
 simp only [PaidPellR05Word.word,PaidPellR05Word.codes,PellGateParameters.meshCodes,
  PellGateParameters.zCodes,PellGateParameters.yCodes,List.append_assoc]

end QuantumAlgorithmResearchTests.PaidPellR05WordResourcesRegression
