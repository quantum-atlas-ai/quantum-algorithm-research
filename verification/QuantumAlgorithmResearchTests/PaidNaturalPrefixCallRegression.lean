import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalPrefixCall
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The runtime prefix is physically parsed and retained. The only generic
-- premise is the fixed child machine's run on the actual suffix.
example {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM+1)))
 (w : ℕ) (bits out : Bits) (time space : ℕ) (h:Runs M bits out time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidNaturalPrefixCall.program M)
  (TM2.init PaidNaturalPrefixCall.rawSlot (natBits w++bits).reverse)
  ⟨none,default,Function.update (fun _=>[]) PaidNaturalPrefixCall.outputSlot (natBits w++out).reverse⟩
  (PaidNaturalPrefixCall.budget w bits out time) := PaidNaturalPrefixCall.source_exec M w bits out time space h

-- The same wrapper precedes all prefixes, suffixes, child outputs and clocks.
example {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM+1))) :
 ∃ (states coef : ℕ) (N : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (w : ℕ) (bits out : Bits) (time space : ℕ),Runs M bits out time space→
 Runs N (natBits w++bits) (natBits w++out)
  (coef*PaidNaturalPrefixCall.sizeBudget (natBits w++bits).length out.length time)
  (coef*PaidNaturalPrefixCall.sizeBudget (natBits w++bits).length out.length time) := PaidNaturalPrefixCall.raw_lift M
example (w : ℕ) (bits out : Bits) (time : ℕ) : PaidNaturalPrefixCall.budget w bits out time≤
 PaidNaturalPrefixCall.sourceSize (natBits w++bits).length out.length time := PaidNaturalPrefixCall.budget_bound w bits out time
example {n N o O t T : ℕ} (hn:n≤N) (ho:o≤O) (ht:t≤T) :
 PaidNaturalPrefixCall.sizeBudget n o t≤PaidNaturalPrefixCall.sizeBudget N O T := PaidNaturalPrefixCall.sizeBudget_mono hn ho ht
example (n o t : ℕ) : PaidNaturalPrefixCall.sizeBudget n o t=
 (1+n)^2+(1000*(1+n)^2+20+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n t+200*(1+n+o)^2+1)+(1+n+o)^2 := rfl
example (word : Bits) (j : PaidNaturalPrefixCall.Slot) (h:j≠PaidNaturalPrefixCall.outputSlot) :
 PaidNaturalPrefixCall.finalState word j=[] := by simp [PaidNaturalPrefixCall.finalState,h]
example (word : Bits) : PaidNaturalPrefixCall.finalState word PaidNaturalPrefixCall.outputSlot=word.reverse :=
 PaidNaturalPrefixCall.output_slot word
example {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM+1))) (time space : ℕ) (h:Runs M [] [] time space) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidNaturalPrefixCall.program M) (PaidNaturalPrefixCall.initial 0 [])
  ⟨none,default,PaidNaturalPrefixCall.finalState (natBits 0++[])⟩ (PaidNaturalPrefixCall.budget 0 [] [] time) :=
 PaidNaturalPrefixCall.source_exec M 0 [] [] time space h
example : Fintype PaidNaturalPrefixCall.Slot := inferInstance
example : Fintype PaidNaturalPrefixCall.Local := inferInstance
