import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidClogCeilCount
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ClogCeilData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearchTests.PaidClogCeilCountRegression
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
example : ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k p : ℕ), Runs M (ClogCeilData.encode q (k,p)) (natBits k)
  (coef*(1+(ClogCeilData.encode q (k,p)).length)^2)
  (coef*(1+(ClogCeilData.encode q (k,p)).length)^2) := PaidClogCeilCount.raw_count
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidClogCeilCount.program (PaidClogCeilCount.initial q k 0)
  ⟨none,default,PaidClogCeilCount.finalState k⟩ (PaidClogCeilCount.budget q k 0) :=
 PaidClogCeilCount.source_exec q k 0
example (k : ℕ) : PaidClogCeilCount.finalState k PaidClogCeilCount.outputSlot=(natBits k).reverse := by
 simp [PaidClogCeilCount.finalState]
example (k : ℕ) (s : PaidClogCeilCount.Slot) (h:s≠PaidClogCeilCount.outputSlot) :
 PaidClogCeilCount.finalState k s=[] := by simp [PaidClogCeilCount.finalState,h]
example (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : PaidClogCeilCount.input q 0 0=
 RedundantGridTable.encode q++(natBits 0++natBits 0) := rfl
end QuantumAlgorithmResearchTests.PaidClogCeilCountRegression
