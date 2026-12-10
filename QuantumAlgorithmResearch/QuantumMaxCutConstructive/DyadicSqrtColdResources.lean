import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtLoopInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtIteration
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! A cold counted dyadic bracket-state producer. The seed and count framing
are actual outputs of an internally selected initializer; the loop internally
selects the real step. Allowances retain numerical iteration count. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSqrtColdResources
structure Constants where
 initializer : ℕ
 step : DyadicSqrtStepResources.Constants
 body : ℕ

def input (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) := natBits j++RedundantGridTable.encode q
def sizeBudget (P : Constants) (n j : ℕ) := PaidDyadicSqrtLoopInput.sizeBudget P.initializer n+
 PaidDyadicSqrtIteration.sizeBudget P.step P.body (n+4) j+1

theorem seed_length (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) :
 (DyadicSqrtData.encode q DyadicSqrtData.seed).length ≤ (input q j).length+4 := by
 have h0:(natBits 0).length=1:=rfl
 have h1:(natBits 1).length=3:=rfl
 simp only [DyadicSqrtData.encode,DyadicSqrtData.seed,input,List.length_append,h0,h1]
 omega

/-- One fixed machine before all runtime fractions and counts. The input has
no preloaded seed, framing, loop body or subroutine execution certificate. -/
theorem raw_state :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ),
 Runs M (input q j) (DyadicSqrtData.encode q (DyadicSqrtData.trajectory q j))
  (coef*sizeBudget P (input q j).length j) (coef*sizeBudget P (input q j).length j) := by
 obtain ⟨qI,C,CI,I,hC,hCI,hI⟩:=PaidDyadicSqrtLoopInput.raw_prepare
 obtain ⟨qL,PS,CB,CL,L,hCB,hCL,hL⟩:=PaidDyadicSqrtIteration.raw_seed_loop
 let P:Constants:=⟨C,PS,CB⟩
 let coef:=CI+CL+1
 refine ⟨(qI+1)+qL,P,coef,@composeMachine qI qL I L,by dsimp [coef];omega,?_⟩
 intro q j
 let n:=(input q j).length
 let U:=PaidDyadicSqrtLoopInput.sizeBudget C n
 let V:=PaidDyadicSqrtIteration.sizeBudget PS CB (n+4) j
 let D:=sizeBudget P n j
 have hi:Runs I (input q j) (natBits j++framed (DyadicSqrtData.encode q DyadicSqrtData.seed))
  (CI*U) (CI*U):=hI q j
 have hs:=seed_length q j
 have hfee:=Nat.mul_le_mul_left CL (PaidDyadicSqrtIteration.sizeBudget_mono PS CB (j:=j) hs)
 have hl:=runs_mono (hL q j) hfee hfee
 have hu:U ≤ D:=by dsimp [D,sizeBudget,P];omega
 have hv:V ≤ D:=by dsimp [D,sizeBudget,P];omega
 have hd:1 ≤ D:=by dsimp [D,sizeBudget];omega
 have ht:CI*U+CL*V+1 ≤ coef*D:=by
  calc
   _ ≤ CI*D+CL*D+D:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CI hu) (Nat.mul_le_mul_left CL hv)) hd
   _=coef*D:=by dsimp [coef];ring
 have hsi:CI*U ≤ coef*D:=by omega
 have hsl:CL*V ≤ coef*D:=by omega
 exact compose_runs I L _ _ _ _ _ _ _ _ _ hi hl ht hsi hsl

theorem sizeBudget_mono (P : Constants) {m n i j : ℕ} (hm:m ≤ n) (hi:i ≤ j) :
 sizeBudget P m i ≤ sizeBudget P n j := by
 unfold sizeBudget
 exact Nat.add_le_add_right (Nat.add_le_add (PaidDyadicSqrtLoopInput.sizeBudget_mono P.initializer hm)
  (PaidDyadicSqrtIteration.sizeBudget_mono_count P.step P.body (by omega) hi)) 1

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSqrtColdResources
