import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidClogCeilIteration
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidClogCeilLoopInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidClogCeilCount
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! The exact original ceiling logarithm from a sole redundant fraction.
A real initializer produces the seed and measured runtime count. A fixed real
step is repeated, and the actual counter is parsed out after true erasure of
the fraction and power. Neither a ceiling, count, header nor run is supplied. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ClogCeilResources
structure Constants where
 initializer : ℕ
 step : ClogCeilStepResources.Constants
 body : ℕ

def input (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := RedundantGridTable.encode q
def output (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := natBits (ClogCeilData.target q)
def initialSize (P : Constants) (n : ℕ) := PaidClogCeilLoopInput.sizeBudget P.initializer n
def loopSize (P : Constants) (n : ℕ) := PaidClogCeilIteration.sizeBudget P.step P.body (n+4) (n+4)
def stateWidth (n : ℕ) := 5*n+20
def sizeBudget (P : Constants) (n : ℕ) := initialSize P n+loopSize P n+(1+stateWidth n)^2+1

/-- A fixed machine before every original fraction. The target is precisely
Nat.clog 2 (Nat.ceil (value q)), including nonpositive q. All stored fields and
all actual initialization, counted work, projection and I/O remain charged. -/
theorem raw_clog_ceil :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac,Runs M (RedundantGridTable.encode q)
  (natBits (Nat.clog 2 (Nat.ceil (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q))))
  (coef*sizeBudget P (RedundantGridTable.encode q).length)
  (coef*sizeBudget P (RedundantGridTable.encode q).length) := by
 obtain ⟨qI,PI,CI,I,hPI,hCI,hI⟩:=PaidClogCeilLoopInput.raw_prepare
 obtain ⟨qL,PS,CB,CL,L,hCB,hCL,hL⟩:=PaidClogCeilIteration.raw_seed_loop
 obtain ⟨qO,CO,O,hCO,hO⟩:=PaidClogCeilCount.raw_count
 let P:Constants:=⟨PI,PS,CB⟩
 let IL:=@composeMachine qI qL I L
 let coef:=CI+CL+CO+2
 refine ⟨(((qI+1)+qL)+1)+qO,P,coef,@composeMachine ((qI+1)+qL) qO IL O,by dsimp only [coef];omega,?_⟩
 intro q
 let n:=(RedundantGridTable.encode q).length
 let count:=(ClogCeilData.encode q ClogCeilData.seed).length
 let U:=initialSize P n
 let V:=loopSize P n
 let W:=(1+stateWidth n)^2
 let B:=sizeBudget P n
 have hcount:count=n+4:=ClogCeilData.seed_length q
 have hi:Runs I (input q) (natBits count++framed (ClogCeilData.encode q ClogCeilData.seed)) (CI*U) (CI*U):=hI q
 have hloop0:=hL q count
 have hlf:=Nat.mul_le_mul_left CL (PaidClogCeilIteration.sizeBudget_mono_count PS CB
  (show (ClogCeilData.encode q ClogCeilData.seed).length ≤ n+4 by omega) (show count≤n+4 by omega))
 have hl:Runs L (natBits count++framed (ClogCeilData.encode q ClogCeilData.seed))
  (ClogCeilData.encode q (ClogCeilData.trajectory q count)) (CL*V) (CL*V):=runs_mono hloop0 hlf hlf
 let tIL:=CI*U+CL*V+1
 have hil:Runs IL (input q) (ClogCeilData.encode q (ClogCeilData.trajectory q count)) tIL tIL:=by
  exact compose_runs I L _ _ _ _ _ _ _ _ _ hi hl le_rfl (by dsimp only [tIL];omega) (by dsimp only [tIL];omega)
 have hwidth:(ClogCeilData.encode q (ClogCeilData.trajectory q count)).length ≤ stateWidth n:=by
  have h:=ClogCeilData.encode_length q count
  change _≤5*n+20
  change (ClogCeilData.encode q (ClogCeilData.trajectory q count)).length ≤ n+4*count+4 at h
  omega
 have htarget:ClogCeilData.target q ≤ count:=by
  have ht:=ClogCeilData.target_le_length q
  change ClogCeilData.target q ≤ n at ht
  omega
 have hout:=hO q (ClogCeilData.trajectory q count).1 (ClogCeilData.trajectory q count).2
 have hf:=Nat.mul_le_mul_left CO (Nat.pow_le_pow_left (Nat.add_le_add_left hwidth 1) 2)
 have ho:Runs O (ClogCeilData.encode q (ClogCeilData.trajectory q count)) (output q) (CO*W) (CO*W):=by
  have houtword:output q=natBits (ClogCeilData.trajectory q count).1:=
   congrArg natBits (ClogCeilData.terminal_count q count htarget).symm
  rw [houtword]
  exact runs_mono hout hf hf
 have hB:B=U+V+W+1:=rfl
 have hu:U ≤ B:=by omega
 have hv:V ≤ B:=by omega
 have hw:W ≤ B:=by omega
 have hb:1 ≤ B:=by omega
 have ht:tIL+CO*W+1≤coef*B:=by
  calc
   _=CI*U+CL*V+CO*W+2:=by dsimp only [tIL];omega
   _≤CI*B+CL*B+CO*B+2*B:=by
     exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CI hu)
      (Nat.mul_le_mul_left CL hv)) (Nat.mul_le_mul_left CO hw)) (by omega)
   _=coef*B:=by dsimp only [coef];ring
 have hsil:tIL≤coef*B:=by omega
 have hso:CO*W≤coef*B:=by omega
 exact compose_runs IL O _ _ _ _ _ _ _ _ _ hil ho ht hsil hso

theorem sizeBudget_mono (P : Constants) {m n : ℕ} (h:m≤n) : sizeBudget P m ≤ sizeBudget P n := by
 have hi:initialSize P m ≤ initialSize P n:=PaidClogCeilLoopInput.sizeBudget_mono P.initializer h
 have hl:loopSize P m≤loopSize P n:=PaidClogCeilIteration.sizeBudget_mono_count P.step P.body (by omega) (by omega)
 have hw:stateWidth m ≤ stateWidth n:=by unfold stateWidth;omega
 exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hi hl)
  (Nat.pow_le_pow_left (Nat.add_le_add_left hw 1) 2)) 1
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ClogCeilResources
