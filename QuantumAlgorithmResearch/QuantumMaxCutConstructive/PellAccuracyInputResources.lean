import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellAccuracyInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidReciprocalPellIndex
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! A real precision initializer from the original matrix and reciprocal
accuracy denominator. All scalar search runs are selected internally. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellAccuracyInputResources

def outWidth (n N : ℕ) := n+64*N+1
def scalarTime (C N : ℕ) := C*PaidReciprocalPellIndex.sizeBudget N
def sourceSize (C n N : ℕ) := 100000*(1+n)^2+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (scalarTime C N)+200*(1+outWidth n N)^2+1
def sizeBudget (C n N : ℕ) := (1+n)^2+sourceSize C n N+(1+outWidth n N)^2

theorem input_components (A : MatrixCodec.Matrix) (N : ℕ) :
 (MatrixCodec.encode A).length ≤ (PaidPellAccuracyInput.input A N).length ∧
 (natBits N).length ≤ (PaidPellAccuracyInput.input A N).length := by
 simp only [PaidPellAccuracyInput.input,List.length_append]
 omega

theorem output_length (A : MatrixCodec.Matrix) (N : ℕ) :
 (PaidPellAccuracyInput.output A N).length ≤ outWidth (PaidPellAccuracyInput.input A N).length N := by
 have hA:=(input_components A N).1
 have hk:=PaidReciprocalPellIndex.output_length N
 simp only [PaidPellAccuracyInput.output,List.length_append]
 unfold outWidth
 omega

theorem source_budget_bound (C : ℕ) (A : MatrixCodec.Matrix) (N : ℕ) :
 PaidPellAccuracyInput.budget A N (scalarTime C N) ≤ sourceSize C (PaidPellAccuracyInput.input A N).length N := by
 let n:=(PaidPellAccuracyInput.input A N).length
 obtain ⟨hA,hN⟩:=input_components A N
 have hk:=PaidReciprocalPellIndex.output_length N
 have hRaw : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits N).length (scalarTime C N) ≤
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (scalarTime C N) := by
  unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
  gcongr
 have hPack:PaidIndexedScoreInputPack.budget (MatrixCodec.encode A) (natBits (PaidReciprocalPellIndex.index N)) [] [] ≤
  200*(1+outWidth n N)^2 := by
  unfold PaidIndexedScoreInputPack.budget PaidIndexedScoreInputPack.sizeBudget
  simp only [List.length_nil,Nat.add_zero]
  dsimp only [n] at *
  apply Nat.mul_le_mul_left 200
  apply Nat.pow_le_pow_left _ 2
  unfold outWidth
  omega
 unfold PaidPellAccuracyInput.budget sourceSize PaidPellScanOriginalInput.budget
 change _ ≤ 100000*(1+n)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (scalarTime C N)+200*(1+outWidth n N)^2+1
 have hi:(PaidPellScanOriginalInput.input A N).length=(PaidPellAccuracyInput.input A N).length:=rfl
 rw [hi]
 dsimp only [n] at *
 omega

theorem raw_input :
 ∃ (states C coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<C ∧ 0<coef ∧
 ∀ (A : MatrixCodec.Matrix) (N : ℕ),
 Runs M (MatrixCodec.encode A++natBits N)
  (MatrixCodec.encode A++natBits (PaidReciprocalPellIndex.index N))
  (coef*sizeBudget C (MatrixCodec.encode A++natBits N).length N)
  (coef*sizeBudget C (MatrixCodec.encode A++natBits N).length N) := by
 obtain ⟨qS,C,S,hC,hS⟩:=PaidReciprocalPellIndex.raw_index
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (PaidPellAccuracyInput.program S)
  PaidPellAccuracyInput.rawSlot PaidPellAccuracyInput.outputSlot
 refine ⟨states,C,coef,M,hC,hcoef,?_⟩
 intro A N
 obtain ⟨ticks,hr,hclock⟩:=PaidPellAccuracyInput.source_exec S A N (scalarTime C N) (hS N)
 have h:=hM (PaidPellAccuracyInput.input A N) (PaidPellAccuracyInput.output A N) ticks default hr
 have hb:=source_budget_bound C A N
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidPellAccuracyInput.program S) ticks
  (TM2.init PaidPellAccuracyInput.rawSlot (PaidPellAccuracyInput.input A N).reverse) ≤
  PaidPellAccuracyInput.budget A N (scalarTime C N) at hclock
 have ho:=Nat.pow_le_pow_left (Nat.add_le_add_left (output_length A N) 1) 2
 have hf : (1+(PaidPellAccuracyInput.input A N).length)^2+
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidPellAccuracyInput.program S) ticks
   (TM2.init PaidPellAccuracyInput.rawSlot (PaidPellAccuracyInput.input A N).reverse)+
  (1+(PaidPellAccuracyInput.output A N).length)^2 ≤
  sizeBudget C (PaidPellAccuracyInput.input A N).length N := by
  unfold sizeBudget
  omega
 exact runs_mono h (Nat.mul_le_mul_left coef hf) (Nat.mul_le_mul_left coef hf)

theorem outWidth_mono {n n' N N' : ℕ} (hn:n ≤ n') (hN:N ≤ N') : outWidth n N ≤ outWidth n' N' := by
 unfold outWidth
 omega

theorem sizeBudget_mono (C : ℕ) {n n' N N' : ℕ} (hn:n ≤ n') (hN:N ≤ N') :
 sizeBudget C n N ≤ sizeBudget C n' N' := by
 unfold sizeBudget sourceSize scalarTime outWidth PaidReciprocalPellIndex.sizeBudget Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellAccuracyInputResources
