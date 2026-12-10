import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSingletonCoinPrefix
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSingletonCoinScan
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! One real length-framed singleton block is processed by the fixed coin
scanner while an arbitrary actual suffix is retained byte for byte. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.SingletonCoinPrefixResources
open SingletonCoinPrefixData

structure Constants where
 scanCoef : ℕ

def scanTime (P : Constants) (n : ℕ) := P.scanCoef*(1+n)^2
def sourceSize (P : Constants) (n : ℕ) :=
 210*(1+n)^2+150*(1+n)*(1+3*n)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (scanTime P n)+10
def sizeBudget (P : Constants) (n : ℕ) := (1+n)^2+sourceSize P n+(1+n)^2
def polyCoef (P : Constants) := 1572+10050*(1+P.scanCoef)^2

private theorem raw_budget_mono {m n t u : ℕ} (hm:m≤n) (ht:t≤u) :
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget m t ≤ Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n u := by
 unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

/-- All terms bound actual extraction, child execution, suffix transfer,
handoff and the singleton control steps. -/
theorem source_budget_bound (P : Constants) (a : ℕ) (bits : Reg a) (tail : Bits) :
 PaidSingletonCoinPrefix.budget a bits tail (scanTime P (input a bits tail).length) ≤
  sourceSize P (input a bits tail).length := by
 let n:=(input a bits tail).length
 have ha:a≤n:=a_le a bits tail
 have ht:tail.length≤n:=tail_le a bits tail
 have hrest:(List.ofFn bits++tail).length≤n:=by
  simp only [List.length_append,List.length_ofFn]
  have h:=input_length a bits tail
  omega
 have hbits:a.bits.length≤n:=(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le a).trans ha
 have hn:1≤n:=by
  have h:=input_length a bits tail
  rw [natBits_length] at h
  omega
 have hb:20*(1+a.bits.length)^2≤20*(1+n)^2:=
  Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left (Nat.add_le_add_left hbits 1) 2)
 have hl:1+a.bits.length+(List.ofFn bits++tail).length+a≤1+3*n:=by omega
 have hf:150*(a+1)*(1+a.bits.length+(List.ofFn bits++tail).length+a)^2 ≤
   150*(1+n)*(1+3*n)^2:=by
  have hmul:=Nat.mul_le_mul (show a+1≤1+n by omega) (Nat.pow_le_pow_left hl 2)
  have hmul':=Nat.mul_le_mul_left 150 hmul
  simpa only [Nat.mul_assoc] using hmul'
 have hc:=raw_budget_mono (show (List.ofFn bits).length≤n by simpa only [List.length_ofFn] using ha)
  (le_refl (scanTime P n))
 have htail:20*(1+tail.length)^2≤20*(1+n)^2:=
  Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left (Nat.add_le_add_left ht 1) 2)
 have hh:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths
  [bit a bits] tail.reverse (by simpa only [List.length_singleton] using hn)
  (by simpa only [List.length_reverse] using ht)
 unfold PaidSingletonCoinPrefix.budget sourceSize
 change 20*(1+n)^2+50*(1+n)^2+1+20*(1+a.bits.length)^2+
  150*(a+1)*(1+a.bits.length+(List.ofFn bits++tail).length+a)^2+1+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (List.ofFn bits).length (scanTime P n)+20*(1+tail.length)^2+
  PaidFractionMultiplicationAdditionHandoff.handoffBudget [bit a bits] tail.reverse+1 ≤
  210*(1+n)^2+150*(1+n)*(1+3*n)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (scanTime P n)+10
 omega

theorem sizeBudget_mono (P : Constants) {m n : ℕ} (h:m≤n) : sizeBudget P m ≤ sizeBudget P n := by
 unfold sizeBudget sourceSize scanTime Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

/-- A fixed fourth-degree envelope includes the quadratic raw-call simulation,
including its actual quadratic-time child. -/
theorem sizeBudget_four (P : Constants) (n : ℕ) :
 sizeBudget P n ≤ polyCoef P*(1+n)^4 := by
 let B:=1+n
 have hB:1≤B:=by dsimp [B];omega
 have hB2:B≤B^2:=by nlinarith [hB]
 have h24:B^2≤B^4:=Nat.pow_le_pow_right hB (by decide)
 have h34:B^3≤B^4:=Nat.pow_le_pow_right hB (by decide)
 have h4:1≤B^4:=Nat.one_le_pow 4 B hB
 have hinner:B+P.scanCoef*B^2 ≤ (1+P.scanCoef)*B^2:=by nlinarith only [hB2]
 have hcall:Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (scanTime P n) ≤ 10050*(1+P.scanCoef)^2*B^4:=by
  calc
   _=10050*(B+P.scanCoef*B^2)^2:=rfl
   _≤10050*((1+P.scanCoef)*B^2)^2:=Nat.mul_le_mul_left 10050 (Nat.pow_le_pow_left hinner 2)
   _=10050*(1+P.scanCoef)^2*B^4:=by ring
 have hl:1+3*n≤3*B:=by dsimp [B];omega
 have hs:150*B*(1+3*n)^2≤1350*B^4:=by
  calc
   _≤150*B*(3*B)^2:=Nat.mul_le_mul_left (150*B) (Nat.pow_le_pow_left hl 2)
   _=1350*B^3:=by ring
   _≤1350*B^4:=Nat.mul_le_mul_left 1350 h34
 have hq:=Nat.mul_le_mul_left 212 h24
 have ht:=Nat.mul_le_mul_left 10 h4
 change B^2+(210*B^2+150*B*(1+3*n)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (scanTime P n)+10)+B^2 ≤
  (1572+10050*(1+P.scanCoef)^2)*B^4
 have hh:B^2+(210*B^2+150*B*(1+3*n)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (scanTime P n)+10)+B^2 ≤
  212*B^2+1350*B^4+10050*(1+P.scanCoef)^2*B^4+10 := by omega
 calc
  _≤212*B^2+1350*B^4+10050*(1+P.scanCoef)^2*B^4+10:=hh
  _≤212*B^4+1350*B^4+10050*(1+P.scanCoef)^2*B^4+10*B^4:=by omega
  _=(1572+10050*(1+P.scanCoef)^2)*B^4:=by ring

/-- The fixed machine receives a real length and exactly its original fair-bit
block, and emits the original counted bit followed by the untouched suffix. -/
theorem raw_prefix :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (a : ℕ) (bits : Reg a) (tail : Bits), Runs M (input a bits tail) (output a bits tail)
  (coef*sizeBudget P (input a bits tail).length)
  (coef*sizeBudget P (input a bits tail).length) := by
 obtain ⟨qD,CD,D,hCD,hD⟩:=PaidSingletonCoinScan.raw_counted
 let P:Constants:=⟨CD⟩
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (PaidSingletonCoinPrefix.program D)
  PaidSingletonCoinPrefix.rawSlot PaidSingletonCoinPrefix.outputSlot
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro a bits tail
 let n:=(input a bits tail).length
 let t:=scanTime P n
 have hf:=Nat.mul_le_mul_left CD (Nat.pow_le_pow_left (Nat.add_le_add_left (a_le a bits tail) 1) 2)
 have hd:Runs D (List.ofFn bits) [bit a bits] t t:=runs_mono (hD a bits) hf hf
 obtain ⟨ticks,hrun,hclock⟩:=PaidSingletonCoinPrefix.source_exec D a bits tail t t hd
 have hh:=hM (input a bits tail) (output a bits tail) ticks default hrun
 have hb:=source_budget_bound P a bits tail
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidSingletonCoinPrefix.program D) ticks
  (TM2.init PaidSingletonCoinPrefix.rawSlot (input a bits tail).reverse) ≤
  PaidSingletonCoinPrefix.budget a bits tail t at hclock
 have ho:=Nat.pow_le_pow_left (Nat.add_le_add_left (output_length_le a bits tail) 1) 2
 have hraw:(1+(input a bits tail).length)^2+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidSingletonCoinPrefix.program D) ticks
  (TM2.init PaidSingletonCoinPrefix.rawSlot (input a bits tail).reverse)+(1+(output a bits tail).length)^2 ≤
  sizeBudget P n:=by
  unfold sizeBudget
  dsimp only [n,t] at hclock ⊢
  omega
 exact runs_mono hh (Nat.mul_le_mul_left coef hraw) (Nat.mul_le_mul_left coef hraw)

/-- One fixed machine with explicit fourth-degree time and space bound. -/
theorem raw_prefix_polynomial :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (a : ℕ) (bits : Reg a) (tail : Bits), Runs M (input a bits tail) (output a bits tail)
  (coef*(1+(input a bits tail).length)^4) (coef*(1+(input a bits tail).length)^4) := by
 obtain ⟨states,P,c,M,hc,hM⟩:=raw_prefix
 refine ⟨states,c*polyCoef P,M,?_,?_⟩
 · exact Nat.mul_pos hc (by unfold polyCoef;omega)
 · intro a bits tail
   have h:=Nat.mul_le_mul_left c (sizeBudget_four P (input a bits tail).length)
   rw [←Nat.mul_assoc] at h
   exact runs_mono (hM a bits tail) h h
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.SingletonCoinPrefixResources
