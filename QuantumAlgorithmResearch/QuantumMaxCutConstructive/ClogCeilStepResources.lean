import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidClogCeilStep
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalAffine
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalFraction
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionStrictComparison
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Actual fixed-body resources for the exact rational ceiling logarithm.
All four child machines are chosen internally. Copying, natural conversion,
strict comparison, both candidate packs and all four loser-drain allowances
are paid on the original stored codec, including the outer comparison square. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ClogCeilStepResources
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational ClogCeilData
structure Constants where
 increment : ℕ
 doubled : ℕ
 fraction : ℕ
 compare : ℕ

def incrementTime (P : Constants) (n : ℕ) := P.increment*(1+width n)^3
def doubleTime (P : Constants) (n : ℕ) := P.doubled*(1+width n)^3
def fractionTime (P : Constants) (n : ℕ) := P.fraction*(1+width n)^3
def compareTime (P : Constants) (n : ℕ) := P.compare*(1+2*width n)^6
def sourceSize (P : Constants) (n : ℕ) :=
 10000*(1+n)^2+5000*(1+width n)^2+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (width n) (incrementTime P n)+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (width n) (doubleTime P n)+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (width n) (fractionTime P n)+
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*width n) (compareTime P n)+100

def sizeBudget (P : Constants) (n : ℕ) := (1+n)^2+sourceSize P n+(1+width n)^2

private theorem raw_budget_mono {m n t u : ℕ} (hm:m ≤ n) (ht:t ≤ u) :
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget m t ≤ Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n u := by
 unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

private theorem binary_budget_bound (left right : Bits) (time W : ℕ)
 (hl:left.length ≤ W) (hr:right.length ≤ W) :
 PaidBinaryMachineCall.budget left right time ≤ 100*(1+W)^2+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*W) time+1 := by
 have hh:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths left.reverse right.reverse
  (by simpa only [List.length_reverse] using hl) (by simpa only [List.length_reverse] using hr)
 have hc:=raw_budget_mono (by omega : left.length+right.length ≤ 2*W) (le_refl time)
 unfold PaidBinaryMachineCall.budget
 omega

private theorem drain_budget_bound (word : Bits) (W : ℕ) (h:word.length ≤ W) :
 PaidClogCeilStep.drainFee word ≤ 3*(1+W)^2 := by
 have h2:=Nat.pow_le_pow_left h 2
 unfold PaidClogCeilStep.drainFee
 nlinarith only [h,h2,Nat.zero_le W,Nat.zero_le (W^2)]

private theorem pack_budget_bound (q k p : Bits) (W : ℕ) (hq:q.length ≤ W) (hk:k.length ≤ W) (hp:p.length ≤ W) :
 PaidIndexedScoreInputPack.budget q k p [] ≤ 1800*(1+W)^2 := by
 have hh:1+q.length+k.length+p.length ≤ 3*(1+W):=by omega
 have h2:=Nat.pow_le_pow_left hh 2
 unfold PaidIndexedScoreInputPack.budget PaidIndexedScoreInputPack.sizeBudget
 simp only [List.length_nil,Nat.add_zero]
 nlinarith only [h2]

theorem source_budget_bound (P : Constants) (q : Frac) (k p : ℕ) :
 PaidClogCeilStep.budget q k p (incrementTime P (encode q (k,p)).length)
  (doubleTime P (encode q (k,p)).length) (fractionTime P (encode q (k,p)).length)
  (compareTime P (encode q (k,p)).length) ≤ sourceSize P (encode q (k,p)).length := by
 let n:=(encode q (k,p)).length
 let W:=width n
 let U:=(1+W)^2
 have hn:n ≤ W:=by unfold W width;omega
 obtain ⟨hq,hk,hp⟩:=component_lengths q k p
 have hqW:=hq.trans hn
 have hkW:=hk.trans hn
 have hpW:=hp.trans hn
 have hi:(natBits (k+1)).length ≤ W:=increment_length q k p
 have hd:(natBits (2*p)).length ≤ W:=double_length q k p
 have hnf:(RedundantGridTable.encode (ofNat p)).length ≤ W:=natural_fraction_length q k p
 have hcQ:PaidWordCopy.budget (RedundantGridTable.encode q) ≤ 100*U:=
  (PaidWordCopy.budget_bound _).trans (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (Nat.add_le_add_left hqW 1) 2))
 have hcK:PaidWordCopy.budget (natBits k) ≤ 100*U:=
  (PaidWordCopy.budget_bound _).trans (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (Nat.add_le_add_left hkW 1) 2))
 have hcP:PaidWordCopy.budget (natBits p) ≤ 100*U:=
  (PaidWordCopy.budget_bound _).trans (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (Nat.add_le_add_left hpW 1) 2))
 have hfront:PaidDyadicSqrtInput.budget q k p ≤ 10000*(1+n)^2:=le_rfl
 have hI:=raw_budget_mono hkW (le_refl (incrementTime P n))
 have hD:=raw_budget_mono hpW (le_refl (doubleTime P n))
 have hF:=raw_budget_mono hpW (le_refl (fractionTime P n))
 have hC:=binary_budget_bound (RedundantGridTable.encode (ofNat p)) (RedundantGridTable.encode q)
  (compareTime P n) W hnf hqW
 have hdk:=drain_budget_bound (natBits k) W hkW
 have hdp:=drain_budget_bound (natBits p) W hpW
 have hdi:=drain_budget_bound (natBits (k+1)) W hi
 have hdd:=drain_budget_bound (natBits (2*p)) W hd
 have hp0:=pack_budget_bound (RedundantGridTable.encode q) (natBits k) (natBits p) W hqW hkW hpW
 have hp1:=pack_budget_bound (RedundantGridTable.encode q) (natBits (k+1)) (natBits (2*p)) W hqW hi hd
 unfold PaidClogCeilStep.budget sourceSize
 change PaidDyadicSqrtInput.budget q k p+
  PaidWordCopy.budget (natBits k)+2*PaidWordCopy.budget (natBits p)+PaidWordCopy.budget (RedundantGridTable.encode q)+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits k).length (incrementTime P n)+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits p).length (doubleTime P n)+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits p).length (fractionTime P n)+
  PaidBinaryMachineCall.budget (RedundantGridTable.encode (ofNat p)) (RedundantGridTable.encode q) (compareTime P n)+20+
  PaidClogCeilStep.drainFee (natBits k)+PaidClogCeilStep.drainFee (natBits p)+
  PaidClogCeilStep.drainFee (natBits (k+1))+PaidClogCeilStep.drainFee (natBits (2*p))+
  PaidIndexedScoreInputPack.budget (RedundantGridTable.encode q) (natBits k) (natBits p) []+
  PaidIndexedScoreInputPack.budget (RedundantGridTable.encode q) (natBits (k+1)) (natBits (2*p)) []+1 ≤
  10000*(1+n)^2+5000*U+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (incrementTime P n)+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (doubleTime P n)+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (fractionTime P n)+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (2*W) (compareTime P n)+100
 omega

theorem sizeBudget_mono (P : Constants) {m n : ℕ} (h:m ≤ n) : sizeBudget P m ≤ sizeBudget P n := by
 have hw:=ClogCeilData.width_mono h
 unfold sizeBudget sourceSize incrementTime doubleTime fractionTime compareTime Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

/-- The same actual machine precedes every original fraction and natural
state, without positive-input, reachable-state or supplied-child-run premises. -/
theorem raw_step :
 ∃ (states : ℕ) (P : Constants) (coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ (q : Frac) (k p : ℕ),Runs M (encode q (k,p)) (encode q (ClogCeilData.step q (k,p)))
  (coef*sizeBudget P (encode q (k,p)).length) (coef*sizeBudget P (encode q (k,p)).length) := by
 obtain ⟨qI,CI,I,hCI,hI⟩:=PaidNaturalAffine.raw_affine 1 1
 obtain ⟨qD,CD,D,hCD,hD⟩:=PaidNaturalAffine.raw_affine 2 0
 obtain ⟨qF,CF,F,hCF,hF⟩:=PaidNaturalFraction.raw_scaled 1
 obtain ⟨qC,CC,C,hCC,hC⟩:=PaidFractionStrictComparison.raw_compare
 let P:Constants:=⟨CI,CD,CF,CC⟩
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (PaidClogCeilStep.program I D F C)
  PaidClogCeilStep.rawSlot PaidClogCeilStep.outputSlot
 refine ⟨states,P,coef,M,hcoef,?_⟩
 intro q k p
 let n:=(encode q (k,p)).length
 let W:=width n
 let tI:=incrementTime P n
 let tD:=doubleTime P n
 let tF:=fractionTime P n
 let tC:=compareTime P n
 obtain ⟨hq,hk,hp⟩:=component_lengths q k p
 have hn:n ≤ W:=by unfold W width;omega
 have hinc:Runs I (natBits k) (natBits (k+1)) tI tI:=by
  have hb:=Nat.mul_le_mul_left CI (Nat.pow_le_pow_left (Nat.add_le_add_left (hk.trans hn) 1) 3)
  dsimp only [tI,incrementTime,P]
  simpa only [W,Nat.one_mul] using runs_mono (hI k) hb hb
 have hdoub:Runs D (natBits p) (natBits (2*p)) tD tD:=by
  have hb:=Nat.mul_le_mul_left CD (Nat.pow_le_pow_left (Nat.add_le_add_left (hp.trans hn) 1) 3)
  dsimp only [tD,doubleTime,P]
  simpa only [W,Nat.add_zero] using runs_mono (hD p) hb hb
 have hfrac:Runs F (natBits p) (RedundantGridTable.encode (ofNat p)) tF tF:=by
  have hb:=Nat.mul_le_mul_left CF (Nat.pow_le_pow_left (Nat.add_le_add_left (hp.trans hn) 1) 3)
  dsimp only [tF,fractionTime,P]
  simpa only [W,Nat.one_mul] using runs_mono (hF p) hb hb
 have hcomp:Runs C (RedundantGridTable.encode (ofNat p)++RedundantGridTable.encode q)
  [ClogCeilData.guard q (k,p)] tC tC:=by
  have hlen:=compare_input_length q k p
  change (RedundantGridTable.encode (ofNat p)++RedundantGridTable.encode q).length ≤ W at hlen
  have hl:(RedundantGridTable.encode (ofNat p)++RedundantGridTable.encode q).length ≤ 2*W:=hlen.trans (by omega)
  have hb:=Nat.mul_le_mul_left CC (Nat.pow_le_pow_left (Nat.add_le_add_left hl 1) 6)
  dsimp only [tC,compareTime,P]
  simpa only [W,ClogCeilData.guard,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat] using runs_mono (hC (ofNat p) q) hb hb
 obtain ⟨ticks,hrun,hclock⟩:=PaidClogCeilStep.source_exec I D F C q k p tI tI tD tD tF tF tC tC hinc hdoub hfrac hcomp
 have hh:=hM (encode q (k,p)) (encode q (ClogCeilData.step q (k,p))) ticks default hrun
 have hb:=source_budget_bound P q k p
 change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidClogCeilStep.program I D F C) ticks
  (TM2.init PaidClogCeilStep.rawSlot (encode q (k,p)).reverse) ≤ PaidClogCeilStep.budget q k p tI tD tF tC at hclock
 have ho:=Nat.pow_le_pow_left (Nat.add_le_add_left (step_output_length q k p) 1) 2
 have hf:(1+(encode q (k,p)).length)^2+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidClogCeilStep.program I D F C) ticks
  (TM2.init PaidClogCeilStep.rawSlot (encode q (k,p)).reverse)+(1+(encode q (ClogCeilData.step q (k,p))).length)^2 ≤ sizeBudget P n := by
  unfold sizeBudget
  dsimp only [n,tI,tD,tF,tC] at hclock ⊢
  omega
 exact runs_mono hh (Nat.mul_le_mul_left coef hf) (Nat.mul_le_mul_left coef hf)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ClogCeilStepResources
