import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellR05WireWord
import Qatlib.Concepts.FreshCopyExec.QpeConsumers.FreshCopyExecution
open Qatlib.Concepts.FreshCopyExec.QpeConsumers
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter

/-! Expanded-size costs for dynamic wire records. Numerical repetition count
and runtime wire-code length both enter the actual source and cleanup costs. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellR05WireWordResources
open PaidPellR05WireWord

def base (N S : ℕ) := 1+N+S
private theorem base_pos (N S : ℕ) : 1 ≤ base N S := by unfold base;omega
private theorem repeated_length (m : ℕ) (bits : Bits) : (repeated m bits).length=m*bits.length := by
 induction m with
 | zero=>simp [repeated,PaidPellR05Word.repeated]
 | succ m ih=>simpa only [repeated,PaidPellR05Word.repeated,List.replicate_succ,List.flatten_cons,
   List.length_append,Nat.succ_mul,Nat.add_comm] using congrArg (bits.length+·) ih
private theorem record_length (wire : Bits) (i : Fin 3) : (gateRecord wire i).length ≤ wire.length+6 := by
 have h0 : (natBits 0).length=1 := rfl
 have h2 : (natBits 2).length=5 := rfl
 fin_cases i <;> norm_num [gateRecord,List.length_append,h0,h2] <;> omega

theorem body_length_bound (wire : Bits) (a b c : ℕ) :
 (body wire a b c).length ≤ (wire.length+6)*(a+b+c) := by
 have ha:=Nat.mul_le_mul_left a (record_length wire 0)
 have hb:=Nat.mul_le_mul_left b (record_length wire 1)
 have hc:=Nat.mul_le_mul_left c (record_length wire 2)
 simp only [body,List.length_append,repeated_length]
 nlinarith only [ha,hb,hc]

private theorem seed_bound (wire : Bits) (i : Fin 3) (t : Bool) :
 seedFee wire i t ≤ 100*(1+wire.length)^2 := by
 have h0 : (natBits 0).length=1 := rfl
 have h2 : (natBits 2).length=5 := rfl
 fin_cases i <;> cases t <;> norm_num [seedFee,h0,h2] <;>
  nlinarith only [Nat.zero_le wire.length,Nat.zero_le (wire.length^2)]

private theorem repeat_bound (m N S : ℕ) (bits out : Bits)
 (hm : m ≤ S) (hb : m.bits.length ≤ N) (hbits : bits.length ≤ N+6)
 (hout : out.length ≤ (N+6)*S) : repeatFee m bits out ≤ 50000*(base N S)^5 := by
 let R:=base N S
 have hR : 1 ≤ R:=base_pos N S
 have hR2 : R ≤ R^2:=by nlinarith only [Nat.mul_le_mul_left R hR]
 have h25 : R^2 ≤ R^5:=Nat.pow_le_pow_right hR (by decide)
 have h35 : R^3 ≤ R^5:=Nat.pow_le_pow_right hR (by decide)
 have h1 : 1 ≤ R^5:=Nat.one_le_pow 5 R hR
 have hcount : m+1 ≤ R:=by unfold R base;omega
 have hcounter : 1+m.bits.length ≤ R:=by unfold R base;omega
 have hsize : N+6 ≤ 6*R:=by unfold R base;omega
 have hS : S ≤ R:=by unfold R base;omega
 have hprod:=Nat.mul_le_mul hsize hS
 have hmprod:=Nat.mul_le_mul hm hbits
 have hi : 1+bits.length+out.length+m*bits.length ≤ 20*R^2:=by
  nlinarith only [hbits,hout,hsize,hprod,hmprod,hR,hR2]
 have ha:=Nat.mul_le_mul hcount (Nat.pow_le_pow_left hcounter 2)
 have hc:=Nat.mul_le_mul hcount (Nat.pow_le_pow_left hi 2)
 unfold repeatFee
 change _ ≤ 50000*R^5
 nlinarith only [ha,hc,h35,h1]

private theorem phase_bound (wire : Bits) (i : Fin 3) (m : ℕ) (tail discard body tally : Bits) (N S : ℕ)
 (hw : wire.length ≤ N) (hm : m ≤ S) (hb : m.bits.length ≤ N)
 (hr : (natBits m++tail).length ≤ N) (hd : discard.length ≤ N)
 (hbody : body.length ≤ (N+6)*S) (htally : tally.length ≤ S) :
 phaseFee wire i m tail discard body tally ≤ 120000*(base N S)^5 := by
 let R:=base N S
 have hR : 1 ≤ R:=base_pos N S
 have hR5 : 1 ≤ R^5:=Nat.one_le_pow 5 R hR
 have hs : R^2 ≤ R^5:=Nat.pow_le_pow_right hR (by decide)
 have hread : 1+(natBits m++tail).length+discard.length ≤ 2*R:=by unfold R base;omega
 have hread2:=Nat.pow_le_pow_left hread 2
 have hcopy:=PaidWordCopy.budget_bound m.bits.reverse
 simp only [List.length_reverse] at hcopy
 have hcounter : 1+m.bits.length ≤ R:=by unfold R base;omega
 have hcounter2:=Nat.pow_le_pow_left hcounter 2
 have hwire : 1+wire.length ≤ R:=by unfold R base;omega
 have hwire2:=Nat.pow_le_pow_left hwire 2
 have h0:=repeat_bound m N S (gateRecord wire i) body hm hb ((record_length wire i).trans (by omega)) hbody
 have h1:=repeat_bound m N S [false] tally hm hb (by simp) (by nlinarith only [htally,Nat.zero_le (N*S)])
 have hs0:=seed_bound wire i false
 have hs1:=seed_bound wire i true
 unfold phaseFee readFee copyFee
 change _ ≤ 120000*R^5
 change repeatFee m (gateRecord wire i) body ≤ 50000*R^5 at h0
 change repeatFee m [false] tally ≤ 50000*R^5 at h1
 nlinarith only [hR5,hs,hread2,hcopy,hcounter2,hwire2,h0,h1,hs0,hs1]

def outputWidth (n m : ℕ) := 2*m+1+(n+6)*m

theorem output_length_bound (w a b c : ℕ) :
 (output w a b c).length ≤ outputWidth (input w a b c).length (a+b+c) := by
 have hs:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le (a+b+c)
 have hb:=body_length_bound (natBits w) a b c
 have hw : (natBits w).length ≤ (input w a b c).length:=by simp only [input,List.length_append];omega
 have hm:=Nat.mul_le_mul_right (a+b+c) (Nat.add_le_add_right hw 6)
 simp only [output,outputWord,List.length_append,natBits_length]
 unfold outputWidth
 omega

theorem body_budget_bound (wire : Bits) (a b c N : ℕ)
 (hw : wire.length ≤ N) (hn : (countInput a b c).length ≤ N) :
 bodyBudget wire a b c ≤ 900000*(base N (a+b+c))^5 := by
 let S:=a+b+c
 let R:=base N S
 have hlen : (natBits a).length+((natBits b).length+(natBits c).length) ≤ N := by
  simpa only [countInput,PaidPellR05Word.input,List.length_append] using hn
 have ha : a ≤ S:=by unfold S;omega
 have hb : b ≤ S:=by unfold S;omega
 have hc : c ≤ S:=by unfold S;omega
 have haBits : a.bits.length ≤ N:=by simp only [natBits_length] at hlen;omega
 have hbBits : b.bits.length ≤ N:=by simp only [natBits_length] at hlen;omega
 have hcBits : c.bits.length ≤ N:=by simp only [natBits_length] at hlen;omega
 have hra : (natBits a++(natBits b++natBits c)).length ≤ N:=by simp only [List.length_append];omega
 have hrb : (natBits b++natBits c).length ≤ N:=by simp only [List.length_append];omega
 have hrc : (natBits c++[]).length ≤ N:=by simp only [List.length_append,List.length_nil];omega
 have hrep0 : (repeated a (gateRecord wire 0)).reverse.length ≤ (N+6)*a := by
  rw [List.length_reverse,repeated_length]
  have hh: (gateRecord wire 0).length ≤ N+6:=(record_length wire 0).trans (by omega)
  nlinarith only [Nat.mul_le_mul_left a hh]
 have hrep1 : (repeated b (gateRecord wire 1)).reverse.length ≤ (N+6)*b := by
  rw [List.length_reverse,repeated_length]
  have hh: (gateRecord wire 1).length ≤ N+6:=(record_length wire 1).trans (by omega)
  nlinarith only [Nat.mul_le_mul_left b hh]
 have hp0:=phase_bound wire 0 a (natBits b++natBits c) [] [] [] N S hw ha haBits hra (by simp) (by simp) (by simp)
 have hp1:=phase_bound wire 1 b (natBits c) (natBits a).reverse
  (repeated a (gateRecord wire 0)).reverse (List.replicate a false) N S hw hb hbBits hrb
  (by simp only [List.length_reverse];omega)
  (hrep0.trans (Nat.mul_le_mul_left (N+6) ha)) (by simpa using ha)
 have hp2:=phase_bound wire 2 c [] ((natBits b).reverse++(natBits a).reverse)
  ((repeated b (gateRecord wire 1)).reverse++(repeated a (gateRecord wire 0)).reverse)
  (List.replicate b false++List.replicate a false) N S hw hc hcBits hrc
  (by simp only [List.length_append,List.length_reverse];omega)
  (by simp only [List.length_append];have hh:=Nat.mul_le_mul_left (N+6) (by unfold S;omega : a+b ≤ S);nlinarith only [hrep0,hrep1,hh])
  (by simp only [List.length_append,List.length_replicate];unfold S;omega)
 have hR : 1 ≤ R:=base_pos N S
 have hR5 : 1 ≤ R^5:=Nat.one_le_pow 5 R hR
 have h25 : R^2 ≤ R^5:=Nat.pow_le_pow_right hR (by decide)
 have h35 : R^3 ≤ R^5:=Nat.pow_le_pow_right hR (by decide)
 have h45 : R^4 ≤ R^5:=Nat.pow_le_pow_right hR (by decide)
 have hn : 1+N ≤ R:=by unfold R base;omega
 have hn2:=Nat.pow_le_pow_left hn 2
 have hS1 : S+1 ≤ R:=by unfold R base;omega
 have hS2 : 1+2*S ≤ 2*R:=by unfold R base;omega
 have hlength:=Nat.mul_le_mul hS1 (Nat.pow_le_pow_left hS2 2)
 have hbits:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le S
 have hbits1 : 1+S.bits.length ≤ R:=by unfold R base;omega
 have hbits2:=Nat.pow_le_pow_left hbits1 2
 have hR2 : R ≤ R^2:=by nlinarith only [Nat.mul_le_mul_left R hR]
 have hsize : N+6 ≤ 6*R:=by unfold R base;omega
 have hS : S ≤ R:=by unfold R base;omega
 have hprod:=Nat.mul_le_mul hsize hS
 have hheader : (natBits S).reverse.length ≤ 7*R^2:=by
  simp only [List.length_reverse,natBits_length];nlinarith only [hbits,hS,hR2,hR]
 have hbody : (body wire a b c).reverse.length ≤ 7*R^2:=by
  rw [List.length_reverse]
  have hh: (body wire a b c).length ≤ (N+6)*S:=
   (body_length_bound wire a b c).trans (Nat.mul_le_mul_right S (Nat.add_le_add_right hw 6))
  nlinarith only [hh,hprod]
 have hhand:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths
  (natBits S).reverse (body wire a b c).reverse hheader hbody
 have hhand2 : 1+7*R^2 ≤ 8*R^2:=by nlinarith only [hR,hR2]
 have hhand3:=Nat.pow_le_pow_left hhand2 2
 change _ ≤ 900000*R^5
 unfold bodyBudget lengthFee emitFee handFee
 change _ ≤ 120000*R^5 at hp0 hp1 hp2
 dsimp only [S,R,gateCount] at *
 nlinarith only [hp0,hp1,hp2,hR5,h25,h35,h45,hlength,hbits2,hhand,hhand3]

theorem budget_bound (w a b c : ℕ) :
 budget w a b c ≤ 1000000*(base (input w a b c).length (a+b+c))^5 := by
 let N:=(input w a b c).length
 let S:=a+b+c
 let R:=base N S
 have hw : (natBits w).length ≤ N:=by dsimp only [N];simp only [input,List.length_append];omega
 have hn : (countInput a b c).length ≤ N:=by dsimp only [N];simp only [input,List.length_append];omega
 have hb:=body_budget_bound (natBits w) a b c N hw hn
 have hwb : w.bits.length ≤ N:=by rw [natBits_length] at hw;omega
 have hwb2:=Nat.pow_le_pow_left hwb 2
 have hR : 1 ≤ R:=base_pos N S
 have hR5 : 1 ≤ R^5:=Nat.one_le_pow 5 R hR
 have h25 : R^2 ≤ R^5:=Nat.pow_le_pow_right hR (by decide)
 have hn1 : 1+N ≤ R:=by unfold R base;omega
 have hn2:=Nat.pow_le_pow_left hn1 2
 change _ ≤ 900000*R^5 at hb
 unfold budget readFee wireDrainFee
 simp only [List.length_nil,Nat.add_zero]
 change 20*(1+N)^2+1+(500*(1+N)^2+1)+
  (w.bits.length^2+3*w.bits.length+3+1)+bodyBudget (natBits w) a b c ≤ 1000000*R^5
 nlinarith only [hb,hwb,hwb2,hR5,h25,hn2]

def sourceSize (n m : ℕ) := 1000000*(base n m)^5
def sizeBudget (n m : ℕ) := (1+n)^2+
 (sourceSize n m+40*(1+outputWidth n m)^2+
 Fintype.card Slot*((n+sourceSize n m)^2+3*(n+sourceSize n m)+3)+2)+
 (1+outputWidth n m)^2

theorem sizeBudget_mono {n n' m m' : ℕ} (hn : n ≤ n') (hm : m ≤ m') :
 sizeBudget n m ≤ sizeBudget n' m' := by unfold sizeBudget sourceSize outputWidth base;gcongr

theorem raw_budget_bound (w a b c : ℕ) :
 PaidPellR05WireWord.sizeBudget w a b c ≤ sizeBudget (input w a b c).length (a+b+c) := by
 have hs:=budget_bound w a b c
 have ho:=output_length_bound w a b c
 change budget w a b c ≤ sourceSize (input w a b c).length (a+b+c) at hs
 unfold PaidPellR05WireWord.sizeBudget PaidResidualCompiler.rawBudget PaidResidualCompiler.sourceBudget sizeBudget
 gcongr

theorem raw_wire_word_uniform :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))), 0<coef ∧
 ∀ (n : ℕ) (w : Fin n) a b c, Runs M (input w.val a b c) (FiniteAlgorithmContract.wordBits (word w a b c))
  (coef*sizeBudget (input w.val a b c).length (a+b+c))
  (coef*sizeBudget (input w.val a b c).length (a+b+c)) := by
 obtain ⟨states,coef,M,hcoef,hM⟩:=raw_wire_word
 refine ⟨states,coef,M,hcoef,?_⟩
 intro n w a b c
 have hh:=Nat.mul_le_mul_left coef (raw_budget_bound w.val a b c)
 exact runs_mono (hM n w a b c) hh hh

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellR05WireWordResources
