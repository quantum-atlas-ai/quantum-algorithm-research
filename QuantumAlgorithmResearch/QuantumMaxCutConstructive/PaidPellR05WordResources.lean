import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellR05Word
import Qatlib.Concepts.FreshCopyExec.QpeConsumers.FreshCopyExecution
open Qatlib.Concepts.FreshCopyExec.QpeConsumers
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter

/-! Uniform expanded-size costs for the actual three-count R05 producer.
The numerical gate count is retained: its binary input may be exponentially
shorter than the output. No prepared plan, total or parameter tape is supplied. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellR05WordResources
open PaidPellR05Word

def base (N S : ℕ) := 1+N+S
private theorem base_pos (N S : ℕ) : 1 ≤ base N S := by unfold base;omega
private theorem square_le_cube (R : ℕ) (hR : 1 ≤ R) : R^2 ≤ R^3 := by
 nlinarith only [Nat.mul_le_mul_left (R^2) hR]
private theorem repeated_length (n : ℕ) (bits : Bits) : (repeated n bits).length=n*bits.length := by
 induction n with
 | zero=>simp [repeated]
 | succ n ih=>simpa only [repeated,List.replicate_succ,List.flatten_cons,List.length_append,
   Nat.succ_mul,Nat.add_comm] using congrArg (bits.length+·) ih
private theorem record_length (i : Fin 3) : (gateRecord i).length ≤ 7 := by fin_cases i <;> decide
private theorem seed_bound (i : Fin 3) (t : Bool) : seedFee i t ≤ 64 := by fin_cases i <;> cases t <;> decide

private theorem repeat_bound (n N S : ℕ) (bits out : Bits)
 (hn : n ≤ S) (hb : n.bits.length ≤ N) (hbits : bits.length ≤ 7) (hout : out.length ≤ 7*S) :
 repeatFee n bits out ≤ 12000*(base N S)^3 := by
 let R:=base N S
 have hR : 1 ≤ R:=base_pos N S
 have hc : 1+n.bits.length ≤ R := by unfold R base;omega
 have hn1 : n+1 ≤ R := by unfold R base;omega
 have hm : n*bits.length ≤ 7*S := by nlinarith [Nat.mul_le_mul hn hbits]
 have hi : 1+bits.length+out.length+n*bits.length ≤ 15*R := by unfold R base;omega
 have h1:=Nat.mul_le_mul hn1 (Nat.pow_le_pow_left hc 2)
 have h2:=Nat.mul_le_mul hn1 (Nat.pow_le_pow_left hi 2)
 have h3 : 1 ≤ R^3:=Nat.one_le_pow 3 R hR
 unfold repeatFee
 change _ ≤ 12000*R^3
 nlinarith only [h1,h2,h3]

private theorem phase_bound (i : Fin 3) (n : ℕ) (tail discard body tally : Bits) (N S : ℕ)
 (hn : n ≤ S) (hb : n.bits.length ≤ N)
 (hr : (natBits n++tail).length ≤ N) (hd : discard.length ≤ N)
 (hbody : body.length ≤ 7*S) (htally : tally.length ≤ S) :
 phaseFee i n tail discard body tally ≤ 30000*(base N S)^3 := by
 let R:=base N S
 have hR : 1 ≤ R:=base_pos N S
 have hR3 : 1 ≤ R^3:=Nat.one_le_pow 3 R hR
 have hs:=square_le_cube R hR
 have hread : 1+(natBits n++tail).length+discard.length ≤ 2*R := by unfold R base;omega
 have hread2:=Nat.pow_le_pow_left hread 2
 have hcopy:=PaidWordCopy.budget_bound n.bits.reverse
 simp only [List.length_reverse] at hcopy
 have hbits : 1+n.bits.length ≤ R := by unfold R base;omega
 have hbits2:=Nat.pow_le_pow_left hbits 2
 have h0:=repeat_bound n N S (gateRecord i) body hn hb (record_length i) hbody
 have h1:=repeat_bound n N S [false] tally hn hb (by decide) (by omega)
 have hs0:=seed_bound i false
 have hs1:=seed_bound i true
 unfold phaseFee readFee copyFee
 change _ ≤ 30000*R^3
 change repeatFee n (gateRecord i) body ≤ 12000*R^3 at h0
 change repeatFee n [false] tally ≤ 12000*R^3 at h1
 nlinarith only [hR3,hs,hread2,hcopy,hbits2,h0,h1,hs0,hs1]

theorem output_length_bound (a b c : ℕ) : (output a b c).length ≤ 9*(a+b+c)+1 := by
 have hb:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le (a+b+c)
 simp only [output,List.length_append,natBits_length,body_length]
 omega

theorem budget_bound (a b c : ℕ) :
 budget a b c ≤ 1000000*(base (input a b c).length (a+b+c))^3 := by
 let N:=(input a b c).length
 let S:=a+b+c
 let R:=base N S
 have ha : a ≤ S:=by unfold S;omega
 have hb : b ≤ S:=by unfold S;omega
 have hc : c ≤ S:=by unfold S;omega
 have hlen : N=(natBits a).length+((natBits b).length+(natBits c).length) := by
  simp only [N,input,List.length_append]
 have haBits : a.bits.length ≤ N := by rw [natBits_length,natBits_length,natBits_length] at hlen;omega
 have hbBits : b.bits.length ≤ N := by rw [natBits_length,natBits_length,natBits_length] at hlen;omega
 have hcBits : c.bits.length ≤ N := by rw [natBits_length,natBits_length,natBits_length] at hlen;omega
 have hra : (natBits a++(natBits b++natBits c)).length ≤ N := by simp only [List.length_append];omega
 have hrb : (natBits b++natBits c).length ≤ N := by simp only [List.length_append];omega
 have hrc : (natBits c++[]).length ≤ N := by simp only [List.length_append,List.length_nil];omega
 have hrep0 : (repeated a (gateRecord 0)).reverse.length=7*a := by rw [List.length_reverse,repeated_length];exact Nat.mul_comm _ _
 have hrep1 : (repeated b (gateRecord 1)).reverse.length=3*b := by rw [List.length_reverse,repeated_length];exact Nat.mul_comm _ _
 have hp0:=phase_bound 0 a (natBits b++natBits c) [] [] [] N S ha haBits hra (by simp) (by simp) (by simp)
 have hp1:=phase_bound 1 b (natBits c) (natBits a).reverse
  (repeated a (gateRecord 0)).reverse (List.replicate a false) N S hb hbBits hrb
  (by simp only [List.length_reverse];omega) (by rw [hrep0];omega) (by simpa using ha)
 have hp2:=phase_bound 2 c [] ((natBits b).reverse++(natBits a).reverse)
  ((repeated b (gateRecord 1)).reverse++(repeated a (gateRecord 0)).reverse)
  (List.replicate b false++List.replicate a false) N S hc hcBits hrc
  (by simp only [List.length_append,List.length_reverse];omega)
  (by simp only [List.length_append,hrep0,hrep1];omega)
  (by simp only [List.length_append,List.length_replicate];unfold S;omega)
 have hR : 1 ≤ R:=base_pos N S
 have hR3 : 1 ≤ R^3:=Nat.one_le_pow 3 R hR
 have hs:=square_le_cube R hR
 have hn : 1+N ≤ R := by unfold R base;omega
 have hn2:=Nat.pow_le_pow_left hn 2
 have hS1 : S+1 ≤ R := by unfold R base;omega
 have hS2 : 1+2*S ≤ 2*R := by unfold R base;omega
 have hlength:=Nat.mul_le_mul hS1 (Nat.pow_le_pow_left hS2 2)
 have hbits:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le S
 have hbits1 : 1+S.bits.length ≤ R := by unfold R base;omega
 have hbits2:=Nat.pow_le_pow_left hbits1 2
 have hheader : (natBits S).reverse.length ≤ 7*R := by
  simp only [List.length_reverse,natBits_length];unfold R base;omega
 have hbody : (body a b c).reverse.length ≤ 7*R := by
  rw [List.length_reverse,body_length];unfold R base S;omega
 have hhand:=PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths
  (natBits S).reverse (body a b c).reverse hheader hbody
 have hhand2 : 1+7*R ≤ 8*R:=by omega
 have hhand3:=Nat.pow_le_pow_left hhand2 2
 change _ ≤ 1000000*R^3
 unfold budget
 change 20*(1+N)^2+1+_+_+_+lengthFee S+emitFee S+
  handFee (natBits S).reverse (body a b c).reverse+1 ≤ 1000000*R^3
 unfold lengthFee emitFee handFee
 change _ ≤ 30000*R^3 at hp0 hp1 hp2
 nlinarith only [hp0,hp1,hp2,hR3,hs,hn2,hlength,hbits2,hhand,hhand3]

def sourceSize (n m : ℕ) := 1000000*(base n m)^3
def outputWidth (m : ℕ) := 9*m+1
def sizeBudget (n m : ℕ) := (1+n)^2+
 (sourceSize n m+40*(1+outputWidth m)^2+
 Fintype.card Slot*((n+sourceSize n m)^2+3*(n+sourceSize n m)+3)+2)+
 (1+outputWidth m)^2

theorem sizeBudget_mono {n n' m m' : ℕ} (hn : n ≤ n') (hm : m ≤ m') :
 sizeBudget n m ≤ sizeBudget n' m' := by
 unfold sizeBudget sourceSize outputWidth base
 gcongr

theorem raw_budget_bound (a b c : ℕ) :
 PaidPellR05Word.sizeBudget a b c ≤ sizeBudget (input a b c).length (a+b+c) := by
 have hs:=budget_bound a b c
 have ho:=output_length_bound a b c
 change budget a b c ≤ sourceSize (input a b c).length (a+b+c) at hs
 change (output a b c).length ≤ outputWidth (a+b+c) at ho
 unfold PaidPellR05Word.sizeBudget PaidResidualCompiler.rawBudget PaidResidualCompiler.sourceBudget sizeBudget
 gcongr

theorem raw_word_uniform :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))), 0<coef ∧
  ∀ a b c, Runs M (input a b c) (FiniteAlgorithmContract.wordBits (word a b c))
   (coef*sizeBudget (input a b c).length (a+b+c))
   (coef*sizeBudget (input a b c).length (a+b+c)) := by
 obtain ⟨states,coef,M,hcoef,hM⟩:=raw_word
 refine ⟨states,coef,M,hcoef,?_⟩
 intro a b c
 have hm:=Nat.mul_le_mul_left coef (raw_budget_bound a b c)
 exact runs_mono (hM a b c) hm hm

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellR05WordResources
