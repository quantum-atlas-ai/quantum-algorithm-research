import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedSuffix
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRawFraming
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalPrefixCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ClogCeilData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter

/-! The cold logarithm loop receives a count actually measured from its real
seed word. A paid fixed suffix writes (0,1), the first framing machine measures
its length, and a second framing machine is invoked under an actual natural
prefix wrapper. Neither occurrence of the header is supplied by the host. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidClogCeilLoopInput

def seedBits : Bits := natBits 0++natBits 1
theorem seed_length : seedBits.length=4 := rfl
def input (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := RedundantGridTable.encode q
def seedWord (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := ClogCeilData.encode q ClogCeilData.seed
def output (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := natBits (seedWord q).length++framed (seedWord q)
def outWidth (n : ℕ) := 3*n+13
def sizeBudget (C n : ℕ) := (1+n)^3+
 PaidNaturalPrefixCall.sizeBudget (outWidth n) (outWidth n) (C*(n+5)^3)+1

theorem seed_word_eq (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : seedWord q=input q++seedBits := rfl
theorem seed_word_length (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : (seedWord q).length=(input q).length+4 := by
 rw [seed_word_eq];simp only [List.length_append,seed_length]
theorem framed_seed_length (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : (framed (seedWord q)).length≤outWidth (input q).length := by
 have h:=PaidRawFraming.output_length (seedWord q)
 rw [seed_word_length] at h
 unfold outWidth;omega

theorem output_length_bound (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : (output q).length≤5*(input q).length+22 := by
 have h:=framed_seed_length q
 have hk:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le (seedWord q).length
 simp only [output,List.length_append,natBits_length,outWidth] at *
 rw [seed_word_length] at hk
 rw [seed_word_length]
 omega

theorem sizeBudget_mono (C : ℕ) {m n : ℕ} (hm:m≤n) : sizeBudget C m≤ sizeBudget C n := by
 have hw:outWidth m≤outWidth n:=by unfold outWidth;omega
 have ht:=Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right hm 5) 3)
 have hp:=PaidNaturalPrefixCall.sizeBudget_mono hw hw ht
 unfold sizeBudget
 have h3:=Nat.pow_le_pow_left (Nat.add_le_add_left hm 1) 3
 omega

theorem raw_seed_frame :
 ∃ (states C : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<C ∧
 ∀ bits : Bits,Runs M bits (framed (bits++seedBits))
  (C*(1+bits.length)^3) (C*(1+bits.length)^3) := by
 obtain ⟨qS,CS,S,hCS,hS⟩:=PaidFixedSuffix.raw_append seedBits
 obtain ⟨qF,CF,F,hCF,hF⟩:=PaidRawFraming.raw_frame
 let C:=CS+125*CF+1
 refine ⟨(qS+1)+qF,C,@composeMachine qS qF S F,by dsimp [C];omega,?_⟩
 intro bits
 let P:=1+bits.length
 have hP : 1 ≤ P:=by dsimp [P];omega
 have h13 : 1 ≤ P^3:=Nat.one_le_pow 3 P hP
 have h23 : P^2 ≤ P^3:=Nat.pow_le_pow_right hP (by decide)
 have hframe : 1+(bits++seedBits).length ≤ 5*P:=by
  simp only [List.length_append,seed_length]
  dsimp [P]
  omega
 have hf : CF*(1+(bits++seedBits).length)^3 ≤ (125*CF)*P^3:=by
  calc
   _ ≤ CF*(5*P)^3:=Nat.mul_le_mul_left CF (Nat.pow_le_pow_left hframe 3)
   _ = (125*CF)*P^3:=by ring
 have hs:=runs_mono (hS bits) (Nat.mul_le_mul_left CS h23) (Nat.mul_le_mul_left CS h23)
 have hr:=runs_mono (hF (bits++seedBits)) hf hf
 have ht : CS*P^3+(125*CF)*P^3+1 ≤ C*P^3:=by
  dsimp [C]
  nlinarith only [h13]
 have hss : CS*P^3 ≤ C*P^3:=Nat.mul_le_mul_right (P^3) (by dsimp [C];omega)
 have hfs : (125*CF)*P^3 ≤ C*P^3:=Nat.mul_le_mul_right (P^3) (by dsimp [C];omega)
 exact compose_runs S F bits (bits++seedBits) (framed (bits++seedBits)) _ _ _ _ _ _ hs hr ht hss hfs

/-- A single actual machine precedes every fraction. It writes the measured
seed length and a second actual frame around that same physically built seed. -/
theorem raw_prepare :
 ∃ (states C coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<C ∧ 0<coef ∧
 ∀ q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac,Runs M (input q) (output q)
  (coef*sizeBudget C (input q).length) (coef*sizeBudget C (input q).length) := by
 obtain ⟨qSeed,CSeed,Seed,hCSeed,hSeed⟩:=raw_seed_frame
 obtain ⟨qFrame,CFrame,Frame,hCFrame,hFrame⟩:=PaidRawFraming.raw_frame
 obtain ⟨qPrefix,CPrefix,Prefix,hCPrefix,hPrefix⟩:=PaidNaturalPrefixCall.raw_lift Frame
 let C:=CSeed+CFrame
 let coef:=CSeed+CPrefix+1
 refine ⟨(qSeed+1)+qPrefix,C,coef,@composeMachine qSeed qPrefix Seed Prefix,
  by dsimp [C];omega,by dsimp [coef];omega,?_⟩
 intro q
 let n:=(input q).length
 let childTime:=C*(n+5)^3
 let firstSize:=(1+n)^3
 let secondSize:=PaidNaturalPrefixCall.sizeBudget (outWidth n) (outWidth n) childTime
 let total:=sizeBudget C n
 have hs:Runs Seed (input q) (framed (seedWord q)) (CSeed*firstSize) (CSeed*firstSize):=by
  simpa only [←seed_word_eq] using hSeed (input q)
 have hlen:1+(seedWord q).length=n+5:=by rw [seed_word_length];dsimp [n];omega
 have hf0:=hFrame (seedWord q)
 rw [hlen] at hf0
 have hcoef:CFrame*(n+5)^3≤childTime:=Nat.mul_le_mul_right _ (by dsimp [C];omega)
 have hf:Runs Frame (seedWord q) (framed (seedWord q)) childTime childTime:=runs_mono hf0 hcoef hcoef
 have hp:=hPrefix (seedWord q).length (seedWord q) (framed (seedWord q)) childTime childTime hf
 change Runs Prefix (framed (seedWord q)) (output q)
  (CPrefix*PaidNaturalPrefixCall.sizeBudget (framed (seedWord q)).length (framed (seedWord q)).length childTime)
  (CPrefix*PaidNaturalPrefixCall.sizeBudget (framed (seedWord q)).length (framed (seedWord q)).length childTime) at hp
 have hb:=Nat.mul_le_mul_left CPrefix (PaidNaturalPrefixCall.sizeBudget_mono
  (framed_seed_length q) (framed_seed_length q) (le_refl childTime))
 have hp':Runs Prefix (framed (seedWord q)) (output q) (CPrefix*secondSize) (CPrefix*secondSize):=runs_mono hp hb hb
 have hfirst:firstSize≤total:=by dsimp [total,sizeBudget,firstSize];omega
 have hsecond:secondSize≤total:=by
  change secondSize≤firstSize+secondSize+1
  omega
 have hone:1≤total:=by dsimp [total,sizeBudget];omega
 have ht:CSeed*firstSize+CPrefix*secondSize+1≤coef*total:=by
  calc
   _≤CSeed*total+CPrefix*total+total:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left CSeed hfirst)
    (Nat.mul_le_mul_left CPrefix hsecond)) hone
   _=coef*total:=by dsimp [coef];ring
 have hss:CSeed*firstSize≤coef*total:=by omega
 have hps:CPrefix*secondSize≤coef*total:=by omega
 exact compose_runs Seed Prefix _ _ _ _ _ _ _ _ _ hs hp' ht hss hps

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidClogCeilLoopInput
