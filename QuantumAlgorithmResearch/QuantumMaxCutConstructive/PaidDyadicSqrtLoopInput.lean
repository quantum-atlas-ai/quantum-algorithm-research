import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedSuffix
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRawFraming
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalPrefixCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSqrtData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Actual cold input preparation for the dyadic loop. A fixed suffix machine
writes the real seed fields (0,1), the framing machine computes the runtime
length header, and the natural-prefix wrapper preserves the actual count.
Neither the initial state word nor a frame header is supplied to the machine. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtLoopInput

def seedBits : Bits := natBits 0++natBits 1
theorem seed_length : seedBits.length=4 := rfl
theorem seed_word_eq (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 DyadicSqrtData.encode q DyadicSqrtData.seed=RedundantGridTable.encode q++seedBits := rfl

def input (j : ℕ) (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := natBits j++RedundantGridTable.encode q
def output (j : ℕ) (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := natBits j++framed (DyadicSqrtData.encode q DyadicSqrtData.seed)
def outWidth (n : ℕ) := 3*n+13
def sizeBudget (C n : ℕ) := PaidNaturalPrefixCall.sizeBudget n (outWidth n) (C*(1+n)^3)

theorem framed_seed_length (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
 (framed (DyadicSqrtData.encode q DyadicSqrtData.seed)).length ≤ 3*(RedundantGridTable.encode q).length+13 := by
 have h:=PaidRawFraming.output_length (RedundantGridTable.encode q++seedBits)
 rw [←seed_word_eq q] at h
 simpa only [seed_word_eq,List.length_append,seed_length,Nat.mul_add] using h

theorem child_output_length (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) :
 (framed (DyadicSqrtData.encode q DyadicSqrtData.seed)).length ≤ outWidth (input j q).length := by
 have h:=framed_seed_length q
 unfold outWidth input
 simp only [List.length_append]
 omega

theorem output_length_bound (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) :
 (output j q).length ≤ 4*(input j q).length+13 := by
 have h:=child_output_length q j
 simp only [output,input,List.length_append,outWidth] at h ⊢
 omega

theorem sizeBudget_mono (C : ℕ) {m n : ℕ} (hm : m ≤ n) : sizeBudget C m ≤ sizeBudget C n := by
 unfold sizeBudget
 apply PaidNaturalPrefixCall.sizeBudget_mono hm (by unfold outWidth;omega)
 exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_left hm 1) 3)

/-- The fixed seed is really written before the runtime frame is constructed. -/
private theorem raw_seed_frame :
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

/-- A single actual machine precedes every fraction and original count.
The only runtime input is the count field followed by the four fraction fields. -/
theorem raw_prepare :
 ∃ (states C coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<C ∧ 0<coef ∧
 ∀ (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ),Runs M (input j q) (output j q)
  (coef*sizeBudget C (input j q).length) (coef*sizeBudget C (input j q).length) := by
 obtain ⟨qF,C,F,hC,hF⟩:=raw_seed_frame
 obtain ⟨states,coef,M,hcoef,hM⟩:=PaidNaturalPrefixCall.raw_lift F
 refine ⟨states,C,coef,M,hC,hcoef,?_⟩
 intro q j
 have h:=hM j (RedundantGridTable.encode q) (framed (RedundantGridTable.encode q++seedBits))
  (C*(1+(RedundantGridTable.encode q).length)^3) (C*(1+(RedundantGridTable.encode q).length)^3)
  (hF (RedundantGridTable.encode q))
 have hq : (RedundantGridTable.encode q).length ≤ (input j q).length:=by
  simp only [input,List.length_append];omega
 have ht:=Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_left hq 1) 3)
 have ho:=child_output_length q j
 have hm:=Nat.mul_le_mul_left coef (PaidNaturalPrefixCall.sizeBudget_mono
  (le_refl (input j q).length) ho ht)
 change Runs M (input j q) (output j q)
  (coef*PaidNaturalPrefixCall.sizeBudget (input j q).length
   (framed (DyadicSqrtData.encode q DyadicSqrtData.seed)).length (C*(1+(RedundantGridTable.encode q).length)^3))
  (coef*PaidNaturalPrefixCall.sizeBudget (input j q).length
   (framed (DyadicSqrtData.encode q DyadicSqrtData.seed)).length (C*(1+(RedundantGridTable.encode q).length)^3)) at h
 exact runs_mono h hm hm

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidDyadicSqrtLoopInput
