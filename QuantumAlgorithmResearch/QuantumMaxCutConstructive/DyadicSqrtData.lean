import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantGridTable
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantOrder
import Qatlib.Concepts.ScaledSqrt.SqrtBounds.ScaledRationalSqrt
import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! A common-denominator representation of the original rational bisection.
This is a data/width bridge only; no Turing-machine implementation or bit-cost
claim is made. Equality takes the original lower-endpoint update. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSqrtData
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
abbrev State := ℕ×ℕ

def guard (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (s : State) : Bool :=
 RedundantOrder.lt (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul q (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat ((2*s.2)*(2*s.2)))) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat ((2*s.1+1)*(2*s.1+1)))
def step (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (s : State) : State :=
 (if guard q s then 2*s.1 else 2*s.1+1,2*s.2)
def seed : State := (0,1)
def trajectory (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) : State := (step q)^[j] seed
def encode (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (s : State) := RedundantGridTable.encode q++(natBits s.1++natBits s.2)
def lower (s : State) : ℚ := (s.1:ℚ)/(s.2:ℚ)
def upper (s : State) : ℚ := ((s.1:ℚ)+1)/(s.2:ℚ)
def midpoint (s : State) : ℚ := (2*(s.1:ℚ)+1)/(2*(s.2:ℚ))

theorem guard_spec (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (s : State) :
 guard q s=decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q*((2*(s.2:ℚ))*(2*(s.2:ℚ)))<
  (2*(s.1:ℚ)+1)*(2*(s.1:ℚ)+1)) := by
 simp only [guard,RedundantOrder.lt_spec,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_mul,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]

theorem guard_false_iff (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (s : State) (hb:0<s.2) :
 guard q s=false ↔ midpoint s*midpoint s≤Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q := by
 have hbQ:0<(s.2:ℚ):=by exact_mod_cast hb
 have hd:0<(2*(s.2:ℚ))*(2*(s.2:ℚ)):=mul_pos (by positivity) (by positivity)
 rw [guard_spec,decide_eq_false_iff_not,not_lt]
 rw [midpoint,div_mul_div_comm,div_le_iff₀ hd]

theorem guard_tie (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (s : State) (hb:0<s.2)
 (h:midpoint s*midpoint s=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q) : guard q s=false :=
 (guard_false_iff q s hb).2 h.le

theorem midpoint_eq (s : State) (hb:0<s.2) : midpoint s=(lower s+upper s)/2 := by
 have hn:(s.2:ℚ)≠0:=by exact_mod_cast (Nat.ne_of_gt hb)
 unfold midpoint lower upper
 field_simp
 ring

theorem trajectory_zero (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : trajectory q 0=seed:=rfl
theorem trajectory_succ (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) : trajectory q (j+1)=step q (trajectory q j) :=
 Function.iterate_succ_apply' _ _ _

theorem trajectory_denominator (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) : (trajectory q j).2=2^j := by
 induction j with
 | zero=>rfl
 | succ j ih=>rw [trajectory_succ];simp only [step,ih,pow_succ];omega

theorem trajectory_numerator_lt (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) : (trajectory q j).1<(trajectory q j).2 := by
 induction j with
 | zero=>change 0<1;omega
 | succ j ih=>rw [trajectory_succ];unfold step;split_ifs <;> omega

theorem trajectory_denominator_pos (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) : 0<(trajectory q j).2 := by
 rw [trajectory_denominator]
 positivity

theorem interval_step (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (s : State) (hb:0<s.2) :
 (lower (step q s),upper (step q s))=
 if midpoint s*midpoint s≤Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q then (midpoint s,upper s) else (lower s,midpoint s) := by
 have hn:(s.2:ℚ)≠0:=by exact_mod_cast (Nat.ne_of_gt hb)
 cases hg:guard q s with
 | false=>
   have hc:midpoint s*midpoint s≤Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q:=(guard_false_iff q s hb).1 hg
   simp only [step,hg,Bool.false_eq_true,if_false,if_pos hc]
   apply Prod.ext <;> simp only [lower,upper,midpoint,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
   all_goals field_simp
   all_goals ring
 | true=>
   have hc:¬midpoint s*midpoint s≤Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q:=by
    intro h
    have hfalse:guard q s=false:=(guard_false_iff q s hb).2 h
    rw [hg] at hfalse
    contradiction
   simp only [step,hg,if_true,if_neg hc]
   apply Prod.ext <;> simp only [lower,upper,midpoint,Nat.cast_mul,Nat.cast_ofNat]
   all_goals field_simp

/-- Exact equality to the original recursive bracket, including its original
comparison count. No unit-interval assumption is needed for this identity. -/
theorem bracket_eq (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) :
 rationalSqrtBracket (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q) j=(lower (trajectory q j),upper (trajectory q j),j) := by
 induction j with
 | zero=>norm_num [rationalSqrtBracket,trajectory,seed,lower,upper]
 | succ j ih=>
   have hb:=trajectory_denominator_pos q j
   have hm:=midpoint_eq (trajectory q j) hb
   have hs:=interval_step q (trajectory q j) hb
   rw [rationalSqrtBracket,ih]
   rw [←hm,trajectory_succ]
   by_cases hc:midpoint (trajectory q j)*midpoint (trajectory q j)≤Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q
   · simp only [if_pos hc] at hs ⊢
     have hl:=congrArg Prod.fst hs
     have hu:=congrArg Prod.snd hs
     dsimp only at hl hu
     rw [hl,hu]
   · simp only [if_neg hc] at hs ⊢
     have hl:=congrArg Prod.fst hs
     have hu:=congrArg Prod.snd hs
     dsimp only at hl hu
     rw [hl,hu]

theorem lower_eq (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) : lower (trajectory q j)=(rationalSqrtBracket (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q) j).1 := by rw [bracket_eq]
theorem upper_eq (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) : upper (trajectory q j)=(rationalSqrtBracket (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q) j).2.1 := by rw [bracket_eq]

theorem bits_bounds (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) :
 (trajectory q j).1.bits.length≤j ∧ (trajectory q j).2.bits.length=j+1 := by
 have ha:(trajectory q j).1<2^j:=by rw [←trajectory_denominator q j];exact trajectory_numerator_lt q j
 constructor
 · rw [Nat.size_eq_bits_len]
   exact Nat.size_le.mpr ha
 · rw [trajectory_denominator,Nat.size_eq_bits_len,Nat.size_pow]

theorem encode_length (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) :
 (encode q (trajectory q j)).length≤(RedundantGridTable.encode q).length+4*j+4 := by
 obtain ⟨ha,hb⟩:=bits_bounds q j
 simp only [encode,List.length_append,natBits_length]
 omega
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.DyadicSqrtData
