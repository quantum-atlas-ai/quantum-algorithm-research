import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ScaledDyadicSqrtData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalAffine
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter

/-! A saturating power-of-two counter for the original ceiling logarithm.
The target is a proof-side specification. Runtime comparison reads the stored
power and the original redundant fraction, including either denominator sign.
No rational normalization or positive-input assumption is used for size bounds. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ClogCeilData
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

abbrev State := ℕ×ℕ
def target (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) := Nat.clog 2 (Nat.ceil (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q))
def seed : State := (0,1)
def guard (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (s : State) : Bool := decide ((s.2:ℚ)<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q)
def step (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (s : State) : State := if guard q s then (s.1+1,2*s.2) else s
def trajectory (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) : State := (step q)^[j] seed
def encode (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (s : State) := RedundantGridTable.encode q++(natBits s.1++natBits s.2)
def compareInput (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (s : State) := RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat s.2)++RedundantGridTable.encode q
def width (n : ℕ) := 10000*(1+n)

theorem target_le_iff (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k : ℕ) : target q ≤ k ↔ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q ≤ (2:ℚ)^k := by
 rw [target,Nat.clog_le_iff_le_pow (by decide : 1<2),Nat.ceil_le]
 norm_cast

/-- A nonzero difference of two stored naturals has absolute value at least
one. No positivity of the signed denominator is needed. -/
theorem den_abs_one (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : 1 ≤ |Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value q.den| := by
 rcases lt_or_gt_of_ne q.den_ne with hlt|hgt
 · have hd:(q.den.1:ℚ)+1 ≤ q.den.2:=by exact_mod_cast (show q.den.1+1 ≤ q.den.2 by omega)
   have hs:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value q.den ≤ 0:=by unfold Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value;linarith
   rw [abs_of_nonpos hs]
   unfold Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value
   linarith
 · have hd:(q.den.2:ℚ)+1 ≤ q.den.1:=by exact_mod_cast (show q.den.2+1 ≤ q.den.1 by omega)
   have hs:0 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value q.den:=by unfold Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value;linarith
   rw [abs_of_nonneg hs]
   unfold Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value
   linarith

/-- Bound the interpreted magnitude directly from the actual stored fields.
Cancellation never receives a shorter input allowance. -/
theorem abs_value_bound {n : ℕ} {q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac} (h:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound n q) : |Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q| ≤ (2:ℚ)^n := by
 have h0:(q.num.1:ℚ) ≤ (2:ℚ)^n:=by exact_mod_cast h.1.1
 have h1:(q.num.2:ℚ) ≤ (2:ℚ)^n:=by exact_mod_cast h.1.2
 have hn:|Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value q.num| ≤ (2:ℚ)^n:=by
  unfold Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.value
  apply abs_le.mpr
  constructor <;> linarith [show (0:ℚ) ≤ q.num.1 by positivity,show (0:ℚ) ≤ q.num.2 by positivity]
 rw [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value,abs_div]
 exact (div_le_self (abs_nonneg _) (den_abs_one q)).trans hn

theorem target_bound {n : ℕ} {q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac} (h:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound n q) : target q ≤ n :=
 (target_le_iff q n).2 ((le_abs_self (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q)).trans (abs_value_bound h))

theorem value_bound (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q ≤ (2:ℚ)^(RedundantGridTable.encode q).length :=
 (le_abs_self (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q)).trans (abs_value_bound (ScaledDyadicSqrtData.codec_bound q))

theorem target_le_length (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : target q ≤ (RedundantGridTable.encode q).length :=
 target_bound (ScaledDyadicSqrtData.codec_bound q)

theorem guard_spec (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (s : State) : guard q s=decide ((s.2:ℚ)<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q) := rfl

theorem guard_lt (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (s : State) : guard q s=RedundantOrder.lt (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat s.2) q := by
 simp only [guard,RedundantOrder.lt_spec,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_ofNat]

theorem guard_power_iff (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k : ℕ) : guard q (k,2^k)=true ↔ k<target q := by
 simp only [guard,decide_eq_true_eq,Nat.cast_pow,Nat.cast_ofNat]
 rw [lt_iff_not_ge,←target_le_iff q k]
 exact not_le

theorem trajectory_eq_iterate (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) : trajectory q j=(step q)^[j] seed := rfl
theorem trajectory_zero (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : trajectory q 0=seed := rfl
theorem trajectory_succ (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) : trajectory q (j+1)=step q (trajectory q j) :=
 Function.iterate_succ_apply' _ _ _

theorem trajectory_eq (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) :
 trajectory q j=(min j (target q),2^(min j (target q))) := by
 induction j with
 | zero=>simp [trajectory,seed]
 | succ j ih=>
  rw [trajectory_succ,ih]
  by_cases h:j<target q
  · have hm:min j (target q)=j:=Nat.min_eq_left h.le
    have hm':min (j+1) (target q)=j+1:=Nat.min_eq_left (by omega)
    have hg:guard q (j,2^j)=true:=(guard_power_iff q j).2 h
    simp only [hm,hm',step,hg,↓reduceIte,pow_succ,Nat.mul_comm]
  · have ht:target q ≤ j:=Nat.le_of_not_gt h
    have hm:min j (target q)=target q:=Nat.min_eq_right ht
    have hm':min (j+1) (target q)=target q:=Nat.min_eq_right (by omega)
    have hg:guard q (target q,2^target q)=false:=by
     cases he:guard q (target q,2^target q) with
     | false=>rfl
     | true=>have hh:target q<target q:=(guard_power_iff q (target q)).1 he;omega
    simp only [hm,hm',step,hg,Bool.false_eq_true,↓reduceIte]

theorem terminal_count (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) (h:target q ≤ j) : (trajectory q j).1=target q := by
 rw [trajectory_eq,Nat.min_eq_right h]

theorem trajectory_count_le (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) : (trajectory q j).1 ≤ j := by
 rw [trajectory_eq]
 exact Nat.min_le_left _ _

theorem trajectory_power (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) : (trajectory q j).2=2^((trajectory q j).1) := by
 rw [trajectory_eq]

theorem trajectory_power_pos (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) : 0<(trajectory q j).2 := by
 rw [trajectory_power]
 positivity

theorem target_nonpos (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (h:Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value q ≤ 0) : target q=0 :=
 Nat.eq_zero_of_le_zero ((target_le_iff q 0).2 (h.trans (by norm_num)))

theorem bits_bounds (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) :
 (trajectory q j).1.bits.length ≤ j ∧ (trajectory q j).2.bits.length ≤ j+1 := by
 have hk:=trajectory_count_le q j
 constructor
 · exact (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le _).trans hk
 · rw [trajectory_power,Nat.size_eq_bits_len,Nat.size_pow]
   omega

theorem encode_length (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : ℕ) :
 (encode q (trajectory q j)).length ≤ (RedundantGridTable.encode q).length+4*j+4 := by
 obtain ⟨hk,hp⟩:=bits_bounds q j
 simp only [encode,List.length_append,natBits_length]
 omega

theorem seed_codecfixed (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : encode q seed=RedundantGridTable.encode q++(natBits 0++natBits 1) := rfl

theorem seed_length (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : (encode q seed).length=(RedundantGridTable.encode q).length+4 := by
 simp only [encode,seed,List.length_append,show (natBits 0).length=1 from rfl,show (natBits 1).length=3 from rfl]

theorem component_lengths (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k p : ℕ) :
 (RedundantGridTable.encode q).length ≤ (encode q (k,p)).length ∧
 (natBits k).length ≤ (encode q (k,p)).length ∧ (natBits p).length ≤ (encode q (k,p)).length := by
 simp only [encode,List.length_append]
 omega

theorem increment_length (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k p : ℕ) :
 (natBits (k+1)).length ≤ width (encode q (k,p)).length := by
 have h:=PaidNaturalAffine.output_length 1 1 k
 have hk:=(component_lengths q k p).2.1
 have h1:(natBits 1).length=3:=rfl
 simp only [Nat.one_mul,h1] at h
 unfold width
 omega

theorem double_length (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k p : ℕ) :
 (natBits (2*p)).length ≤ width (encode q (k,p)).length := by
 have h:=PaidNaturalAffine.output_length 2 0 p
 have hp:=(component_lengths q k p).2.2
 have h2:(natBits 2).length=5:=rfl
 have h0:(natBits 0).length=1:=rfl
 simp only [Nat.add_zero,h2,h0] at h
 unfold width
 omega

theorem natural_fraction_length (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k p : ℕ) :
 (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat p)).length ≤ width (encode q (k,p)).length := by
 have hp:=(component_lengths q k p).2.2
 have h0:(natBits 0).length=1:=rfl
 have h1:(natBits 1).length=3:=rfl
 simp only [RedundantGridTable.encode,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat,List.length_append,h0,h1,width]
 omega

theorem compare_input_length (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k p : ℕ) :
 (compareInput q (k,p)).length ≤ width (encode q (k,p)).length := by
 have hn:(RedundantGridTable.encode q).length+(natBits k).length+(natBits p).length=(encode q (k,p)).length:=by
  simp only [encode,List.length_append]
  omega
 have h0:(natBits 0).length=1:=rfl
 have h1:(natBits 1).length=3:=rfl
 simp only [compareInput,RedundantGridTable.encode,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat,List.length_append,h0,h1,width] at hn ⊢
 omega

theorem step_output_length (q : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k p : ℕ) :
 (encode q (step q (k,p))).length ≤ width (encode q (k,p)).length := by
 have hi:=PaidNaturalAffine.output_length 1 1 k
 have hd:=PaidNaturalAffine.output_length 2 0 p
 have h0:(natBits 0).length=1:=rfl
 have h1:(natBits 1).length=3:=rfl
 have h2:(natBits 2).length=5:=rfl
 simp only [Nat.one_mul,Nat.add_zero,h0,h1,h2] at hi hd
 simp only [step]
 split_ifs <;> simp only [encode,List.length_append,width] <;> omega

theorem width_mono {m n : ℕ} (h:m ≤ n) : width m ≤ width n := by unfold width;omega

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ClogCeilData
