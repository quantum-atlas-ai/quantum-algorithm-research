import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCanonical
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open scoped BigOperators

private def arithP (sub : Bool) : Fin 18 → BitStackInstruction 18 4 :=
  if sub then binaryStackSubProgram else binaryStackAddProgram
private def cfg (pc : Fin 18) (xs ys zs : List Bool) : BitStackConfig 18 4 :=
  ⟨pc, ![xs,ys,zs,[]]⟩
private def base (c : Bool) : Fin 18 := if c then 4 else 0
private def lastPC (c : Bool) : Fin 18 := if c then 12 else 13
private def digit (a b c : Bool) : Bool := xor a (xor b c)
private def carry (sub a b c : Bool) : Bool :=
  if sub then ((!a && (b || c)) || (b && c))
  else ((a && b) || (c && (a || b)))
private def sign (sub : Bool) : ℤ := if sub then -1 else 1
private def val (xs : List Bool) : ℤ := binaryLSBValue xs

@[simp] private theorem val_nil : val [] = 0 := rfl
@[simp] private theorem val_cons (b : Bool) (xs : List Bool) :
    val (b::xs) = (b.toNat : ℤ)+2*val xs := by
  simp [val, binaryLSBValue]

private theorem bit_identity (sub a b c : Bool) :
    (a.toNat : ℤ)+sign sub*(b.toNat : ℤ)+sign sub*(c.toNat : ℤ) =
      ((digit a b c).toNat : ℤ)+sign sub*2*((carry sub a b c).toNat : ℤ) := by
  cases sub <;> cases a <;> cases b <;> cases c <;> decide

private theorem upd0 (xs ys zs ws vs : List Bool) :
    Function.update ![xs,ys,zs,ws] (0 : Fin 4) vs = ![vs,ys,zs,ws] := by
  funext i; fin_cases i <;> simp
private theorem upd1 (xs ys zs ws vs : List Bool) :
    Function.update ![xs,ys,zs,ws] (1 : Fin 4) vs = ![xs,vs,zs,ws] := by
  funext i; fin_cases i <;> simp
private theorem upd2 (xs ys zs ws vs : List Bool) :
    Function.update ![xs,ys,zs,ws] (2 : Fin 4) vs = ![xs,ys,vs,ws] := by
  funext i; fin_cases i <;> simp

private theorem run_add (P : Fin 18 → BitStackInstruction 18 4)
    (m n : ℕ) (x : BitStackConfig 18 4) :
    bitStackRun P (m+n) x = bitStackRun P m (bitStackRun P n x) :=
  Function.iterate_add_apply _ m n x

private theorem scan_nil (sub c : Bool) (zs : List Bool) :
    bitStackRun (arithP sub) 2 (cfg (base c) [] [] zs) = cfg (lastPC c) [] [] zs := by
  cases sub <;> cases c <;>
    simp [bitStackRun, Function.iterate_succ_apply, bitStackStep,
      arithP, cfg, base, lastPC, binaryStackAddProgram, binaryStackSubProgram]

private theorem scan_nil_cons (sub c b : Bool) (ys zs : List Bool) :
    bitStackRun (arithP sub) 3 (cfg (base c) [] (b::ys) zs) =
      cfg (base (carry sub false b c)) [] ys (digit false b c :: zs) := by
  cases sub <;> cases c <;> cases b <;>
    simp [bitStackRun, Function.iterate_succ_apply, bitStackStep,
      arithP, cfg, base, digit, carry, binaryStackAddProgram, binaryStackSubProgram, upd1, upd2]

private theorem scan_cons_nil (sub c a : Bool) (xs zs : List Bool) :
    bitStackRun (arithP sub) 3 (cfg (base c) (a::xs) [] zs) =
      cfg (base (carry sub a false c)) xs [] (digit a false c :: zs) := by
  cases sub <;> cases c <;> cases a <;>
    simp [bitStackRun, Function.iterate_succ_apply, bitStackStep,
      arithP, cfg, base, digit, carry, binaryStackAddProgram, binaryStackSubProgram, upd0, upd2]

private theorem scan_cons_cons (sub c a b : Bool) (xs ys zs : List Bool) :
    bitStackRun (arithP sub) 3 (cfg (base c) (a::xs) (b::ys) zs) =
      cfg (base (carry sub a b c)) xs ys (digit a b c :: zs) := by
  cases sub <;> cases c <;> cases a <;> cases b <;>
    simp [bitStackRun, Function.iterate_succ_apply, bitStackStep,
      arithP, cfg, base, digit, carry, binaryStackAddProgram, binaryStackSubProgram,
      upd0, upd1, upd2]

private theorem scan (sub : Bool) (xs ys : List Bool) (c : Bool) (zs : List Bool) :
    ∃ (ds : List Bool) (f : Bool),
      ds.length = max xs.length ys.length ∧
      bitStackRun (arithP sub) (3*max xs.length ys.length+2) (cfg (base c) xs ys zs) =
        cfg (lastPC f) [] [] (ds.reverse ++ zs) ∧
      val ds + sign sub*(2 : ℤ)^ds.length*(f.toNat : ℤ) =
        val xs + sign sub*val ys + sign sub*(c.toNat : ℤ) := by
  induction xs generalizing ys c zs with
  | nil =>
      induction ys generalizing c zs with
      | nil =>
          refine ⟨[], c, by simp, ?_, ?_⟩
          · simpa using scan_nil sub c zs
          · simp
      | cons b ys ih =>
          obtain ⟨ds,f,hl,hr,hv⟩ := ih (carry sub false b c) (digit false b c :: zs)
          refine ⟨digit false b c :: ds, f, ?_, ?_, ?_⟩
          · simp only [List.length_cons, List.length_nil] at *
            omega
          · have ht : 3*max ([] : List Bool).length (b::ys).length+2 =
                (3*max ([] : List Bool).length ys.length+2)+3 := by simp <;> omega
            rw [ht, run_add, scan_nil_cons, hr]
            simp [List.reverse_cons, List.append_assoc]
          · have hb := bit_identity sub false b c
            simp only [Bool.toNat_false, Int.natCast_zero, zero_add] at hb
            simp only [val_nil] at hv
            simp only [val_cons, val_nil, List.length_cons, pow_succ]
            linear_combination 2*hv - hb
  | cons a xs ih =>
      cases ys with
      | nil =>
          obtain ⟨ds,f,hl,hr,hv⟩ := ih [] (carry sub a false c) (digit a false c :: zs)
          refine ⟨digit a false c :: ds, f, ?_, ?_, ?_⟩
          · simp only [List.length_cons, List.length_nil] at *
            omega
          · have ht : 3*max (a::xs).length ([] : List Bool).length+2 =
                (3*max xs.length ([] : List Bool).length+2)+3 := by simp <;> omega
            rw [ht, run_add, scan_cons_nil, hr]
            simp [List.reverse_cons, List.append_assoc]
          · have hb := bit_identity sub a false c
            simp only [Bool.toNat_false, Int.natCast_zero, mul_zero, add_zero] at hb
            simp only [val_nil] at hv
            simp only [val_cons, val_nil, List.length_cons, pow_succ]
            linear_combination 2*hv - hb
      | cons b ys =>
          obtain ⟨ds,f,hl,hr,hv⟩ := ih ys (carry sub a b c) (digit a b c :: zs)
          refine ⟨digit a b c :: ds, f, ?_, ?_, ?_⟩
          · simp only [List.length_cons, List.length_nil] at *
            omega
          · have ht : 3*max (a::xs).length (b::ys).length+2 =
                (3*max xs.length ys.length+2)+3 := by simp only [List.length_cons]; omega
            rw [ht, run_add, scan_cons_cons, hr]
            simp [List.reverse_cons, List.append_assoc]
          · have hb := bit_identity sub a b c
            simp only [val_cons, List.length_cons, pow_succ]
            linear_combination 2*hv - hb

private theorem pad (P : Fin 18 → BitStackInstruction 18 4) (m n : ℕ)
    (x y : BitStackConfig 18 4) (hy : bitStackStep P y = y)
    (he : bitStackRun P n x = y) (hn : n ≤ m) : bitStackRun P m x = y := by
  have hm : m = (m-n)+n := by omega
  rw [hm, run_add, he]
  exact Function.iterate_fixed hy (m-n)

private theorem carry_push (zs : List Bool) :
    bitStackRun binaryStackAddProgram 1 (cfg 12 [] [] zs) = cfg 13 [] [] (true::zs) := by
  simp [bitStackRun, bitStackStep, cfg, binaryStackAddProgram, upd2]

private theorem sub_drain (zs : List Bool) :
    bitStackRun binaryStackSubProgram (zs.length+1) (cfg 12 [] [] zs) =
      binaryStackArithmeticOutput 0 := by
  induction zs with
  | nil => simp [bitStackRun, bitStackStep, cfg, binaryStackSubProgram, binaryStackArithmeticOutput]
  | cons b zs ih =>
      have ht : (b::zs).length+1 = (zs.length+1)+1 := by simp <;> omega
      have hstep : bitStackRun binaryStackSubProgram 1 (cfg 12 [] [] (b::zs)) =
          cfg 12 [] [] zs := by
        cases b <;> simp [bitStackRun, bitStackStep, cfg, binaryStackSubProgram, upd2]
      rw [ht, run_add, hstep, ih]


private theorem output_fixed (sub : Bool) (n : ℕ) :
    bitStackStep (arithP sub) (binaryStackArithmeticOutput n) =
      binaryStackArithmeticOutput n := by cases sub <;> rfl

private theorem add_exec (xs ys : List Bool) :
    bitStackRun binaryStackAddProgram (5*max xs.length ys.length+6)
      (binaryStackArithmeticInput xs ys) =
      binaryStackArithmeticOutput (binaryLSBValue xs+binaryLSBValue ys) := by
  obtain ⟨ds,f,hl,hr,hv⟩ := scan false xs ys false []
  have hr' : bitStackRun binaryStackAddProgram (3*max xs.length ys.length+2)
      (binaryStackArithmeticInput xs ys) = cfg (lastPC f) [] [] ds.reverse := by
    simpa [arithP,base,cfg,binaryStackArithmeticInput] using hr
  have ht : 5*max xs.length ys.length+6 =
      (2*max xs.length ys.length+4)+(3*max xs.length ys.length+2) := by omega
  rw [ht,run_add,hr']
  cases f with
  | false =>
    simp only [sign, Bool.false_eq_true, if_false, Bool.toNat_false,
      Int.natCast_zero, mul_zero, add_zero, one_mul] at hv
    have he : binaryLSBValue ds = binaryLSBValue xs+binaryLSBValue ys := by
      unfold val at hv
      exact_mod_cast hv
    have hc := binary_stack_canonicalize false ds.reverse
    simp only [Bool.false_eq_true, if_false, List.length_reverse, List.reverse_reverse] at hc
    rw [he] at hc
    exact pad _ _ _ _ _ (output_fixed false _) hc (by omega)
  | true =>
    simp only [sign, Bool.false_eq_true, if_false, Bool.toNat_false,
      Bool.toNat_true, Int.natCast_zero, Int.natCast_one, mul_zero, add_zero,
      one_mul, mul_one] at hv
    have he : binaryLSBValue ds+2^ds.length = binaryLSBValue xs+binaryLSBValue ys := by
      unfold val at hv
      exact_mod_cast hv
    have hc := binary_stack_canonicalize false (true::ds.reverse)
    simp only [Bool.false_eq_true, if_false, List.length_cons, List.length_reverse,
      List.reverse_cons, List.reverse_reverse, binary_lsb_value_append_true] at hc
    rw [he] at hc
    change bitStackRun binaryStackAddProgram _ (cfg 12 [] [] ds.reverse) = _
    have ht' : 2*max xs.length ys.length+4 = (2*(ds.length+1)+1)+1 := by omega
    rw [ht',run_add,carry_push]
    exact hc

private theorem sub_exec (xs ys : List Bool) :
    bitStackRun binaryStackSubProgram (5*max xs.length ys.length+3)
      (binaryStackArithmeticInput xs ys) =
      binaryStackArithmeticOutput (binaryLSBValue xs-binaryLSBValue ys) := by
  obtain ⟨ds,f,hl,hr,hv⟩ := scan true xs ys false []
  have hr' : bitStackRun binaryStackSubProgram (3*max xs.length ys.length+2)
      (binaryStackArithmeticInput xs ys) = cfg (lastPC f) [] [] ds.reverse := by
    simpa [arithP,base,cfg,binaryStackArithmeticInput] using hr
  have ht : 5*max xs.length ys.length+3 =
      (2*max xs.length ys.length+1)+(3*max xs.length ys.length+2) := by omega
  rw [ht,run_add,hr']
  cases f with
  | false =>
    simp [sign,val] at hv
    have he : binaryLSBValue ds = binaryLSBValue xs-binaryLSBValue ys := by omega
    have hc := binary_stack_canonicalize true ds.reverse
    simp only [if_true,List.length_reverse,List.reverse_reverse] at hc
    rw [he] at hc
    exact pad _ _ _ _ _ (output_fixed true _) hc (by omega)
  | true =>
    simp [sign,val] at hv
    have hb : (binaryLSBValue ds : ℤ) < (2 : ℤ)^ds.length := by
      exact_mod_cast binary_lsb_value_lt_pow_length ds
    have he : binaryLSBValue xs-binaryLSBValue ys = 0 := by omega
    rw [he]
    exact pad _ _ _ _ _ (output_fixed true 0) (sub_drain ds.reverse) (by simp; omega)

private theorem stored_update (x : BitStackConfig 18 4) (pc : Fin 18)
    (i : Fin 4) (bs : List Bool) :
    bitStackStoredBits (⟨pc, Function.update x.tapes i bs⟩ : BitStackConfig 18 4) +
      (x.tapes i).length = bitStackStoredBits x + bs.length := by
  fin_cases i <;> simp [bitStackStoredBits, Fin.sum_univ_succ] <;> omega

private theorem step_stored (P : Fin 18 → BitStackInstruction 18 4)
    (x : BitStackConfig 18 4) :
    bitStackStoredBits (bitStackStep P x) ≤ bitStackStoredBits x + 1 := by
  cases h : P x.pc with
  | halt => simp [bitStackStep, h]
  | push i b next =>
      have he := stored_update x next i (b::x.tapes i)
      simp only [List.length_cons] at he
      simp only [bitStackStep, h]
      omega
  | pop i empty zero one =>
      cases ht : x.tapes i with
      | nil => simp [bitStackStep, h, ht, bitStackStoredBits]
      | cons b tail =>
          have he := stored_update x (if b then one else zero) i tail
          rw [ht, List.length_cons] at he
          simp only [bitStackStep, h, ht]
          omega

private theorem run_stored (P : Fin 18 → BitStackInstruction 18 4)
    (x : BitStackConfig 18 4) (k : ℕ) :
    bitStackStoredBits (bitStackRun P k x) ≤ bitStackStoredBits x + k := by
  induction k with
  | zero => simp [bitStackRun]
  | succ k ih =>
      have hs := step_stored P (bitStackRun P k x)
      have hh := Nat.add_le_add_right ih 1
      simpa only [bitStackRun, Function.iterate_succ_apply', Nat.add_assoc] using hs.trans hh

/-- Canonical binary addition and saturating subtraction, executed solely by
finite control and single-bit stack instructions, with paid normalization. -/
theorem binary_stack_arithmetic_execution : BinaryStackArithmeticContract := by
  constructor
  · intro xs ys
    dsimp only
    have he := add_exec xs ys
    refine ⟨he, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [he]
      exact binary_lsb_value_bits _
    · rw [he]
      exact Nat.size_eq_bits_len _
    · rw [he]
      change (binaryLSBValue (binaryLSBValue xs+binaryLSBValue ys).bits : ℤ) = _
      rw [binary_lsb_value_bits]
      simp [rawScheduleCall,IntegerDyadicCall.value]
    · rw [he]; rfl
    · intro extra
      exact pad _ _ _ _ _ (output_fixed false _) he (by omega)
    · intro k hk
      have hb := run_stored binaryStackAddProgram (binaryStackArithmeticInput xs ys) k
      have hi : bitStackStoredBits (binaryStackArithmeticInput xs ys) = xs.length+ys.length := by
        simp [bitStackStoredBits,binaryStackArithmeticInput,Fin.sum_univ_succ]
      rw [hi] at hb
      omega
  · intro xs ys
    dsimp only
    have he := sub_exec xs ys
    refine ⟨he, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [he]
      exact binary_lsb_value_bits _
    · rw [he]
      exact Nat.size_eq_bits_len _
    · intro hab
      rw [he]
      change (binaryLSBValue (binaryLSBValue xs-binaryLSBValue ys).bits : ℤ) = _
      rw [binary_lsb_value_bits]
      simp [rawScheduleCall,IntegerDyadicCall.value,Int.ofNat_sub hab]
    · rw [he]; rfl
    · intro extra
      exact pad _ _ _ _ _ (output_fixed true _) he (by omega)
    · intro k hk
      have hb := run_stored binaryStackSubProgram (binaryStackArithmeticInput xs ys) k
      have hi : bitStackStoredBits (binaryStackArithmeticInput xs ys) = xs.length+ys.length := by
        simp [bitStackStoredBits,binaryStackArithmeticInput,Fin.sum_univ_succ]
      rw [hi] at hb
      omega

end QuantumAlgorithmResearch.LCHSCommutatorScaling
