import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCompareModel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic
/-! Execution proofs for the finite-control comparison kernels. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open scoped BigOperators

private def cmpCfg {S : ℕ} (flip : Bool) (pc : Fin S)
    (xs ys zs : List Bool) : BitStackConfig S 3 :=
  ⟨pc, if flip then ![ys,xs,zs] else ![xs,ys,zs]⟩

private theorem upd0 (xs ys zs ws : List Bool) :
    Function.update ![xs,ys,zs] (0 : Fin 3) ws = ![ws,ys,zs] := by
  funext i; fin_cases i <;> simp
private theorem upd1 (xs ys zs ws : List Bool) :
    Function.update ![xs,ys,zs] (1 : Fin 3) ws = ![xs,ws,zs] := by
  funext i; fin_cases i <;> simp
private theorem upd2 (xs ys zs ws : List Bool) :
    Function.update ![xs,ys,zs] (2 : Fin 3) ws = ![xs,ys,ws] := by
  funext i; fin_cases i <;> simp

private theorem run_add {S : ℕ} (P : Fin S → BitStackInstruction S 3)
    (m n : ℕ) (x : BitStackConfig S 3) :
    bitStackRun P (m+n) x = bitStackRun P m (bitStackRun P n x) :=
  Function.iterate_add_apply _ m n x

private structure Ctl (S : ℕ) where
  base : Fin 3 → Fin S
  empty : Fin 3 → Fin S
  zero : Fin 3 → Fin S
  one : Fin 3 → Fin S
  yes : Fin S
  no : Fin S
  halt : Fin S

private structure CtlSpec {S : ℕ} (P : Fin S → BitStackInstruction S 3)
    (c : Ctl S) (flip : Bool) : Prop where
  base : ∀ r, P (c.base r) =
    .pop (if flip then 1 else 0) (c.empty r) (c.zero r) (c.one r)
  empty : ∀ r, P (c.empty r) =
    .pop (if flip then 0 else 1) (if r = 2 then c.no else c.yes) (c.base r) (c.base 1)
  zero : ∀ r, P (c.zero r) =
    .pop (if flip then 0 else 1) (c.base r) (c.base r) (c.base 1)
  one : ∀ r, P (c.one r) =
    .pop (if flip then 0 else 1) (c.base 2) (c.base 2) (c.base r)
  yes : P c.yes = .push 2 true c.halt
  no : P c.no = .push 2 false c.halt
  halt : P c.halt = .halt

private def nextRel (r : Fin 3) (a b : Bool) : Fin 3 :=
  if a then (if b then r else 2) else (if b then 1 else r)

private def cmpResult (r : Fin 3) (xs ys : List Bool) : Bool :=
  decide (2*binaryLSBValue xs + (if r = 2 then 1 else 0) ≤ 2*binaryLSBValue ys)

private theorem result_cons (r : Fin 3) (a b : Bool) (xs ys : List Bool) :
    cmpResult r (a::xs) (b::ys) = cmpResult (nextRel r a b) xs ys := by
  unfold cmpResult
  rw [decide_eq_decide]
  cases a <;> cases b <;> by_cases hr : r = 2 <;>
    simp [binaryLSBValue, nextRel, hr] <;> omega

private theorem result_nil_cons (r : Fin 3) (b : Bool) (ys : List Bool) :
    cmpResult r [] (b::ys) = cmpResult (nextRel r false b) [] ys := by
  simpa only [cmpResult, binaryLSBValue, Bool.toNat_false, mul_zero, zero_add] using
    result_cons r false b [] ys

private theorem result_cons_nil (r : Fin 3) (a : Bool) (xs : List Bool) :
    cmpResult r (a::xs) [] = cmpResult (nextRel r a false) xs [] := by
  simpa only [cmpResult, binaryLSBValue, Bool.toNat_false, mul_zero, zero_add] using
    result_cons r a false xs []

private theorem result_zero (xs ys : List Bool) :
    cmpResult 0 xs ys = decide (binaryLSBValue xs ≤ binaryLSBValue ys) := by
  unfold cmpResult
  rw [decide_eq_decide]
  simp only [show (0 : Fin 3) ≠ 2 by decide, if_false, Nat.add_zero]
  omega

private theorem core_nil {S : ℕ} {P : Fin S → BitStackInstruction S 3}
    {c : Ctl S} {flip : Bool} (h : CtlSpec P c flip) (r : Fin 3) (zs : List Bool) :
    bitStackRun P 3 (cmpCfg flip (c.base r) [] [] zs) =
      cmpCfg flip c.halt [] [] (cmpResult r [] [] :: zs) := by
  cases flip <;> fin_cases r <;>
    simp [bitStackRun, Function.iterate_succ_apply, cmpCfg, bitStackStep,
      h.base, h.empty, h.yes, h.no, cmpResult, binaryLSBValue, upd2]

private theorem core_nil_cons {S : ℕ} {P : Fin S → BitStackInstruction S 3}
    {c : Ctl S} {flip : Bool} (h : CtlSpec P c flip)
    (r : Fin 3) (b : Bool) (ys zs : List Bool) :
    bitStackRun P 2 (cmpCfg flip (c.base r) [] (b::ys) zs) =
      cmpCfg flip (c.base (nextRel r false b)) [] ys zs := by
  cases flip <;> cases b <;>
    simp [bitStackRun, Function.iterate_succ_apply, cmpCfg, bitStackStep,
      h.base, h.empty, nextRel, upd0, upd1]

private theorem core_cons_nil {S : ℕ} {P : Fin S → BitStackInstruction S 3}
    {c : Ctl S} {flip : Bool} (h : CtlSpec P c flip)
    (r : Fin 3) (a : Bool) (xs zs : List Bool) :
    bitStackRun P 2 (cmpCfg flip (c.base r) (a::xs) [] zs) =
      cmpCfg flip (c.base (nextRel r a false)) xs [] zs := by
  cases flip <;> cases a <;>
    simp [bitStackRun, Function.iterate_succ_apply, cmpCfg, bitStackStep,
      h.base, h.zero, h.one, nextRel, upd0, upd1]

private theorem core_cons_cons {S : ℕ} {P : Fin S → BitStackInstruction S 3}
    {c : Ctl S} {flip : Bool} (h : CtlSpec P c flip)
    (r : Fin 3) (a b : Bool) (xs ys zs : List Bool) :
    bitStackRun P 2 (cmpCfg flip (c.base r) (a::xs) (b::ys) zs) =
      cmpCfg flip (c.base (nextRel r a b)) xs ys zs := by
  cases flip <;> cases a <;> cases b <;>
    simp [bitStackRun, Function.iterate_succ_apply, cmpCfg, bitStackStep,
      h.base, h.zero, h.one, nextRel, upd0, upd1]

private theorem core_run {S : ℕ} {P : Fin S → BitStackInstruction S 3}
    {c : Ctl S} {flip : Bool} (h : CtlSpec P c flip)
    (xs ys : List Bool) (r : Fin 3) (zs : List Bool) :
    bitStackRun P (2*max xs.length ys.length+3) (cmpCfg flip (c.base r) xs ys zs) =
      cmpCfg flip c.halt [] [] (cmpResult r xs ys :: zs) := by
  induction xs generalizing ys r with
  | nil =>
      induction ys generalizing r with
      | nil => simpa using core_nil h r zs
      | cons b ys ih =>
          have ht : 2*max ([] : List Bool).length (b::ys).length+3 =
              (2*max ([] : List Bool).length ys.length+3)+2 := by simp; omega
          rw [ht, run_add, core_nil_cons h, ih, result_nil_cons]
  | cons a xs ih =>
      cases ys with
      | nil =>
          have ht : 2*max (a::xs).length ([] : List Bool).length+3 =
              (2*max xs.length ([] : List Bool).length+3)+2 := by simp; omega
          rw [ht, run_add, core_cons_nil h, ih, result_cons_nil]
      | cons b ys =>
          have ht : 2*max (a::xs).length (b::ys).length+3 =
              (2*max xs.length ys.length+3)+2 := by simp only [List.length_cons]; omega
          rw [ht, run_add, core_cons_cons h, ih, result_cons]

private def unsignedCtl : Ctl 15 :=
  ⟨![0,4,8], ![1,5,9], ![2,6,10], ![3,7,11], 12,13,14⟩
private def signedNormalCtl : Ctl 36 :=
  ⟨![0,4,8], ![1,5,9], ![2,6,10], ![3,7,11], 24,25,26⟩
private def signedReverseCtl : Ctl 36 :=
  ⟨![12,16,20], ![13,17,21], ![14,18,22], ![15,19,23], 24,25,26⟩

private theorem unsigned_ctl : CtlSpec binaryUnsignedLeProgram unsignedCtl false := by
  constructor
  all_goals first | (intro r; fin_cases r <;> rfl) | rfl
private theorem signed_normal_ctl : CtlSpec binarySignedLeProgram signedNormalCtl false := by
  constructor
  all_goals first | (intro r; fin_cases r <;> rfl) | rfl
private theorem signed_reverse_ctl : CtlSpec binarySignedLeProgram signedReverseCtl true := by
  constructor
  all_goals first | (intro r; fin_cases r <;> rfl) | rfl

private theorem stored_update {S : ℕ} (x : BitStackConfig S 3) (pc : Fin S)
    (i : Fin 3) (bs : List Bool) :
    bitStackStoredBits (⟨pc, Function.update x.tapes i bs⟩ : BitStackConfig S 3) +
      (x.tapes i).length = bitStackStoredBits x + bs.length := by
  fin_cases i <;> simp [bitStackStoredBits, Fin.sum_univ_succ] <;> omega

private theorem step_stored {S : ℕ} (P : Fin S → BitStackInstruction S 3)
    (x : BitStackConfig S 3) :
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

private theorem run_stored {S : ℕ} (P : Fin S → BitStackInstruction S 3)
    (x : BitStackConfig S 3) (k : ℕ) :
    bitStackStoredBits (bitStackRun P k x) ≤ bitStackStoredBits x + k := by
  induction k with
  | zero => simp [bitStackRun]
  | succ k ih =>
      have hs := step_stored P (bitStackRun P k x)
      have hh := Nat.add_le_add_right ih 1
      simpa only [bitStackRun, Function.iterate_succ_apply', Nat.add_assoc] using hs.trans hh

private theorem unsigned_exec (xs ys : List Bool) :
    bitStackRun binaryUnsignedLeProgram (2*max xs.length ys.length+3)
      (binaryUnsignedLeInput xs ys) = binaryUnsignedLeOutput xs ys := by
  simpa [unsignedCtl, cmpCfg, result_zero, binaryUnsignedLeInput, binaryUnsignedLeOutput] using
    core_run unsigned_ctl xs ys 0 []

private theorem posNum_bits (p : PosNum) :
    binaryLSBValue (posNumLSBBits p) = (p : ℕ) ∧
      (posNumLSBBits p).length = p.natSize := by
  induction p with
  | one => simp [posNumLSBBits, binaryLSBValue, PosNum.natSize]
  | bit0 p ih =>
      simp [posNumLSBBits, binaryLSBValue, PosNum.natSize, ih, PosNum.cast_bit0]
      omega
  | bit1 p ih =>
      simp [posNumLSBBits, binaryLSBValue, PosNum.natSize, ih, PosNum.cast_bit1]
      omega

private theorem unsigned_execution :
    (∀ p : PosNum,
      binaryLSBValue (posNumLSBBits p) = (p : ℕ) ∧
      (posNumLSBBits p).length = p.natSize) ∧
    (∀ xs ys : List Bool,
      let n := 2*max xs.length ys.length+3
      bitStackRun binaryUnsignedLeProgram n (binaryUnsignedLeInput xs ys) =
        binaryUnsignedLeOutput xs ys ∧
      binaryUnsignedLeProgram (binaryUnsignedLeOutput xs ys).pc = .halt ∧
      (∀ extra : ℕ, bitStackRun binaryUnsignedLeProgram (n+extra)
        (binaryUnsignedLeInput xs ys) = binaryUnsignedLeOutput xs ys) ∧
      (∀ k : ℕ, k ≤ n → bitStackStoredBits (bitStackRun binaryUnsignedLeProgram k
        (binaryUnsignedLeInput xs ys)) ≤ 3*(xs.length+ys.length)+3)) := by
  refine ⟨posNum_bits, ?_⟩
  intro xs ys
  dsimp only
  have he := unsigned_exec xs ys
  have hf : bitStackStep binaryUnsignedLeProgram (binaryUnsignedLeOutput xs ys) =
      binaryUnsignedLeOutput xs ys := rfl
  refine ⟨he, rfl, ?_, ?_⟩
  · intro extra
    rw [Nat.add_comm (2*max xs.length ys.length+3) extra, run_add, he]
    exact Function.iterate_fixed hf extra
  · intro k hk
    have hb := run_stored binaryUnsignedLeProgram (binaryUnsignedLeInput xs ys) k
    have hi : bitStackStoredBits (binaryUnsignedLeInput xs ys) = xs.length+ys.length := by
      simp [bitStackStoredBits, binaryUnsignedLeInput, Fin.sum_univ_succ]
    rw [hi] at hb
    omega

private def sCfg (pc : Fin 36) (xs ys zs : List Bool) : BitStackConfig 36 3 :=
  cmpCfg false pc xs ys zs
private def drainLeftPC (b : Bool) : Fin 36 := if b then 32 else 34
private def drainRightPC (b : Bool) : Fin 36 := if b then 33 else 35

private theorem drain_left_nil (b : Bool) (ys zs : List Bool) :
    bitStackRun binarySignedLeProgram 1 (sCfg (drainLeftPC b) [] ys zs) =
      sCfg (drainRightPC b) [] ys zs := by
  cases b <;> simp [bitStackRun, sCfg, cmpCfg, drainLeftPC, drainRightPC,
    bitStackStep, binarySignedLeProgram]
private theorem drain_left_bit (b a : Bool) (xs ys zs : List Bool) :
    bitStackRun binarySignedLeProgram 1 (sCfg (drainLeftPC b) (a::xs) ys zs) =
      sCfg (drainLeftPC b) xs ys zs := by
  cases b <;> cases a <;> simp [bitStackRun, sCfg, cmpCfg, drainLeftPC,
    bitStackStep, binarySignedLeProgram, upd0]
private theorem drain_right_nil (b : Bool) (zs : List Bool) :
    bitStackRun binarySignedLeProgram 2 (sCfg (drainRightPC b) [] [] zs) =
      sCfg 26 [] [] (b::zs) := by
  cases b <;> simp [bitStackRun, Function.iterate_succ_apply, sCfg, cmpCfg,
    drainRightPC, bitStackStep, binarySignedLeProgram, upd2]
private theorem drain_right_bit (b a : Bool) (ys zs : List Bool) :
    bitStackRun binarySignedLeProgram 1 (sCfg (drainRightPC b) [] (a::ys) zs) =
      sCfg (drainRightPC b) [] ys zs := by
  cases b <;> cases a <;> simp [bitStackRun, sCfg, cmpCfg, drainRightPC,
    bitStackStep, binarySignedLeProgram, upd1]

private theorem drain_right (b : Bool) (ys zs : List Bool) :
    bitStackRun binarySignedLeProgram (ys.length+2) (sCfg (drainRightPC b) [] ys zs) =
      sCfg 26 [] [] (b::zs) := by
  induction ys with
  | nil => simpa using drain_right_nil b zs
  | cons a ys ih =>
      have ht : (a::ys).length+2 = (ys.length+2)+1 := by simp <;> omega
      rw [ht, run_add, drain_right_bit, ih]

private theorem drain_left (b : Bool) (xs ys zs : List Bool) :
    bitStackRun binarySignedLeProgram (xs.length+ys.length+3)
      (sCfg (drainLeftPC b) xs ys zs) = sCfg 26 [] [] (b::zs) := by
  induction xs with
  | nil =>
      have ht : ([] : List Bool).length+ys.length+3 = (ys.length+2)+1 := by simp <;> omega
      rw [ht, run_add, drain_left_nil, drain_right]
  | cons a xs ih =>
      have ht : (a::xs).length+ys.length+3 = (xs.length+ys.length+3)+1 := by simp; omega
      rw [ht, run_add, drain_left_bit, ih]

private theorem zero_right_nil (zs : List Bool) :
    bitStackRun binarySignedLeProgram 2 (sCfg 31 [] [] zs) =
      sCfg 26 [] [] (true::zs) := by
  simp [bitStackRun, Function.iterate_succ_apply, sCfg, cmpCfg,
    bitStackStep, binarySignedLeProgram, upd2]
private theorem zero_right_bit (b : Bool) (ys zs : List Bool) :
    bitStackRun binarySignedLeProgram 1 (sCfg 31 [] (b::ys) zs) =
      sCfg (if b then 35 else 31) [] ys zs := by
  cases b <;> simp [bitStackRun, sCfg, cmpCfg, bitStackStep, binarySignedLeProgram, upd1]
private theorem zero_left_nil (ys zs : List Bool) :
    bitStackRun binarySignedLeProgram 1 (sCfg 30 [] ys zs) = sCfg 31 [] ys zs := by
  simp [bitStackRun, sCfg, cmpCfg, bitStackStep, binarySignedLeProgram]
private theorem zero_left_bit (b : Bool) (xs ys zs : List Bool) :
    bitStackRun binarySignedLeProgram 1 (sCfg 30 (b::xs) ys zs) =
      sCfg (if b then 34 else 30) xs ys zs := by
  cases b <;> simp [bitStackRun, sCfg, cmpCfg, bitStackStep, binarySignedLeProgram, upd0]

private theorem zero_right (ys zs : List Bool) :
    bitStackRun binarySignedLeProgram (ys.length+2) (sCfg 31 [] ys zs) =
      sCfg 26 [] [] (decide (binaryLSBValue ys = 0)::zs) := by
  induction ys with
  | nil => simpa [binaryLSBValue] using zero_right_nil zs
  | cons b ys ih =>
      have ht : (b::ys).length+2 = (ys.length+2)+1 := by simp <;> omega
      rw [ht, run_add, zero_right_bit]
      cases b with
      | false => simpa [binaryLSBValue] using ih
      | true => simpa [binaryLSBValue, drainRightPC] using drain_right false ys zs

private theorem zero_left (xs ys zs : List Bool) :
    bitStackRun binarySignedLeProgram (xs.length+ys.length+3) (sCfg 30 xs ys zs) =
      sCfg 26 [] [] (decide (binaryLSBValue xs = 0 ∧ binaryLSBValue ys = 0)::zs) := by
  induction xs with
  | nil =>
      have ht : ([] : List Bool).length+ys.length+3 = (ys.length+2)+1 := by simp <;> omega
      rw [ht, run_add, zero_left_nil, zero_right]
      simp [binaryLSBValue]
  | cons b xs ih =>
      have ht : (b::xs).length+ys.length+3 = (xs.length+ys.length+3)+1 := by simp; omega
      rw [ht, run_add, zero_left_bit]
      cases b with
      | false => simpa [binaryLSBValue] using ih
      | true => simpa [binaryLSBValue, drainLeftPC] using drain_left false xs ys zs

private theorem signed_entry (nx ny : Bool) (xs ys zs : List Bool) :
    bitStackRun binarySignedLeProgram 2 (sCfg 27 (nx::xs) (ny::ys) zs) =
      sCfg (if nx then (if ny then 12 else 32) else (if ny then 30 else 0)) xs ys zs := by
  cases nx <;> cases ny <;>
    simp [bitStackRun, Function.iterate_succ_apply, sCfg, cmpCfg, bitStackStep,
      binarySignedLeProgram, upd0, upd1]

private theorem signed_normal (xs ys zs : List Bool) :
    bitStackRun binarySignedLeProgram (2*max xs.length ys.length+3) (sCfg 0 xs ys zs) =
      sCfg 26 [] [] (decide (binaryLSBValue xs ≤ binaryLSBValue ys)::zs) := by
  simpa [sCfg, cmpCfg, signedNormalCtl, result_zero] using
    core_run signed_normal_ctl xs ys 0 zs
private theorem signed_reverse (xs ys zs : List Bool) :
    bitStackRun binarySignedLeProgram (2*max xs.length ys.length+3) (sCfg 12 xs ys zs) =
      sCfg 26 [] [] (decide (binaryLSBValue ys ≤ binaryLSBValue xs)::zs) := by
  simpa [sCfg, cmpCfg, signedReverseCtl, result_zero, Nat.max_comm] using
    core_run signed_reverse_ctl ys xs 0 zs

private theorem pad_halt {S : ℕ} (P : Fin S → BitStackInstruction S 3)
    (m n : ℕ) (x y : BitStackConfig S 3) (hy : bitStackStep P y = y)
    (he : bitStackRun P n x = y) (hnm : n ≤ m) : bitStackRun P m x = y := by
  have hm : m = (m-n)+n := by omega
  rw [hm, run_add, he]
  exact Function.iterate_fixed hy (m-n)

private theorem signed_exec (nx ny : Bool) (xs ys : List Bool) :
    bitStackRun binarySignedLeProgram (2*max xs.length ys.length+5)
      (binarySignedLeInput nx ny xs ys) = binarySignedLeOutput nx ny xs ys := by
  change bitStackRun binarySignedLeProgram (2*max xs.length ys.length+5)
    (sCfg 27 (nx::xs) (ny::ys) []) = _
  have ht : 2*max xs.length ys.length+5 = (2*max xs.length ys.length+3)+2 := by omega
  rw [ht, run_add, signed_entry]
  cases nx <;> cases ny
  · simpa [binarySignedLeOutput, binarySignedValue, sCfg, cmpCfg] using signed_normal xs ys []
  · have h := pad_halt binarySignedLeProgram (2*max xs.length ys.length+3)
      (xs.length+ys.length+3) (sCfg 30 xs ys [])
      (sCfg 26 [] [] [decide (binaryLSBValue xs = 0 ∧ binaryLSBValue ys = 0)])
      rfl (zero_left xs ys []) (by omega)
    have he : decide (binaryLSBValue xs = 0 ∧ binaryLSBValue ys = 0) =
        decide ((binaryLSBValue xs : ℤ) ≤ -(binaryLSBValue ys : ℤ)) := by
      rw [decide_eq_decide]
      omega
    simpa [binarySignedLeOutput, binarySignedValue, sCfg, cmpCfg, he] using h
  · have h := pad_halt binarySignedLeProgram (2*max xs.length ys.length+3)
      (xs.length+ys.length+3) (sCfg (drainLeftPC true) xs ys []) (sCfg 26 [] [] [true])
      rfl (drain_left true xs ys []) (by omega)
    have hp : binarySignedValue true xs ≤ binarySignedValue false ys := by
      dsimp [binarySignedValue]
      omega
    simpa [binarySignedLeOutput, hp, sCfg, cmpCfg, drainLeftPC] using h
  · simpa [binarySignedLeOutput, binarySignedValue, sCfg, cmpCfg] using signed_reverse xs ys []

private theorem signed_execution :
    ∀ (nx ny : Bool) (xs ys : List Bool),
      let n := 2*max xs.length ys.length+5
      let run := bitStackRun binarySignedLeProgram n (binarySignedLeInput nx ny xs ys)
      run = binarySignedLeOutput nx ny xs ys ∧
      binarySignedLeProgram run.pc = .halt ∧
      (((run.tapes 2).headD false).toNat : ℤ) =
        (rawScheduleCall .testLe (binarySignedValue nx xs) (binarySignedValue ny ys)).value ∧
      (∀ extra : ℕ, bitStackRun binarySignedLeProgram (n+extra)
        (binarySignedLeInput nx ny xs ys) = binarySignedLeOutput nx ny xs ys) ∧
      (∀ k : ℕ, k ≤ n → bitStackStoredBits (bitStackRun binarySignedLeProgram k
        (binarySignedLeInput nx ny xs ys)) ≤ 3*(xs.length+ys.length)+7) := by
  intro nx ny xs ys
  dsimp only
  have he := signed_exec nx ny xs ys
  have hf : bitStackStep binarySignedLeProgram (binarySignedLeOutput nx ny xs ys) =
      binarySignedLeOutput nx ny xs ys := rfl
  refine ⟨he, ?_, ?_, ?_, ?_⟩
  · rw [he]
    rfl
  · rw [he]
    by_cases hc : binarySignedValue nx xs ≤ binarySignedValue ny ys <;>
      simp [binarySignedLeOutput, rawScheduleCall, IntegerDyadicCall.value, hc]
  · intro extra
    rw [Nat.add_comm (2*max xs.length ys.length+5) extra, run_add, he]
    exact Function.iterate_fixed hf extra
  · intro k hk
    have hb := run_stored binarySignedLeProgram (binarySignedLeInput nx ny xs ys) k
    have hi : bitStackStoredBits (binarySignedLeInput nx ny xs ys) =
        xs.length+ys.length+2 := by
      simp [bitStackStoredBits, binarySignedLeInput, Fin.sum_univ_succ]
      omega
    rw [hi] at hb
    omega


theorem binary_stack_comparison_execution :
  ((∀ p : PosNum,
    binaryLSBValue (posNumLSBBits p) = (p : ℕ) ∧
    (posNumLSBBits p).length = p.natSize) ∧
  (∀ (xs ys : List Bool),
    let n := 2 * max xs.length ys.length + 3
    bitStackRun binaryUnsignedLeProgram n (binaryUnsignedLeInput xs ys) =
      binaryUnsignedLeOutput xs ys ∧
    binaryUnsignedLeProgram (binaryUnsignedLeOutput xs ys).pc = .halt ∧
    (∀ extra : ℕ,
      bitStackRun binaryUnsignedLeProgram (n + extra) (binaryUnsignedLeInput xs ys) =
        binaryUnsignedLeOutput xs ys) ∧
    (∀ k : ℕ, k ≤ n →
      bitStackStoredBits (bitStackRun binaryUnsignedLeProgram k
        (binaryUnsignedLeInput xs ys)) ≤ 3 * (xs.length + ys.length) + 3))) ∧
  (∀ (nx ny : Bool) (xs ys : List Bool),
    let n := 2 * max xs.length ys.length + 5
    let run := bitStackRun binarySignedLeProgram n (binarySignedLeInput nx ny xs ys)
    run = binarySignedLeOutput nx ny xs ys ∧
    binarySignedLeProgram run.pc = .halt ∧
    (((run.tapes 2).headD false).toNat : ℤ) =
      (rawScheduleCall .testLe (binarySignedValue nx xs) (binarySignedValue ny ys)).value ∧
    (∀ extra : ℕ,
      bitStackRun binarySignedLeProgram (n + extra) (binarySignedLeInput nx ny xs ys) =
        binarySignedLeOutput nx ny xs ys) ∧
    (∀ k : ℕ, k ≤ n →
      bitStackStoredBits (bitStackRun binarySignedLeProgram k
        (binarySignedLeInput nx ny xs ys)) ≤ 3 * (xs.length + ys.length) + 7)) := by
  exact ⟨unsigned_execution, signed_execution⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling
