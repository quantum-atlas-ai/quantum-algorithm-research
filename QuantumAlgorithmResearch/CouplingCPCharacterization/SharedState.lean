import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedLayoutNodes
import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicCompilerState
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # Physical states of the actual shared-basis allocation

There is one r-bit system after the s outer bits. Every remaining bit,
including the distinct reflection scratch, is zero in these ideal states.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open scoped Classical

def sharedRegister (s r q outer value : ℕ) : Reg (sharedWidth s r q) :=
  fun w => if w.val < s then outer.testBit w.val
    else if w.val < s+r then value.testBit (w.val-s) else false

theorem sharedRegister_outer (s r q outer value : ℕ) (w : Fin (sharedWidth s r q))
    (hw : w.val < s) : sharedRegister s r q outer value w = outer.testBit w.val := by
  simp [sharedRegister, hw]

theorem sharedRegister_target (s r q outer value bit : ℕ) (hb : bit < r) :
    sharedRegister s r q outer value (sharedTarget s r q bit) = value.testBit bit := by
  simp only [sharedRegister, sharedTarget_val s r q bit hb]
  rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

theorem sharedRegister_aux (s r q outer value : ℕ) (w : Fin (sharedWidth s r q))
    (hw : s+r ≤ w.val) : sharedRegister s r q outer value w = false := by
  simp [sharedRegister, show ¬w.val < s by omega, show ¬w.val < s+r by omega]

theorem sharedRegister_prefix (s r q outer value : ℕ) :
    sharedRegister s r q outer value (sharedPrefix s r q) = false :=
  sharedRegister_aux _ _ _ _ _ _ (by dsimp [sharedPrefix]; omega)

theorem sharedRegister_work (s r q outer value : ℕ) (w : Fin (sharedWidth s r q))
    (hw : w ∈ sharedWork s r q) : sharedRegister s r q outer value w = false := by
  have h := ((sharedSegment_mem _ w).mp hw).1
  exact sharedRegister_aux _ _ _ _ _ _ (by omega)

theorem sharedRegister_system (s r q outer value i : ℕ)
    (hi : i < (sharedSystem s r q).length) :
    sharedRegister s r q outer value (sharedSystem s r q)[i] = value.testBit i := by
  have hi' : i < r := by simpa using hi
  have he : (sharedSystem s r q)[i] = sharedTarget s r q i := by
    rw [sharedTarget, List.getElem?_eq_getElem hi]
    rfl
  rw [he, sharedRegister_target _ _ _ _ _ _ hi']

theorem sharedRegister_high (s r q outer value bit j : ℕ)
    (hj : j < ((sharedSystem s r q).drop (bit+1)).length) :
    sharedRegister s r q outer value ((sharedSystem s r q).drop (bit+1))[j] =
      value.testBit (bit+1+j) := by
  rw [List.getElem_drop, sharedRegister_system]

theorem sharedPattern_matches (s r q outer value bit pref : ℕ)
    (hv : value < 2^r) (hp : pref < 2^(r-(bit+1))) :
    patternMatches ((sharedSystem s r q).drop (bit+1)) pref
      (sharedRegister s r q outer value) = decide (value >>> (bit+1) = pref) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, patternMatches_iff, List.length_drop, sharedSystem_length]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_shiftRight]
    by_cases hj : j < r-(bit+1)
    · have hj' : j < ((sharedSystem s r q).drop (bit+1)).length := by simpa using hj
      simpa only [sharedRegister_high _ _ _ _ _ _ _ hj'] using h j hj
    · have hs : r ≤ bit+1+j := by omega
      have hpw : 2^r ≤ 2^(bit+1+j) := Nat.pow_le_pow_right (by decide) hs
      have hjw : 2^(r-(bit+1)) ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (hv.trans_le hpw), Nat.testBit_lt_two_pow (hp.trans_le hjw)]
  · intro h j hj
    rw [sharedRegister_high]
    exact (Nat.testBit_shiftRight value).symm.trans (congrArg (fun z : ℕ => z.testBit j) h)

theorem sharedSystem_matches (s r q outer value pref : ℕ)
    (hv : value < 2^r) (hp : pref < 2^r) :
    patternMatches (sharedSystem s r q) pref (sharedRegister s r q outer value) =
      decide (value = pref) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, patternMatches_iff, sharedSystem_length]
  simpa only [sharedRegister_system] using bounded_bits_iff value pref r hv hp

private theorem child_bit (bit pref i : ℕ) (b : Bool) :
    (Nat.bit b pref <<< bit).testBit i =
      if i = bit then b else (pref <<< (bit+1)).testBit i := by
  by_cases he : i = bit
  · subst i; simp [Nat.testBit_shiftLeft]
  · by_cases hl : i < bit
    · simp [Nat.testBit_shiftLeft, he, show ¬i ≥ bit by omega, show ¬i ≥ bit+1 by omega]
    · have hs : i-bit = (i-(bit+1))+1 := by omega
      simp only [Nat.testBit_shiftLeft, show i ≥ bit by omega, show i ≥ bit+1 by omega,
        decide_true, Bool.true_and, hs, if_neg he]
      exact Nat.testBit_bit_succ _ _ _

/-- Equality on every physical bit, including the unchanged outer input. -/
theorem sharedRegister_child (s r q outer pref bit : ℕ) (hb : bit < r) (b : Bool) :
    Function.update (sharedRegister s r q outer (pref <<< (bit+1))) (sharedTarget s r q bit) b =
      sharedRegister s r q outer (Nat.bit b pref <<< bit) := by
  funext w
  by_cases he : w = sharedTarget s r q bit
  · subst w
    rw [Function.update_self, sharedRegister_target _ _ _ _ _ _ hb, child_bit]
    simp
  · rw [Function.update_of_ne he]
    unfold sharedRegister
    by_cases hlo : w.val < s
    · simp [hlo]
    · by_cases hhi : w.val < s+r
      · have hn : w.val-s ≠ bit := by
          intro h
          apply he
          apply Fin.ext
          rw [sharedTarget_val _ _ _ _ hb]
          omega
        simp only [if_neg hlo, if_pos hhi, child_bit, if_neg hn]
      · simp [hlo,hhi]

theorem sharedRegister_prefix_target_zero (s r q outer pref bit : ℕ) (hb : bit < r) :
    sharedRegister s r q outer (pref <<< (bit+1)) (sharedTarget s r q bit) = false := by
  rw [sharedRegister_target _ _ _ _ _ _ hb, Nat.testBit_shiftLeft]
  simp

theorem sharedTarget_not_high (s r q bit : ℕ) (hb : bit < r) :
    sharedTarget s r q bit ∉ (sharedSystem s r q).drop (bit+1) := by
  intro hm
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hm
  have hv := congrArg Fin.val he
  rw [List.getElem_drop] at hv
  have hj' : bit+1+j < r := by
    simp only [List.length_drop, sharedSystem_length] at hj
    omega
  have hj'' : bit+1+j < (sharedSystem s r q).length := by simpa using hj'
  have hval : ((sharedSystem s r q)[bit+1+j]).val = s+(bit+1+j) := by
    simp [sharedSystem, sharedSegment]
  rw [hval, sharedTarget_val _ _ _ _ hb] at hv
  omega

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
