import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicCompiler
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # Canonical physical data states and actual pattern selection

The old row and output occupy the original compiler's two address blocks.
All auxiliary bits are zero. Pattern selection is proved on these concrete
registers, rather than supplied as an ideal-output certificate.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open scoped Classical

/-- A physical basis register in the actual dependent-width allocation. -/
def compilerRegister (s q a v : ℕ) : Reg (compilerWidth s q) :=
  fun w => if w.val < s then a.testBit w.val
    else if w.val < 2*s then v.testBit (w.val-s) else false

theorem compilerRegister_old (s q a v i : ℕ) (hi : i < (compilerOld s q).length) :
    compilerRegister s q a v (compilerOld s q)[i] = a.testBit i := by
  have hi' : i < s := by simpa using hi
  have hv : ((compilerOld s q)[i]).val = i := by
    change ((List.ofFn (fun j : Fin s =>
      (⟨0+j.val, by unfold compilerWidth; omega⟩ : Fin (compilerWidth s q))))[i]).val = i
    simp
  simp [compilerRegister, hv, hi']

theorem compilerRegister_output (s q a v i : ℕ) (hi : i < s) :
    compilerRegister s q a v (compilerOutput s q i) = v.testBit i := by
  simp only [compilerRegister, compilerOutput_val s q i hi]
  rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

theorem compilerRegister_aux (s q a v : ℕ) (w : Fin (compilerWidth s q))
    (hw : 2*s ≤ w.val) : compilerRegister s q a v w = false := by
  simp [compilerRegister, show ¬w.val < s by omega, show ¬w.val < 2*s by omega]

theorem compilerRegister_control (s q a v : ℕ) :
    compilerRegister s q a v (compilerControl s q) = false :=
  compilerRegister_aux _ _ _ _ _ (by dsimp [compilerControl]; omega)

theorem compilerRegister_work (s q a v : ℕ) (w : Fin (compilerWidth s q))
    (hw : w ∈ compilerWork s q) : compilerRegister s q a v w = false := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
  exact compilerRegister_aux _ _ _ _ _ (by dsimp; omega)

theorem compilerHigh_length (s q bit : ℕ) :
    (compilerHigh s q bit).length = s-(bit+1) := by
  simp [compilerHigh]

theorem compilerRegister_high (s q a v bit j : ℕ)
    (hj : j < (compilerHigh s q bit).length) :
    compilerRegister s q a v (compilerHigh s q bit)[j] = v.testBit (bit+1+j) := by
  have hj' : bit+1+j < s := by rw [compilerHigh_length] at hj; omega
  simp only [compilerHigh, List.getElem_map, List.getElem_drop, List.getElem_range]
  exact compilerRegister_output _ _ _ _ _ hj'

theorem patternMatches_iff {N : ℕ} (cs : List (Fin N)) (v : ℕ) (x : Reg N) :
    patternMatches cs v x = true ↔ ∀ i (hi : i < cs.length), x cs[i] = v.testBit i := by
  simp [patternMatches, List.all_eq_true, List.forall_mem_iff_getElem,
    List.length_zipIdx, List.getElem_zipIdx]

/-- Position s+j in the control list is physical output s+bit+1+j. -/
theorem compilerPattern_bits (s q bit a pref old v : ℕ) (ha : a < 2^s) :
    patternMatches (compilerOld s q ++ compilerHigh s q bit) (rowPrefixPattern a pref s)
      (compilerRegister s q old v) = true ↔
    (∀ i < s, old.testBit i = a.testBit i) ∧
    (∀ j < s-(bit+1), v.testBit (bit+1+j) = pref.testBit j) := by
  rw [patternMatches_iff]
  constructor
  · intro h
    constructor
    · intro i hi
      have hi' : i < (compilerOld s q).length := by simpa using hi
      have he := h i (by simp only [List.length_append, compilerOld_length, compilerHigh_length]; omega)
      rw [List.getElem_append_left hi', compilerRegister_old, rowPrefixPattern_low _ _ _ _ hi] at he
      exact he
    · intro j hj
      have hs : (compilerOld s q).length ≤ s+j := by simp
      have he := h (s+j) (by simp only [List.length_append, compilerOld_length, compilerHigh_length]; omega)
      rw [List.getElem_append_right hs] at he
      simp only [compilerOld_length, Nat.add_sub_cancel_left] at he
      rw [compilerRegister_high, rowPrefixPattern_high _ _ _ _ ha] at he
      exact he
  · rintro ⟨hl,hh⟩ i hi
    by_cases his : i < s
    · have hi' : i < (compilerOld s q).length := by simpa using his
      rw [List.getElem_append_left hi', compilerRegister_old, rowPrefixPattern_low _ _ _ _ his]
      exact hl i his
    · have hs : (compilerOld s q).length ≤ i := by simp; omega
      rw [List.getElem_append_right hs]
      simp only [compilerOld_length]
      rw [compilerRegister_high]
      have hi' : i-s < s-(bit+1) := by
        simp only [List.length_append, compilerOld_length, compilerHigh_length] at hi
        omega
      have he := hh (i-s) hi'
      have hsi : s+(i-s) = i := by omega
      rw [← hsi, rowPrefixPattern_high _ _ _ _ ha]
      simpa only [Nat.add_sub_cancel_left] using he

theorem bounded_bits_iff (a b s : ℕ) (ha : a < 2^s) (hb : b < 2^s) :
    (∀ i < s, a.testBit i = b.testBit i) ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < s
    · exact h i hi
    · have hp : 2^s ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (ha.trans_le hp), Nat.testBit_lt_two_pow (hb.trans_le hp)]
  · rintro rfl; simp

/-- Exact old-row and high-prefix selection, with no truncated address alias. -/
theorem compilerPattern_matches (s q bit a pref old v : ℕ)
    (ha : a < 2^s) (ho : old < 2^s) (hv : v < 2^s) (hp : pref < 2^(s-(bit+1))) :
    patternMatches (compilerOld s q ++ compilerHigh s q bit) (rowPrefixPattern a pref s)
      (compilerRegister s q old v) = decide (old = a ∧ v >>> (bit+1) = pref) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [compilerPattern_bits _ _ _ _ _ _ _ ha, bounded_bits_iff old a s ho ha]
  apply and_congr_right
  intro _
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_shiftRight]
    by_cases hj : j < s-(bit+1)
    · exact h j hj
    · have hs : s ≤ bit+1+j := by omega
      have hpw : 2^s ≤ 2^(bit+1+j) := Nat.pow_le_pow_right (by decide) hs
      have hjw : 2^(s-(bit+1)) ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (hv.trans_le hpw), Nat.testBit_lt_two_pow (hp.trans_le hjw)]
  · intro h j _
    exact (Nat.testBit_shiftRight v).symm.trans (congrArg (fun z : ℕ => z.testBit j) h)

theorem rowPrefixSchedule_pref_lt (row : List ℚ) (s bit pref : ℕ) (p : ℚ)
    (h : (bit,pref,p) ∈ rowPrefixSchedule row s) : pref < 2^(s-(bit+1)) := by
  simp only [rowPrefixSchedule, List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨level,hl,j,hj,he⟩ := h
  have hl' := List.mem_range.mp hl
  have hj' := List.mem_range.mp hj
  cases hr : prefixRequest row (s-level-1) j with
  | none => simp [hr] at he
  | some r =>
    simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    have heq : s-(s-level-1+1) = level := by omega
    simpa only [heq] using hj'

theorem reversePrefixSchedule_pref_lt {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (a : Fin n) (bit pref : ℕ) (p : ℚ) (h : (a,bit,pref,p) ∈ reversePrefixSchedule P π) :
    pref < 2^(rowAddressBits n-(bit+1)) := by
  simp only [reversePrefixSchedule, List.mem_flatMap, List.mem_map] at h
  obtain ⟨b,_,⟨i,j,r⟩,hr,he⟩ := h
  simp only [Prod.mk.injEq] at he
  rcases he with ⟨rfl,rfl,rfl,rfl⟩
  exact rowPrefixSchedule_pref_lt _ _ _ _ _ hr

private theorem child_testBit (bit pref i : ℕ) (b : Bool) :
    (Nat.bit b pref <<< bit).testBit i =
      if i = bit then b else (pref <<< (bit+1)).testBit i := by
  by_cases he : i = bit
  · subst i
    simp [Nat.testBit_shiftLeft]
  · by_cases hl : i < bit
    · simp [Nat.testBit_shiftLeft, he, show ¬i ≥ bit by omega, show ¬i ≥ bit+1 by omega]
    · have hi : bit < i := by omega
      have hs : i-bit = (i-(bit+1))+1 := by omega
      simp only [Nat.testBit_shiftLeft, show i ≥ bit by omega, show i ≥ bit+1 by omega,
        decide_true, Bool.true_and, hs, if_neg he]
      exact Nat.testBit_bit_succ _ _ _

/-- Updating the actual output wire produces the literal two child words.
This is a complete physical-register equality, including every auxiliary bit. -/
theorem compilerRegister_child (s q a pref bit : ℕ) (hb : bit < s) (b : Bool) :
    Function.update (compilerRegister s q a (pref <<< (bit+1))) (compilerOutput s q bit) b =
      compilerRegister s q a (Nat.bit b pref <<< bit) := by
  funext w
  by_cases he : w = compilerOutput s q bit
  · subst w
    rw [Function.update_self, compilerRegister_output _ _ _ _ _ hb, child_testBit]
    simp
  · rw [Function.update_of_ne he]
    unfold compilerRegister
    by_cases hlo : w.val < s
    · simp [hlo]
    · by_cases hhi : w.val < 2*s
      · have hn : w.val-s ≠ bit := by
          intro h
          apply he
          apply Fin.ext
          rw [compilerOutput_val _ _ _ hb]
          omega
        simp only [if_neg hlo, if_pos hhi, child_testBit, if_neg hn]
      · simp [hlo,hhi]

theorem compilerRegister_prefix_target_zero (s q a pref bit : ℕ) (hb : bit < s) :
    compilerRegister s q a (pref <<< (bit+1)) (compilerOutput s q bit) = false := by
  rw [compilerRegister_output _ _ _ _ _ hb, Nat.testBit_shiftLeft]
  simp

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
