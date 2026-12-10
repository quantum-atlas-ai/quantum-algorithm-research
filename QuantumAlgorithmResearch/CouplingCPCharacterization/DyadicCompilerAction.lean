import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicCompilerState
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

/-! # Actual ideal-request action on canonical physical registers

Both target columns and all physical bits are retained. In particular, the
whole default ideal product is identity on padded old rows, not just after
projecting its output or dropping an environment.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Matrix
open scoped Classical

theorem compilerPatternIdeal_action (s q bit a pref old v : ℕ) (hb : bit < s)
    (ha : a < 2^s) (ho : old < 2^s) (hv : v < 2^s) (hp : pref < 2^(s-(bit+1)))
    (A : Matrix Bool Bool ℂ) :
    ApplyGate (patternIdealMatrix (compilerControl s q)
      (compilerOld s q ++ compilerHigh s q bit) (rowPrefixPattern a pref s)
      (compilerWork s q) (compilerOutput s q bit) A) (Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q old v)) =
      if old = a ∧ v >>> (bit+1) = pref then
        ApplyGate (wireGate (compilerWidth s q) (compilerOutput s q bit) A)
          (Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q old v)) else Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q old v) := by
  have hd := compiler_body_nodup s q bit hb
  have ht : (compilerOutput s q bit :: compilerFlag s q ::
      ((List.finRange q).map (compilerLabel s q) ++ compilerWork s q)).Nodup :=
    hd.of_cons.of_cons
  have hct : compilerControl s q ≠ compilerOutput s q bit := fun he => hd.notMem (by simp [he])
  have htw : compilerOutput s q bit ∉ compilerWork s q := fun he => ht.notMem (by simp [he])
  have hw : (compilerOld s q ++ compilerHigh s q bit).length-1 ≤ (compilerWork s q).length := by
    simp only [List.length_append, compilerOld_length, compilerHigh_length, compilerWork_length]
    have h := Nat.le_max_right q (2*s)
    omega
  rw [patternIdealMatrix_action _ _ _ _ _ (compiler_test_nodup s q bit) hct
    (compilerTarget_not_controls s q bit hb) htw hw A _
    (compilerRegister_control s q old v) (compilerRegister_work s q old v),
    compilerPattern_matches s q bit a pref old v ha ho hv hp]
  simp only [decide_eq_true_eq]

theorem prefixOutput_bound (s bit pref : ℕ) (hb : bit < s)
    (hp : pref < 2^(s-(bit+1))) : pref <<< (bit+1) < 2^s := by
  rw [Nat.shiftLeft_eq]
  calc
    _ < 2^(s-(bit+1))*2^(bit+1) := Nat.mul_lt_mul_of_pos_right hp (pow_pos (by decide) _)
    _ = 2^s := by rw [← pow_add]; congr 1; omega

/-- On a real frontier basis state, the selected ideal request produces the
two physical children with the positive coefficients used by the emitter. -/
theorem compilerPrefixRotation_action (s q bit a pref old current : ℕ) (hb : bit < s)
    (ha : a < 2^s) (ho : old < 2^s) (hp : pref < 2^(s-(bit+1)))
    (hc : current < 2^(s-(bit+1))) (p : ℚ) :
    ApplyGate (rowRequestIdeal (compilerControl s q) (compilerWork s q)
      ⟨p, compilerOutput s q bit, compilerOld s q ++ compilerHigh s q bit,
        rowPrefixPattern a pref s⟩) (Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q old (current <<< (bit+1)))) =
      if old = a ∧ current = pref then
        (Real.sqrt (1-(p : ℝ)) : ℂ) • Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q old (Nat.bit false current <<< bit)) +
        (Real.sqrt (p : ℝ) : ℂ) • Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q old (Nat.bit true current <<< bit))
      else Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q old (current <<< (bit+1))) := by
  have hshift : current <<< (bit+1) >>> (bit+1) = current := by
    simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  change ApplyGate (patternIdealMatrix _ _ _ _ _ _) _ = _
  rw [compilerPatternIdeal_action s q bit a pref old _ hb ha ho
    (prefixOutput_bound s bit current hb hc) hp, hshift]
  split
  · rw [applyGate_wireGate_ket, compilerRegister_prefix_target_zero _ _ _ _ _ hb,
      compilerRegister_child _ _ _ _ _ hb false, compilerRegister_child _ _ _ _ _ hb true]
    simp [realRotation, signedRoot, Matrix.mul_apply, PauliX, PauliZ, permMatrix]
  · rfl

/-- The genuine zero-mass skip contributes identity; a live slot contributes
the original probability request. No row amplitude is stored in this data. -/
noncomputable def compilerPrefixIdeal (row : List ℚ) (s q a bit pref : ℕ) :
    Matrix (Reg (compilerWidth s q)) (Reg (compilerWidth s q)) ℂ :=
  match prefixRequest row bit pref with
  | none => 1
  | some p => rowRequestIdeal (compilerControl s q) (compilerWork s q)
      ⟨p, compilerOutput s q bit, compilerOld s q ++ compilerHigh s q bit,
        rowPrefixPattern a pref s⟩

theorem compilerPrefixIdeal_schedule (row : List ℚ) (s q a bit pref : ℕ) :
    rowScheduleIdeal (compilerControl s q) (compilerWork s q)
      ((prefixRequest row bit pref).toList.map (fun p =>
        ⟨p, compilerOutput s q bit, compilerOld s q ++ compilerHigh s q bit,
          rowPrefixPattern a pref s⟩)) = compilerPrefixIdeal row s q a bit pref := by
  cases h : prefixRequest row bit pref <;> simp [compilerPrefixIdeal, h, rowScheduleIdeal]

/-- Exact local frontier splitting, including a zero-parent subtree that is
absent from the actual request list. This is an equality of full vectors. -/
theorem compilerPrefixIdeal_mass (row : List ℚ) (hn : ∀ z ∈ row, 0 ≤ z)
    (s q a bit pref : ℕ) (hb : bit < s) (ha : a < 2^s) (hp : pref < 2^(s-(bit+1))) :
    ApplyGate (compilerPrefixIdeal row s q a bit pref)
      ((Real.sqrt (prefixMass row (bit+1) pref : ℝ) : ℂ) •
        Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q a (pref <<< (bit+1)))) =
      (Real.sqrt (prefixMass row bit (2*pref) : ℝ) : ℂ) •
        Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q a (Nat.bit false pref <<< bit)) +
      (Real.sqrt (prefixMass row bit (2*pref+1) : ℝ) : ℂ) •
        Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q a (Nat.bit true pref <<< bit)) := by
  by_cases hz : prefixMass row (bit+1) pref = 0
  · obtain ⟨hl,hr⟩ := prefixMass_zero_children row hn bit pref hz
    simp [compilerPrefixIdeal, prefixRequest, hz, hl, hr]
  · simp only [compilerPrefixIdeal, prefixRequest, if_neg hz]
    rw [reflectionApplyGate_smul, compilerPrefixRotation_action s q bit a pref a pref hb ha ha hp hp]
    simp only [and_self, ↓reduceIte, smul_add, smul_smul]
    obtain ⟨hl,hr⟩ := prefix_branch_amplitudes row hn bit pref
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hl, hr]

theorem compilerRequest_padding {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (q old v : ℕ) (ho : old < 2^rowAddressBits n) (hv : v < 2^rowAddressBits n)
    (hpad : n ≤ old) (r : RowRotationRequest (compilerWidth (rowAddressBits n) q))
    (hr : r ∈ compilerRequests P π q) :
    ApplyGate (rowRequestIdeal (compilerControl (rowAddressBits n) q)
      (compilerWork (rowAddressBits n) q) r)
      (Qatlib.Foundations.PureStateMath.Ket (compilerRegister (rowAddressBits n) q old v)) =
      Qatlib.Foundations.PureStateMath.Ket (compilerRegister (rowAddressBits n) q old v) := by
  obtain ⟨⟨a,bit,pref,p⟩,hm,rfl⟩ := List.mem_map.mp hr
  have hb := reversePrefixSchedule_bit_lt P π a bit pref p hm
  have hp := reversePrefixSchedule_pref_lt P π a bit pref p hm
  change ApplyGate (patternIdealMatrix (compilerControl (rowAddressBits n) q)
    (compilerOld (rowAddressBits n) q ++ compilerHigh (rowAddressBits n) q bit)
    (rowPrefixPattern a.val pref (rowAddressBits n)) (compilerWork (rowAddressBits n) q)
    (compilerOutput (rowAddressBits n) q bit)
    (realRotation (signedRoot false (1-p)) (signedRoot false p))) _ = _
  rw [compilerPatternIdeal_action (rowAddressBits n) q bit a.val pref old v hb
    (rational_source_old_bound a) ho hv hp,
    if_neg (by rintro ⟨he,_⟩; have ha := a.isLt; omega)]

private theorem rowScheduleIdeal_inactive {N : ℕ} (c : Fin N) (ws : List (Fin N))
    (rs : List (RowRotationRequest N)) (x : Reg N)
    (hi : ∀ r ∈ rs, ApplyGate (rowRequestIdeal c ws r) (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket x) :
    ApplyGate (rowScheduleIdeal c ws rs) (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket x := by
  induction rs with
  | nil => simp [rowScheduleIdeal]
  | cons r rs ih =>
    rw [rowScheduleIdeal, applyGate_mul, hi r (by simp)]
    exact ih (fun t ht => hi t (by simp [ht]))

/-- Every padded old address is fixed by the actual full ideal schedule,
for any bounded output word, including nonzero outputs. -/
theorem denseCompilerIdeal_padding {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (precision old v : ℕ) (ho : old < 2^rowAddressBits n) (hv : v < 2^rowAddressBits n)
    (hpad : n ≤ old) :
    ApplyGate (denseCompilerIdeal P π precision)
      (Qatlib.Foundations.PureStateMath.Ket (compilerRegister (rowAddressBits n) (rowSelectorBits n precision) old v)) =
      Qatlib.Foundations.PureStateMath.Ket (compilerRegister (rowAddressBits n) (rowSelectorBits n precision) old v) :=
  rowScheduleIdeal_inactive _ _ _ _ (compilerRequest_padding P π _ old v ho hv hpad)

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
