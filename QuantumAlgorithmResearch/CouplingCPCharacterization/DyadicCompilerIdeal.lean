import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicCompilerRow
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # The actual default ideal product prepares normalized reverse rows

The same original P/pi drives all requests and all output amplitudes. Other
old rows act identically before and after the selected row. No output-state
or isometry certificate is accepted as input.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Matrix
open scoped Classical

private theorem schedule_fix {N : ℕ} (c : Fin N) (ws : List (Fin N))
    (rs : List (RowRotationRequest N)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N))
    (hi : ∀ r ∈ rs, ApplyGate (rowRequestIdeal c ws r) ψ = ψ) :
    ApplyGate (rowScheduleIdeal c ws rs) ψ = ψ := by
  induction rs with
  | nil => simp [rowScheduleIdeal]
  | cons r rs ih =>
    rw [rowScheduleIdeal, applyGate_mul, hi r (by simp)]
    exact ih (fun t ht => hi t (by simp [ht]))

theorem compilerRow_inactive (row : List ℚ) (s q a old v : ℕ)
    (ha : a < 2^s) (ho : old < 2^s) (hv : v < 2^s) (hne : old ≠ a) :
    ApplyGate (rowScheduleIdeal (compilerControl s q) (compilerWork s q)
      (compilerRowRequests row s q a)) (Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q old v)) =
      Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q old v) := by
  apply schedule_fix
  intro r hr
  obtain ⟨⟨bit,pref,p⟩,hm,rfl⟩ := List.mem_map.mp hr
  have hb := rowPrefixSchedule_bit_lt row s bit pref p hm
  have hp := rowPrefixSchedule_pref_lt row s bit pref p hm
  change ApplyGate (patternIdealMatrix (compilerControl s q)
    (compilerOld s q ++ compilerHigh s q bit) (rowPrefixPattern a pref s)
    (compilerWork s q) (compilerOutput s q bit)
    (realRotation (signedRoot false (1-p)) (signedRoot false p))) _ = _
  rw [compilerPatternIdeal_action s q bit a pref old v hb ha ho hv hp, if_neg (by tauto)]

theorem compilerRow_leaf_inactive (row prepared : List ℚ) (s q a old : ℕ)
    (ha : a < 2^s) (ho : old < 2^s) (hne : old ≠ a) :
    ApplyGate (rowScheduleIdeal (compilerControl s q) (compilerWork s q)
      (compilerRowRequests row s q a)) (compilerFrontier prepared s q old 0) =
      compilerFrontier prepared s q old 0 := by
  rw [compilerFrontier_leaf]
  simp only [ApplyGate, Matrix.mulVec_sum, Matrix.mulVec_smul]
  apply Finset.sum_congr rfl
  intro v hv
  rw [show (rowScheduleIdeal (compilerControl s q) (compilerWork s q)
      (compilerRowRequests row s q a)).mulVec (Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q old v)) =
      Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q old v) from
    compilerRow_inactive row s q a old v ha ho (Finset.mem_range.mp hv) hne]

def compilerRowsRequests {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (q : ℕ) (as : List (Fin n)) : List (RowRotationRequest (compilerWidth (rowAddressBits n) q)) :=
  as.flatMap (fun a => compilerRowRequests (rationalReverseRow P π a) (rowAddressBits n) q a.val)

theorem compilerRequests_rows {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ) (q : ℕ) :
    compilerRequests P π q = compilerRowsRequests P π q (List.finRange n) := by
  simp [compilerRequests, reverseRowRequests, reversePrefixSchedule, compilerRowsRequests,
    compilerRowRequests, compilerHigh, List.map_flatMap, List.map_map, Function.comp_def]

private theorem rows_fix {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ) (q : ℕ)
    (as : List (Fin n)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (compilerWidth (rowAddressBits n) q)))
    (hi : ∀ a ∈ as, ApplyGate (rowScheduleIdeal (compilerControl (rowAddressBits n) q)
      (compilerWork (rowAddressBits n) q)
      (compilerRowRequests (rationalReverseRow P π a) (rowAddressBits n) q a.val)) ψ = ψ) :
    ApplyGate (rowScheduleIdeal (compilerControl (rowAddressBits n) q)
      (compilerWork (rowAddressBits n) q) (compilerRowsRequests P π q as)) ψ = ψ := by
  induction as with
  | nil => simp [compilerRowsRequests, rowScheduleIdeal]
  | cons a as ih =>
    simp only [compilerRowsRequests, List.flatMap_cons]
    rw [rowScheduleIdeal_append, applyGate_mul, hi a (by simp)]
    exact ih (fun b hb => hi b (by simp [hb]))

theorem compilerRows_prepare {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (hP : ∀ a x, 0 ≤ P a x) (hπ : ∀ x, 0 < π x)
    (hstationary : ∀ a, ∑ x, P a x * π x = π a) (q : ℕ)
    (as : List (Fin n)) (hd : as.Nodup) (a : Fin n) (ha : a ∈ as) :
    ApplyGate (rowScheduleIdeal (compilerControl (rowAddressBits n) q)
      (compilerWork (rowAddressBits n) q) (compilerRowsRequests P π q as))
      (Qatlib.Foundations.PureStateMath.Ket (compilerRegister (rowAddressBits n) q a.val 0)) =
      compilerFrontier (rationalReverseRow P π a) (rowAddressBits n) q a.val 0 := by
  induction as with
  | nil => simp at ha
  | cons b as ih =>
    simp only [compilerRowsRequests, List.flatMap_cons]
    rw [rowScheduleIdeal_append, applyGate_mul]
    by_cases he : b = a
    · subst b
      rw [compilerRow_prepares (rationalReverseRow P π a) (rationalReverseRow_nonneg P π hP hπ a)
        _ _ _ (rational_source_old_bound a) (by simpa using rowAddressBits_capacity n)
        (rationalReverseRow_sum P π hπ hstationary a)]
      apply rows_fix
      intro b hb
      apply compilerRow_leaf_inactive _ _ _ _ _ _ (rational_source_old_bound b) (rational_source_old_bound a)
      intro he
      have he' : a = b := Fin.ext he
      exact hd.notMem (he' ▸ hb)
    · rw [compilerRow_inactive _ _ _ _ _ _ (rational_source_old_bound b) (rational_source_old_bound a)
        (by positivity) (by intro h; exact he (Fin.ext h.symm))]
      exact ih hd.of_cons (List.mem_of_ne_of_mem (Ne.symm he) ha)

theorem compilerFrontier_reverseRow {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (q : ℕ) (a : Fin n) :
    compilerFrontier (rationalReverseRow P π a) (rowAddressBits n) q a.val 0 =
      ∑ x : Fin n, (Real.sqrt (rationalReverseEntry P π a x : ℝ) : ℂ) •
        Qatlib.Foundations.PureStateMath.Ket (compilerRegister (rowAddressBits n) q a.val x.val) := by
  rw [compilerFrontier_leaf]
  let f : ℕ → Qatlib.Foundations.PureStateMath.QState (Reg (compilerWidth (rowAddressBits n) q)) := fun x =>
    (Real.sqrt (((rationalReverseRow P π a)[x]?.getD 0 : ℚ) : ℝ) : ℂ) •
      Qatlib.Foundations.PureStateMath.Ket (compilerRegister (rowAddressBits n) q a.val x)
  have hs : ∑ x ∈ Finset.range n, f x = ∑ x ∈ Finset.range (2^rowAddressBits n), f x := by
    apply Finset.sum_subset (Finset.range_mono (rowAddressBits_capacity n))
    intro x _ hx
    have hx' : ¬x < n := by simpa using hx
    simp [f, rationalReverseRow, List.getElem?_ofFn, hx']
  change (∑ x ∈ Finset.range (2^rowAddressBits n), f x) = _
  rw [← hs, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro x _
  simp [f, rationalReverseRow, List.getElem?_ofFn, x.isLt]

/-- The actual full default comparison prepares the positive normalized
reverse row from the original stationary input. Every physical bit remains
in the equality; source padding and the singleton empty word are included. -/
theorem denseCompilerIdeal_reverseRow {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (hP : ∀ a x, 0 ≤ P a x) (hπ : ∀ x, 0 < π x)
    (hstationary : ∀ a, ∑ x, P a x * π x = π a) (precision : ℕ) (a : Fin n) :
    ApplyGate (denseCompilerIdeal P π precision)
      (Qatlib.Foundations.PureStateMath.Ket (compilerRegister (rowAddressBits n) (rowSelectorBits n precision) a.val 0)) =
      ∑ x : Fin n, (Real.sqrt (π x * P a x / π a : ℚ) : ℂ) •
        Qatlib.Foundations.PureStateMath.Ket (compilerRegister (rowAddressBits n) (rowSelectorBits n precision) a.val x.val) := by
  change ApplyGate (rowScheduleIdeal _ _ (compilerRequests P π _)) _ = _
  rw [compilerRequests_rows]
  exact (compilerRows_prepare P π hP hπ hstationary (rowSelectorBits n precision) (List.finRange n)
    (List.nodup_finRange n) a (List.mem_finRange a)).trans
    (compilerFrontier_reverseRow P π (rowSelectorBits n precision) a)

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
