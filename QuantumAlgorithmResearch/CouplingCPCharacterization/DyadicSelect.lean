import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicSelectPhase
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # The actual compute / signed branch / paid native uncompute

An interval is computed by XOR of the two actual threshold words. Native
inverse words, rather than a free inverse gate, uncompute the flag. The
theorem keeps the complete physical basis vector and the branch's sign.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 1000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord

private theorem value_update {q N : ℕ} (label : Fin q → Fin N) (x : Reg N)
    (wire : Fin N) (b : Bool) (hw : ∀ i, label i ≠ wire) :
    labelValue label (Function.update x wire b) = labelValue label x := by
  have he : (fun i : Fin q => Function.update x wire b (label i)) = fun i => x (label i) :=
    funext (fun i => Function.update_of_ne (hw i) b x)
  unfold labelValue
  rw [he]

private theorem flag_outside {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (ws : List (Fin N)) (hd : (flag :: ((List.finRange q).map label ++ ws)).Nodup) :
    ∀ i, label i ≠ flag := by
  intro i he
  apply hd.notMem
  exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, he⟩)

private theorem update_clean {N : ℕ} (flag : Fin N) (ws : List (Fin N))
    (hn : flag ∉ ws) (x : Reg N) (b : Bool) (hc : ∀ w ∈ ws, x w = false) :
    ∀ w ∈ ws, Function.update x flag b w = false := by
  intro w hm
  have hne : w ≠ flag := by intro he; subst w; exact hn hm
  rw [Function.update_of_ne hne, hc w hm]

/-- Actual native-inverse comparator has the same XOR on clean work, for
arbitrary flag input. The matrix-adjoint bridge supplies its paid inverse. -/
theorem inverseComparatorCode_action {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag : Fin N) (ws : List (Fin N))
    (hd : (flag :: ((List.finRange q).map label ++ ws)).Nodup) (hw : q - 1 ≤ ws.length)
    (n : ℕ) (hn : n ≤ 2 ^ q) (x : Reg N) (hc : ∀ w ∈ ws, x w = false) :
    ApplyGate (finiteCodeWordMatrix N (inverseComparatorCode label flag ws n)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x flag (x flag ^^ decide (labelValue label x < n))) := by
  let y := Function.update x flag (x flag ^^ decide (labelValue label x < n))
  have hnw : flag ∉ ws := fun hm => hd.notMem (List.mem_append_right _ hm)
  have clean := update_clean flag ws hnw x (x flag ^^ decide (labelValue label x < n)) hc
  have hy := comparatorCode_action label hinj flag ws hd hw n hn y clean
  rw [finite_phase_word_run] at hy
  have hv : labelValue label y = labelValue label x := value_update label x flag _ (flag_outside label flag ws hd)
  have hy' : ApplyGate (finiteCodeWordMatrix N (comparatorCode label flag ws n)) (Qatlib.Foundations.PureStateMath.Ket y) =
      Qatlib.Foundations.PureStateMath.Ket x := by simpa [hv, y] using hy
  have hl := comparatorCode_legal label flag ws hd hw n
  have cancel := (finite_gate_word_paid_adjoint_semantics N (comparatorCode label flag ws n)
    (Qatlib.Foundations.PureStateMath.Ket y) hl).2.2.1
  rw [finite_phase_word_run, finiteWordMatrix_append, applyGate_mul,
    finiteWordMatrix_adjoint N _ hl, ← inverseComparatorCode_matrix label flag ws hd hw n, hy'] at cancel
  exact cancel

def intervalBit {q N : ℕ} (label : Fin q → Fin N) (lo hi : ℕ) (x : Reg N) : Bool :=
  decide (lo ≤ labelValue label x ∧ labelValue label x < hi)

def intervalCompute {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (ws : List (Fin N)) (lo hi : ℕ) : List FiniteGateCode :=
  comparatorCode label flag ws hi ++ comparatorCode label flag ws lo

def intervalUncompute {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (ws : List (Fin N)) (lo hi : ℕ) : List FiniteGateCode :=
  inverseComparatorCode label flag ws lo ++ inverseComparatorCode label flag ws hi

private theorem interval_xor (v lo hi : ℕ) (hh : lo ≤ hi) (b : Bool) :
    ((b ^^ decide (v < hi)) ^^ decide (v < lo)) = (b ^^ decide (lo ≤ v ∧ v < hi)) := by
  by_cases hl : v < lo
  · have ht : v < hi := lt_of_lt_of_le hl hh
    have hn : ¬lo ≤ v := not_le_of_gt hl
    simp [hl, ht, hn]
  · have hn : lo ≤ v := Nat.le_of_not_gt hl
    by_cases ht : v < hi <;> simp [hl, ht, hn]

theorem intervalCompute_action {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag : Fin N) (ws : List (Fin N))
    (hd : (flag :: ((List.finRange q).map label ++ ws)).Nodup) (hw : q - 1 ≤ ws.length)
    (lo hi : ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ 2 ^ q)
    (x : Reg N) (hc : ∀ w ∈ ws, x w = false) :
    ApplyGate (finiteCodeWordMatrix N (intervalCompute label flag ws lo hi)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x flag (x flag ^^ intervalBit label lo hi x)) := by
  have hfirst := comparatorCode_action label hinj flag ws hd hw hi hhi x hc
  rw [finite_phase_word_run] at hfirst
  let b := x flag ^^ decide (labelValue label x < hi)
  have hnw : flag ∉ ws := fun hm => hd.notMem (List.mem_append_right _ hm)
  have hsecond := comparatorCode_action label hinj flag ws hd hw lo (hlh.trans hhi)
    (Function.update x flag b) (update_clean flag ws hnw x b hc)
  rw [finite_phase_word_run] at hsecond
  rw [intervalCompute, finiteWordMatrix_append, applyGate_mul, hfirst, hsecond]
  simp only [Function.update_self, Function.update_idem,
    value_update label x flag b (flag_outside label flag ws hd)]
  rw [show b = (x flag ^^ decide (labelValue label x < hi)) from rfl,
    interval_xor _ lo hi hlh]
  rfl

theorem intervalUncompute_action {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag : Fin N) (ws : List (Fin N))
    (hd : (flag :: ((List.finRange q).map label ++ ws)).Nodup) (hw : q - 1 ≤ ws.length)
    (lo hi : ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ 2 ^ q)
    (x : Reg N) (hc : ∀ w ∈ ws, x w = false) :
    ApplyGate (finiteCodeWordMatrix N (intervalUncompute label flag ws lo hi)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x flag (x flag ^^ intervalBit label lo hi x)) := by
  have hfirst := inverseComparatorCode_action label hinj flag ws hd hw lo (hlh.trans hhi) x hc
  let b := x flag ^^ decide (labelValue label x < lo)
  have hnw : flag ∉ ws := fun hm => hd.notMem (List.mem_append_right _ hm)
  have hsecond := inverseComparatorCode_action label hinj flag ws hd hw hi hhi
    (Function.update x flag b) (update_clean flag ws hnw x b hc)
  rw [intervalUncompute, finiteWordMatrix_append, applyGate_mul, hfirst, hsecond]
  simp only [Function.update_self, Function.update_idem,
    value_update label x flag b (flag_outside label flag ws hd)]
  have hxor : ((x flag ^^ decide (labelValue label x < lo)) ^^ decide (labelValue label x < hi)) =
      ((x flag ^^ decide (labelValue label x < hi)) ^^ decide (labelValue label x < lo)) := by
    simp only [Bool.xor_assoc, Bool.xor_comm (decide (labelValue label x < lo))]
  rw [show b = (x flag ^^ decide (labelValue label x < lo)) from rfl, hxor,
    interval_xor _ lo hi hlh]
  rfl

/-- One literal nonempty signed interval in `rotation_word` SELECT. Empty
source intervals are skipped by its caller, as in the Python emitter. -/
def signedIntervalCode {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (lo hi : ℕ) (kind : Fin 4) : List FiniteGateCode :=
  if kind.val = 0 ∨ lo = hi then [] else
    intervalCompute label flag ws lo hi ++ phaseCode flag target kind ++ intervalUncompute label flag ws lo hi

/-- Exact full physical amplitudes and restored flag/work; the target's
relative J-sign survives, even when interval membership is coherent. -/
theorem signedIntervalCode_action {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag target : Fin N) (ws : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (lo hi : ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ 2 ^ q)
    (kind : Fin 4) (x : Reg N) (hf : x flag = false) (hc : ∀ w ∈ ws, x w = false) :
    ApplyGate (finiteCodeWordMatrix N (signedIntervalCode label flag target ws lo hi kind)) (Qatlib.Foundations.PureStateMath.Ket x) =
      phaseSign kind (intervalBit label lo hi x) (x target) •
        Qatlib.Foundations.PureStateMath.Ket (Function.update x target (x target ^^ (decide (2 ≤ kind.val) && intervalBit label lo hi x))) := by
  by_cases skip : kind.val = 0 ∨ lo = hi
  · rcases skip with hk | he
    · have hk' : kind = 0 := Fin.ext hk
      subst kind
      simp [signedIntervalCode, phaseSign, finiteCodeWordMatrix, applyGate_one]
    · subst hi
      have hn : ¬(lo ≤ labelValue label x ∧ labelValue label x < lo) := by omega
      simp [signedIntervalCode, intervalBit, hn, phaseSign, finiteCodeWordMatrix, applyGate_one]
  ·
    have hft : flag ≠ target := by intro h; subst flag; exact hd.notMem (by simp)
    have hfo := flag_outside label flag ws hd.of_cons
    have hto : ∀ i, label i ≠ target := by
      intro i he
      exact hd.notMem (by simp [List.mem_map.mpr ⟨i, List.mem_finRange i, he⟩])
    have hfn : flag ∉ ws := fun hm => hd.of_cons.notMem (List.mem_append_right _ hm)
    have htn : target ∉ ws := fun hm => hd.notMem (by simp [hm])
    let bit := intervalBit label lo hi x
    let pre := Function.update x flag bit
    let out := x target ^^ (decide (2 ≤ kind.val) && bit)
    let after := Function.update pre target out
    have hcompute := intervalCompute_action label hinj flag ws hd.of_cons hw lo hi hlh hhi x hc
    simp only [hf, Bool.false_xor] at hcompute
    have hphase := phaseCode_action flag target hft kind pre
    have hclean : ∀ w ∈ ws, after w = false :=
      update_clean target ws htn pre out (update_clean flag ws hfn x bit hc)
    have hvalue : intervalBit label lo hi after = bit := by
      dsimp [intervalBit, after, pre, bit]
      rw [value_update label _ target out hto, value_update label x flag _ hfo]
    have huncompute := intervalUncompute_action label hinj flag ws hd.of_cons hw lo hi hlh hhi after hclean
    have hrestore : Function.update after flag (after flag ^^ intervalBit label lo hi after) =
        Function.update x target out := by
      rw [hvalue]
      ext w
      by_cases hwt : w = target
      · subst w; simp [after, pre, Function.update, Ne.symm hft]
      · by_cases hwf : w = flag
        · subst w; simp [after, pre, Function.update, hft, hf]
        · simp [after, pre, Function.update, hwt, hwf]
    rw [hrestore] at huncompute
    have hphase' : ApplyGate (finiteCodeWordMatrix N (phaseCode flag target kind)) (Qatlib.Foundations.PureStateMath.Ket pre) =
        phaseSign kind bit (x target) • Qatlib.Foundations.PureStateMath.Ket after := by
      simpa [pre, after, out, Function.update, hft, Ne.symm hft] using hphase
    rw [signedIntervalCode, if_neg skip, finiteWordMatrix_append, finiteWordMatrix_append, applyGate_mul,
      applyGate_mul, hcompute, hphase', reflectionApplyGate_smul, huncompute]

theorem signedIntervalCode_legal {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (lo hi : ℕ) (kind : Fin 4) :
    finiteWordLegal N (signedIntervalCode label flag target ws lo hi kind) = true := by
  have hft : flag ≠ target := by intro h; subst flag; exact hd.notMem (by simp)
  have hh := comparatorCode_legal label flag ws hd.of_cons hw hi
  have hl := comparatorCode_legal label flag ws hd.of_cons hw lo
  have ih := inverseComparatorCode_legal label flag ws hd.of_cons hw hi
  have il := inverseComparatorCode_legal label flag ws hd.of_cons hw lo
  have hp := phaseCode_legal flag target hft kind
  unfold signedIntervalCode
  split
  · rfl
  · simpa only [intervalCompute, intervalUncompute, finiteWordLegal, List.all_append,
      Bool.and_eq_true] using And.intro (And.intro (And.intro hh hl) hp) (And.intro il ih)

def signedIntervalCost {q N : ℕ} (label : Fin q → Fin N) (lo hi : ℕ) (kind : Fin 4) : ℕ :=
  if kind.val = 0 ∨ lo = hi then 0 else
    2 * (comparatorCost label lo + comparatorCost label hi) + phaseCost kind

theorem signedIntervalCode_length {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (hw : q - 1 ≤ ws.length) (lo hi : ℕ) (kind : Fin 4) :
    (signedIntervalCode label flag target ws lo hi kind).length = signedIntervalCost label lo hi kind := by
  unfold signedIntervalCode signedIntervalCost
  split
  · rfl
  · simp only [intervalCompute, intervalUncompute, List.length_append,
      comparatorCode_length label flag ws hw, inverseComparatorCode_length label flag ws hw,
      phaseCode_length]
    omega

theorem signedIntervalCost_le {q N : ℕ} (label : Fin q → Fin N) (lo hi : ℕ) (kind : Fin 4) :
    signedIntervalCost label lo hi kind ≤ 4 * (1 + q * (32 * q + 1)) + 8 := by
  have hl := comparatorCost_le label lo
  have hh := comparatorCost_le label hi
  have hp : phaseCost kind ≤ 8 := by fin_cases kind <;> decide
  unfold signedIntervalCost
  split_ifs <;> omega

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
