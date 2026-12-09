import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicInverse
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Actual zero-selector test and paid phase reflection

The native zero test is palindromic before lowering, so the emitted uncompute
has the same positive CCX/Z lowerings. Its reflection law is on clean flag/work,
with arbitrary selector; no law on dirty comparison work is assumed.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 1500000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Classical

def zeroMaskCode {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (ws : List (Fin N)) : List FiniteGateCode :=
  maskedCode flag ((List.finRange q).map label) ((List.finRange q).map label) ws

theorem labelValue_zero_iff {q N : ℕ} (label : Fin q → Fin N) (x : Reg N) :
    labelValue label x = 0 ↔ ∀ i, x (label i) = false := by
  constructor
  · intro h i
    rw [(labelValue_coordinates label x).2 i, h, Nat.zero_testBit]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < q
    · rw [← (labelValue_coordinates label x).2 ⟨i, hi⟩, h, Nat.zero_testBit]
    · have hq : q ≤ i := Nat.le_of_not_gt hi
      rw [Nat.testBit_lt_two_pow ((labelValue_coordinates label x).1.trans_le
        (Nat.pow_le_pow_right (by decide) hq)), Nat.zero_testBit]

theorem zeroMaskCode_action {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag : Fin N) (ws : List (Fin N))
    (hd : (flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (x : Reg N) (hc : ∀ w ∈ ws, x w = false) :
    ApplyGate (finiteCodeWordMatrix N (zeroMaskCode label flag ws)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x flag (x flag ^^ decide (labelValue label x = 0))) := by
  have ha : ((List.finRange q).map label).all
      (fun v => x v ^^ decide (v ∈ (List.finRange q).map label)) =
        decide (∀ i, x (label i) = false) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro h i
      have hm : label i ∈ (List.finRange q).map label :=
        List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
      simpa [hm] using h (label i) hm
    · intro h v hv
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
      simp [h, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩]
  have h := maskedCode_action flag ((List.finRange q).map label) ((List.finRange q).map label)
    ws hd ((List.nodup_finRange q).map hinj) (by intro v hv; exact hv)
    (by simpa using hw) x hc
  rw [ha] at h
  simpa only [zeroMaskCode, labelValue_zero_iff] using h

private theorem negative_legal {N : ℕ} (cs : List (Fin N)) :
    finiteWordLegal N (negativeWord cs) = true := by
  apply List.all_eq_true.mpr
  intro g hg
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg
  simp [finiteCodeLegal, w.isLt]

theorem zeroMaskCode_legal {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (ws : List (Fin N)) (hd : (flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) : finiteWordLegal N (zeroMaskCode label flag ws) = true := by
  have hw2 : ((List.finRange q).map label).length - 2 ≤ ws.length := by
    simp only [List.length_map, List.length_finRange]
    omega
  have hm := mcxCode_legal flag ((List.finRange q).map label) ws hd hw2
  simpa only [zeroMaskCode, maskedCode, finiteWordLegal, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro (negative_legal ((List.finRange q).map label)) hm)
      (negative_legal ((List.finRange q).map label).reverse)

theorem zeroMaskCode_length {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (ws : List (Fin N)) (hw : q - 1 ≤ ws.length) :
    (zeroMaskCode label flag ws).length = 2 * q + mcxCost q := by
  have hm : ((List.finRange q).map label).length - 2 ≤ ws.length := by
    simp only [List.length_map, List.length_finRange]
    omega
  simp only [zeroMaskCode, maskedCode, List.length_append, negativeWord, List.length_map,
    List.length_reverse, List.length_finRange, mcxCode_length flag _ ws hm]
  omega

/-- Actual compute / four-T Z / native-uncompute. -/
def reflectionCode {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (ws : List (Fin N)) : List FiniteGateCode :=
  zeroMaskCode label flag ws ++ zCode flag ++ zeroMaskCode label flag ws

theorem reflectionCode_action {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag : Fin N) (ws : List (Fin N))
    (hd : (flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (x : Reg N) (hx : CleanWorkFrame flag ws x) :
    ApplyGate (finiteCodeWordMatrix N (reflectionCode label flag ws)) (Qatlib.Foundations.PureStateMath.Ket x) =
      (if labelValue label x = 0 then (-1 : ℂ) else 1) • Qatlib.Foundations.PureStateMath.Ket x := by
  let bit := decide (labelValue label x = 0)
  let y := Function.update x flag bit
  have hfn : flag ∉ ws := fun hm => hd.notMem (List.mem_append_right _ hm)
  have hfl (i : Fin q) : label i ≠ flag := by
    intro he
    exact hd.notMem (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, he⟩))
  have hy : ∀ w ∈ ws, y w = false := by
    intro w hw'
    have hne : w ≠ flag := by intro he; subst w; exact hfn hw'
    change Function.update x flag bit w = false
    rw [Function.update_of_ne hne]
    exact hx.2 w hw'
  have hvalue : labelValue label y = labelValue label x := by
    have he : (fun i => y (label i)) = fun i => x (label i) :=
      funext (fun i => Function.update_of_ne (hfl i) bit x)
    unfold labelValue
    rw [he]
  have hfirst := zeroMaskCode_action label hinj flag ws hd hw x hx.2
  have hlast := zeroMaskCode_action label hinj flag ws hd hw y hy
  simp only [hx.1, Bool.false_xor] at hfirst
  have hrestore : Function.update y flag (y flag ^^ decide (labelValue label y = 0)) = x := by
    simp only [y, Function.update_self, hvalue, bit, Bool.xor_self, Function.update_idem]
    rw [← hx.1, Function.update_eq_self]
  rw [hrestore] at hlast
  rw [reflectionCode, finiteWordMatrix_append, finiteWordMatrix_append, applyGate_mul,
    applyGate_mul, hfirst, zCode_action, reflectionApplyGate_smul, hlast]
  by_cases hz : labelValue label x = 0 <;> simp [hz]

theorem reflectionCode_length {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (ws : List (Fin N)) (hw : q - 1 ≤ ws.length) :
    (reflectionCode label flag ws).length = 4 * q + 2 * mcxCost q + 4 := by
  simp only [reflectionCode, List.length_append, zeroMaskCode_length label flag ws hw,
    zCode, List.length_replicate]
  omega

theorem reflectionCode_legal {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (ws : List (Fin N)) (hd : (flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) : finiteWordLegal N (reflectionCode label flag ws) = true := by
  have hm := zeroMaskCode_legal label flag ws hd hw
  have hz : finiteWordLegal N (zCode flag) = true := by
    simp [zCode, finiteWordLegal, finiteCodeLegal, flag.isLt]
  simpa only [reflectionCode, finiteWordLegal, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro hm hz) hm

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
