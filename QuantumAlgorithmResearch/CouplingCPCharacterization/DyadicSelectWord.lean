import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicSelect
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # The complete four-interval SELECT in the rational rotation compiler

The endpoints are the actual cumulative counts. No selector table, phase
oracle or success projection is an input. Empty intervals are skipped by
`signedIntervalCode`; only the three nonidentity choices emit instructions.
Count construction and the subsequent H/block/OAA error remain separate.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 1000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord

def selectCode {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (e₀ e₁ e₂ e₃ : ℕ) : List FiniteGateCode :=
  signedIntervalCode label flag target ws e₀ e₁ 1 ++
    signedIntervalCode label flag target ws e₁ e₂ 2 ++
    signedIntervalCode label flag target ws e₂ e₃ 3

def selectKind (e₀ e₁ e₂ value : ℕ) : Fin 4 :=
  if value < e₀ then 0 else if value < e₁ then 1 else if value < e₂ then 2 else 3

private theorem bit_false {q N : ℕ} (label : Fin q → Fin N) (lo hi : ℕ) (x : Reg N)
    (h : ¬(lo ≤ labelValue label x ∧ labelValue label x < hi)) :
    intervalBit label lo hi x = false := by simp [intervalBit, h]

private theorem bit_true {q N : ℕ} (label : Fin q → Fin N) (lo hi : ℕ) (x : Reg N)
    (h : lo ≤ labelValue label x ∧ labelValue label x < hi) :
    intervalBit label lo hi x = true := by simp [intervalBit, h]

/-- Every selector value and both target amplitudes, in the original physical
register. The flag and all work return to zero, without tracing them away. -/
theorem selectCode_action {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag target : Fin N) (ws : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ : ℕ)
    (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 2 ^ q)
    (x : Reg N) (hf : x flag = false) (hc : ∀ w ∈ ws, x w = false) :
    ApplyGate (finiteCodeWordMatrix N (selectCode label flag target ws e₀ e₁ e₂ (2 ^ q))) (Qatlib.Foundations.PureStateMath.Ket x) =
      phaseSign (selectKind e₀ e₁ e₂ (labelValue label x)) true (x target) •
        Qatlib.Foundations.PureStateMath.Ket (Function.update x target
          (x target ^^ decide (2 ≤ (selectKind e₀ e₁ e₂ (labelValue label x)).val))) := by
  have hft : flag ≠ target := by intro h; subst flag; exact hd.notMem (by simp)
  have hto : ∀ i, label i ≠ target := by
    intro i he
    apply hd.notMem
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, he⟩))
  have h1 := signedIntervalCode_action label hinj flag target ws hd hw e₀ e₁ h01
    (h12.trans h2) 1 x hf hc
  have h1' : ApplyGate (finiteCodeWordMatrix N (signedIntervalCode label flag target ws e₀ e₁ 1))
      (Qatlib.Foundations.PureStateMath.Ket x) = phaseSign 1 (intervalBit label e₀ e₁ x) (x target) • Qatlib.Foundations.PureStateMath.Ket x := by
    simpa using h1
  let z := Function.update x target (x target ^^ intervalBit label e₁ e₂ x)
  have h2' := signedIntervalCode_action label hinj flag target ws hd hw e₁ e₂ h12 h2 2 x hf hc
  have clean : ∀ w ∈ ws, z w = false := by
    intro w hm
    have hwt : w ≠ target := by
      intro he; subst w
      exact hd.notMem (by simp [hm])
    simp only [z, Function.update_of_ne hwt]
    exact hc w hm
  have flagzero : z flag = false := by simp [z, Function.update_of_ne hft, hf]
  have hcoords : (fun i : Fin q => z (label i)) = fun i => x (label i) := by
    funext i
    exact Function.update_of_ne (hto i) _ x
  have hvalue : labelValue label z = labelValue label x := by unfold labelValue; rw [hcoords]
  have h3 := signedIntervalCode_action label hinj flag target ws hd hw e₂ (2 ^ q) h2 le_rfl
    3 z flagzero clean
  have hbit3 : intervalBit label e₂ (2 ^ q) z = intervalBit label e₂ (2 ^ q) x := by
    unfold intervalBit; rw [hvalue]
  rw [hbit3] at h3
  have hz : Function.update x target (x target ^^ (decide (2 ≤ (2 : Fin 4).val) &&
      intervalBit label e₁ e₂ x)) = z := by simp [z]
  rw [hz] at h2'
  rw [selectCode, finiteWordMatrix_append, finiteWordMatrix_append, applyGate_mul, applyGate_mul,
    h1', reflectionApplyGate_smul, h2', reflectionApplyGate_smul, reflectionApplyGate_smul, h3]
  have hv := (labelValue_coordinates label x).1
  by_cases h0 : labelValue label x < e₀
  · have b1 := bit_false label e₀ e₁ x (by omega)
    have b2 := bit_false label e₁ e₂ x (by omega)
    have b3 := bit_false label e₂ (2 ^ q) x (by omega)
    simp [selectKind, h0, b1, b2, b3, phaseSign, z]
  · by_cases h1 : labelValue label x < e₁
    · have b1 := bit_true label e₀ e₁ x (by omega)
      have b2 := bit_false label e₁ e₂ x (by omega)
      have b3 := bit_false label e₂ (2 ^ q) x (by omega)
      simp [selectKind, h0, h1, b1, b2, b3, phaseSign, z]
    · by_cases h2 : labelValue label x < e₂
      · have b1 := bit_false label e₀ e₁ x (by omega)
        have b2 := bit_true label e₁ e₂ x (by omega)
        have b3 := bit_false label e₂ (2 ^ q) x (by omega)
        simp [selectKind, h0, h1, h2, b1, b2, b3, phaseSign, z]
      · have b1 := bit_false label e₀ e₁ x (by omega)
        have b2 := bit_false label e₁ e₂ x (by omega)
        have b3 := bit_true label e₂ (2 ^ q) x (by omega)
        simp [selectKind, h0, h1, h2, b1, b2, b3, phaseSign, z]

theorem selectCode_legal {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ e₃ : ℕ) :
    finiteWordLegal N (selectCode label flag target ws e₀ e₁ e₂ e₃) = true := by
  have h1 := signedIntervalCode_legal label flag target ws hd hw e₀ e₁ 1
  have h2 := signedIntervalCode_legal label flag target ws hd hw e₁ e₂ 2
  have h3 := signedIntervalCode_legal label flag target ws hd hw e₂ e₃ 3
  simpa only [selectCode, finiteWordLegal, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro h1 h2) h3

def selectCost {q N : ℕ} (label : Fin q → Fin N) (e₀ e₁ e₂ e₃ : ℕ) : ℕ :=
  signedIntervalCost label e₀ e₁ 1 + signedIntervalCost label e₁ e₂ 2 +
    signedIntervalCost label e₂ e₃ 3

theorem selectCode_length {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ e₃ : ℕ) :
    (selectCode label flag target ws e₀ e₁ e₂ e₃).length = selectCost label e₀ e₁ e₂ e₃ := by
  simp only [selectCode, List.length_append, signedIntervalCode_length label flag target ws hw,
    selectCost]

theorem selectCost_le {q N : ℕ} (label : Fin q → Fin N) (e₀ e₁ e₂ e₃ : ℕ) :
    selectCost label e₀ e₁ e₂ e₃ ≤ 12 * (1 + q * (32 * q + 1)) + 24 := by
  have h1 := signedIntervalCost_le label e₀ e₁ 1
  have h2 := signedIntervalCost_le label e₁ e₂ 2
  have h3 := signedIntervalCost_le label e₂ e₃ 3
  unfold selectCost
  omega

/-- One ACTUAL paid word has legal syntax, exact/quadratic literal gate bills,
zero queries and the full signed clean-basis semantics. -/
theorem select_endpoint {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag target : Fin N) (ws : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ : ℕ)
    (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 2 ^ q) :
    finiteWordLegal N (selectCode label flag target ws e₀ e₁ e₂ (2 ^ q)) = true ∧
      QueryCount (finiteCodeCircuit N (selectCode label flag target ws e₀ e₁ e₂ (2 ^ q))) = 0 ∧
      GateCount (finiteCodeCircuit N (selectCode label flag target ws e₀ e₁ e₂ (2 ^ q))) =
        selectCost label e₀ e₁ e₂ (2 ^ q) ∧
      selectCost label e₀ e₁ e₂ (2 ^ q) ≤ 12 * (1 + q * (32 * q + 1)) + 24 ∧
      ∀ x : Reg N, x flag = false → (∀ w ∈ ws, x w = false) →
        ApplyGate (finiteCodeWordMatrix N (selectCode label flag target ws e₀ e₁ e₂ (2 ^ q))) (Qatlib.Foundations.PureStateMath.Ket x) =
          phaseSign (selectKind e₀ e₁ e₂ (labelValue label x)) true (x target) •
            Qatlib.Foundations.PureStateMath.Ket (Function.update x target
              (x target ^^ decide (2 ≤ (selectKind e₀ e₁ e₂ (labelValue label x)).val))) := by
  refine ⟨selectCode_legal label flag target ws hd hw _ _ _ _, (finiteCodeCircuit_counts N _).1,
    ?_, selectCost_le label _ _ _ _, ?_⟩
  · rw [(finiteCodeCircuit_counts N _).2, selectCode_length label flag target ws hw]
  · exact selectCode_action label hinj flag target ws hd hw e₀ e₁ e₂ h01 h12 h2

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
