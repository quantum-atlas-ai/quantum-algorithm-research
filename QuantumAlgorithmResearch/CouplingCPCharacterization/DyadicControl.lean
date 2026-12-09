import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelControl
import Qatlib.Concepts.BlockEncoding.LinearCombination
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # The actual dyadic compiler's clean AND ladder

Unlike `rawMultiX`, recursion stops at two controls. Both the compute and
uncompute use the same positive fifteen-letter Toffoli word: the Python
compiler reverses self-adjoint native gates BEFORE lowering. We prove its
full amplitude action, including restored work, with only q-2 clean bits.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 1000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle

/-- Literal lowering of `dyadic_reverse_compiler.mcx`, including its internal shortcut. -/
def mcxCode {N : ℕ} (t : Fin N) : List (Fin N) → List (Fin N) → List FiniteGateCode
  | [], _ => [.x t.val]
  | [a], _ => [.cx a.val t.val]
  | [a, b], _ => toffoliCode a.val b.val t.val
  | a :: b :: c :: cs, w :: ws =>
      toffoliCode a.val b.val w.val ++ mcxCode t (w :: c :: cs) ws ++
        toffoliCode a.val b.val w.val
  | _ :: _ :: _ :: _, [] => []
termination_by cs _ => cs.length

private theorem next_layout {N : ℕ} {t a b w : Fin N} {cs ws : List (Fin N)}
    (hd : (t :: a :: b :: (cs ++ w :: ws)).Nodup) :
    (t :: w :: (cs ++ ws)).Nodup := by
  have ht := hd.notMem
  have hr := hd.of_cons.of_cons.of_cons
  rw [List.nodup_middle] at hr
  apply List.nodup_cons.mpr
  refine ⟨?_, hr⟩
  intro hm
  apply ht
  simp only [List.mem_cons, List.mem_append] at *
  aesop

private theorem all_update {N : ℕ} (cs : List (Fin N)) (x : Reg N)
    (w : Fin N) (value : Bool) (hw : w ∉ cs) :
    cs.all (Function.update x w value) = cs.all x := by
  induction cs with
  | nil => rfl
  | cons v vs ih =>
    have hvw : v ≠ w := by intro h; subst v; exact hw (by simp)
    have htail : w ∉ vs := fun h => hw (by simp [h])
    simp only [List.all_cons, Function.update_of_ne hvw, ih htail]

private theorem toffoli_action {N : ℕ} (a b t : Fin N)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (x : Reg N) :
    ApplyGate (finiteCodeWordMatrix N (toffoliCode a.val b.val t.val)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ (x a && x b))) := by
  rw [← finite_phase_word_run]
  exact toffoliCode_run N a b t hab hat hbt x

/-- Every data bit except the target is unchanged, and ALL ladder work is restored. -/
theorem mcxCode_action {N : ℕ} (t : Fin N) (cs ws : List (Fin N))
    (hd : (t :: (cs ++ ws)).Nodup) (hw : cs.length - 2 ≤ ws.length)
    (x : Reg N) (hc : ∀ w ∈ ws, x w = false) :
    ApplyGate (finiteCodeWordMatrix N (mcxCode t cs ws)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ cs.all x)) := by
  cases cs with
  | nil => simpa [mcxCode, multiX, rawMultiX] using multiX_action t [] ws hd (by simp) x hc
  | cons a rest =>
    cases rest with
    | nil => simpa [mcxCode, multiX, rawMultiX] using multiX_action t [a] ws hd (by simp) x hc
    | cons b rest =>
      have ht := hd.notMem
      have ha := hd.of_cons.notMem
      have hab : a ≠ b := by intro h; subst b; exact ha (by simp)
      cases rest with
      | nil =>
        have hat : a ≠ t := by intro h; subst a; exact ht (by simp)
        have hbt : b ≠ t := by intro h; subst b; exact ht (by simp)
        simpa [mcxCode] using toffoli_action a b t hab hat hbt x
      | cons c cs =>
        cases ws with
        | nil => simp at hw
        | cons w ws =>
          have hb := hd.of_cons.of_cons.notMem
          have haw : a ≠ w := by intro h; subst a; exact ha (by simp)
          have hbw : b ≠ w := by intro h; subst b; exact hb (by simp)
          have htw : t ≠ w := by intro h; subst w; exact ht (by simp)
          have hta : t ≠ a := by intro h; subst a; exact ht (by simp)
          have htb : t ≠ b := by intro h; subst b; exact ht (by simp)
          let y := Function.update x w (x a && x b)
          have hpre : ApplyGate (finiteCodeWordMatrix N (toffoliCode a.val b.val w.val))
              (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket y := by
            rw [toffoli_action a b w hab haw hbw, hc w (by simp)]
            simp only [Bool.false_xor]
            rfl
          have hl := next_layout hd
          have htail : ∀ v ∈ ws, y v = false := by
            intro v hv
            have hvw : v ≠ w := by
              intro hh; subst v
              exact hl.of_cons.notMem (by simp [hv])
            simp only [y, Function.update_of_ne hvw]
            exact hc v (by simp [hv])
          have hwcs : w ∉ c :: cs := by
            intro hm
            exact hl.of_cons.notMem (List.mem_append_left ws hm)
          have hstep := mcxCode_action t (w :: c :: cs) ws hl (by simpa using hw) y htail
          rw [mcxCode, finiteWordMatrix_append, finiteWordMatrix_append, applyGate_mul,
            applyGate_mul, hpre, hstep, toffoli_action a b w hab haw hbw]
          congr 1
          ext v
          by_cases hvt : v = t
          · subst v
            simp [y, Function.update, htw, all_update (c :: cs) x w _ hwcs, Bool.and_assoc]
          · by_cases hvw : v = w
            · subst v
              simp [y, Function.update, hvt, haw, hbw, Ne.symm hta, Ne.symm htb, hc w (by simp)]
            · simp [y, Function.update, hvt, hvw]
termination_by cs.length

/-- Exact literal gate bill, not a macro count. -/
def mcxCost (q : ℕ) : ℕ := if q < 2 then 1 else 30 * (q - 2) + 15

theorem mcxCode_length {N : ℕ} (t : Fin N) (cs ws : List (Fin N))
    (hw : cs.length - 2 ≤ ws.length) : (mcxCode t cs ws).length = mcxCost cs.length := by
  cases cs with
  | nil => simp [mcxCode, mcxCost]
  | cons a rest =>
    cases rest with
    | nil => simp [mcxCode, mcxCost]
    | cons b rest =>
      cases rest with
      | nil => simp [mcxCode, mcxCost, toffoliCode_length]
      | cons c cs =>
        cases ws with
        | nil => simp at hw
        | cons w ws =>
          have ih := mcxCode_length t (w :: c :: cs) ws (by simpa using hw)
          rw [mcxCode, List.length_append, List.length_append, toffoliCode_length, ih]
          simp only [mcxCost, List.length_cons]
          split_ifs <;> omega
termination_by cs.length

theorem mcxCode_legal {N : ℕ} (t : Fin N) (cs ws : List (Fin N))
    (hd : (t :: (cs ++ ws)).Nodup) (hw : cs.length - 2 ≤ ws.length) :
    finiteWordLegal N (mcxCode t cs ws) = true := by
  cases cs with
  | nil => simp [mcxCode, finiteWordLegal, finiteCodeLegal, t.isLt]
  | cons a rest =>
    cases rest with
    | nil =>
      have hat : a ≠ t := by intro h; subst a; exact hd.notMem (by simp)
      have hav : a.val ≠ t.val := fun h => hat (Fin.ext h)
      simp [mcxCode, finiteWordLegal, finiteCodeLegal, a.isLt, t.isLt, hav]
    | cons b rest =>
      have ha := hd.of_cons.notMem
      have hab : a ≠ b := by intro h; subst b; exact ha (by simp)
      cases rest with
      | nil =>
        have hat : a ≠ t := by intro h; subst a; exact hd.notMem (by simp)
        have hbt : b ≠ t := by intro h; subst b; exact hd.notMem (by simp)
        simpa only [mcxCode] using toffoliCode_legal N a b t hab hat hbt
      | cons c cs =>
        cases ws with
        | nil => simp at hw
        | cons w ws =>
          have haw : a ≠ w := by intro h; subst a; exact ha (by simp)
          have hbw : b ≠ w := by intro h; subst b; exact hd.of_cons.of_cons.notMem (by simp)
          have hp := toffoliCode_legal N a b w hab haw hbw
          have hi := mcxCode_legal t (w :: c :: cs) ws (next_layout hd) (by simpa using hw)
          simpa only [mcxCode, finiteWordLegal, List.all_append, Bool.and_eq_true] using
            And.intro (And.intro hp hi) hp
termination_by cs.length

/-- The original literal word, full amplitudes and paid resources share one endpoint. -/
theorem mcx_endpoint {N : ℕ} (t : Fin N) (cs ws : List (Fin N))
    (hd : (t :: (cs ++ ws)).Nodup) (hw : cs.length - 2 ≤ ws.length) :
    finiteWordLegal N (mcxCode t cs ws) = true ∧
      QueryCount (finiteCodeCircuit N (mcxCode t cs ws)) = 0 ∧
      GateCount (finiteCodeCircuit N (mcxCode t cs ws)) = mcxCost cs.length ∧
      ∀ x : Reg N, (∀ w ∈ ws, x w = false) →
        Run 1 (finiteCodeCircuit N (mcxCode t cs ws)) (Qatlib.Foundations.PureStateMath.Ket x) =
          Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ cs.all x)) := by
  refine ⟨mcxCode_legal t cs ws hd hw, (finiteCodeCircuit_counts N _).1, ?_, ?_⟩
  · rw [(finiteCodeCircuit_counts N _).2, mcxCode_length t cs ws hw]
  · intro x hx
    rw [finite_phase_word_run]
    exact mcxCode_action t cs ws hd hw x hx

/-- Native CCX is self-adjoint even though its fifteen-letter spelling is not
the reversed literal word. This is a matrix equality, never a list equality. -/
theorem toffoliCode_selfadjoint {N : ℕ} (a b t : Fin N)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    (finiteCodeWordMatrix N (toffoliCode a.val b.val t.val)).conjTranspose =
      finiteCodeWordMatrix N (toffoliCode a.val b.val t.val) := by
  let update : Reg N → Reg N := fun x => Function.update x t (x t ^^ (x a && x b))
  have hinv : Function.Involutive update := by
    intro x
    ext v
    by_cases hv : v = t
    · subst v
      simp [update, Function.update, hat, hbt]
    · simp [update, Function.update, hv]
  have hm : finiteCodeWordMatrix N (toffoliCode a.val b.val t.val) = permMatrix update := by
    ext y x
    have h := congrFun (toffoli_action a b t hab hat hbt x) y
    simpa only [ApplyGate, mulVec_ket_apply, Qatlib.Foundations.PureStateMath.Ket, permMatrix, Matrix.of_apply] using h
  rw [hm, permMatrix_conjTranspose hinv]

/-- Reversing the native ladder and lowering again has the matrix adjoint.
This holds on the whole physical space, including dirty ladder work. -/
theorem mcxCode_selfadjoint {N : ℕ} (t : Fin N) (cs ws : List (Fin N))
    (hd : (t :: (cs ++ ws)).Nodup) (hw : cs.length - 2 ≤ ws.length) :
    (finiteCodeWordMatrix N (mcxCode t cs ws)).conjTranspose =
      finiteCodeWordMatrix N (mcxCode t cs ws) := by
  cases cs with
  | nil =>
    have h := finiteWordMatrix_adjoint N [.x t.val]
      (by simp [finiteWordLegal, finiteCodeLegal, t.isLt])
    simpa [mcxCode, finiteWordAdjoint, finiteCodeAdjoint] using h.symm
  | cons a rest =>
    cases rest with
    | nil =>
      have hat : a ≠ t := by intro h; subst a; exact hd.notMem (by simp)
      have hav : a.val ≠ t.val := fun h => hat (Fin.ext h)
      have h := finiteWordMatrix_adjoint N [.cx a.val t.val]
        (by simp [finiteWordLegal, finiteCodeLegal, a.isLt, t.isLt, hav])
      simpa [mcxCode, finiteWordAdjoint, finiteCodeAdjoint] using h.symm
    | cons b rest =>
      have ha := hd.of_cons.notMem
      have hab : a ≠ b := by intro h; subst b; exact ha (by simp)
      cases rest with
      | nil =>
        have hat : a ≠ t := by intro h; subst a; exact hd.notMem (by simp)
        have hbt : b ≠ t := by intro h; subst b; exact hd.notMem (by simp)
        simpa only [mcxCode] using toffoliCode_selfadjoint a b t hab hat hbt
      | cons c cs =>
        cases ws with
        | nil => simp at hw
        | cons w ws =>
          have haw : a ≠ w := by intro h; subst a; exact ha (by simp)
          have hbw : b ≠ w := by intro h; subst b; exact hd.of_cons.of_cons.notMem (by simp)
          have hp := toffoliCode_selfadjoint a b w hab haw hbw
          have hi := mcxCode_selfadjoint t (w :: c :: cs) ws (next_layout hd) (by simpa using hw)
          conv_lhs => rw [mcxCode]
          conv_rhs => rw [mcxCode]
          simp only [finiteWordMatrix_append, Matrix.conjTranspose_mul, hp, hi, Matrix.mul_assoc]
termination_by cs.length

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
