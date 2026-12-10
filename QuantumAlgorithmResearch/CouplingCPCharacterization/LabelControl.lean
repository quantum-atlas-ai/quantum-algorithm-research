import QuantumAlgorithmResearch.CouplingCPCharacterization.ScaffoldSemantics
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

/-!
# The actual clean-control word used by the label threshold compiler

The recursive spelling expands the same compute/flip/paid-uncompute word as
`and_ladder` in the fixed-angle candidate. No controlled-X oracle is an input.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators

/-- Raw prefix ladder; the empty-work case is unreachable under its size contract. -/
def rawMultiX {N : ℕ} (t : Fin N) : List (Fin N) → List (Fin N) → List FiniteGateCode
  | [], _ => [.x t.val]
  | [c], _ => [.cx c.val t.val]
  | a :: b :: cs, w :: ws =>
      toffoliCode a.val b.val w.val ++ rawMultiX t (w :: cs) ws ++
        finiteWordAdjoint (toffoliCode a.val b.val w.val)
  | _ :: _ :: _, [] => []
termination_by cs _ => cs.length

/-- The actual emitter's two-control shortcut is retained. -/
def multiX {N : ℕ} (t : Fin N) (cs ws : List (Fin N)) : List FiniteGateCode :=
  match cs with
  | [a, b] => toffoliCode a.val b.val t.val
  | _ => rawMultiX t cs ws

private theorem x_word_action {N : ℕ} (t : Fin N) (x : Reg N) :
    ApplyGate (finiteCodeWordMatrix N [.x t.val]) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (!x t)) := by
  rw [finite_phase_word_cons]
  simp only [show finiteCodeWordMatrix N [] = 1 from rfl, Matrix.one_mul,
    finiteCodeMatrix, dif_pos t.isLt]
  rw [applyGate_wireGate_ket]
  cases hx : x t <;> simp [PauliX, permMatrix]

private theorem cx_word_action {N : ℕ} (c t : Fin N) (hct : c ≠ t) (x : Reg N) :
    ApplyGate (finiteCodeWordMatrix N [.cx c.val t.val]) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ x c)) := by
  have hcv : c.val ≠ t.val := fun h => hct (Fin.ext h)
  rw [finite_phase_word_cons]
  simp only [show finiteCodeWordMatrix N [] = 1 from rfl, Matrix.one_mul,
    finiteCodeMatrix, dif_pos (And.intro c.isLt (And.intro t.isLt hcv))]
  exact applyGate_cnotGate_ket N c t hct x

private theorem toffoli_word_action {N : ℕ} (a b w : Fin N)
    (hab : a ≠ b) (haw : a ≠ w) (hbw : b ≠ w) (x : Reg N) :
    ApplyGate (finiteCodeWordMatrix N (toffoliCode a.val b.val w.val)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x w (x w ^^ (x a && x b))) := by
  rw [← finite_phase_word_run]
  exact toffoliCode_run N a b w hab haw hbw x

private theorem adjoint_toffoli_word_action {N : ℕ} (a b w : Fin N)
    (hab : a ≠ b) (haw : a ≠ w) (hbw : b ≠ w) (x : Reg N) :
    ApplyGate (finiteCodeWordMatrix N (finiteWordAdjoint (toffoliCode a.val b.val w.val)))
      (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket (Function.update x w (x w ^^ (x a && x b))) := by
  let y := Function.update x w (x w ^^ (x a && x b))
  have back : Function.update y w (y w ^^ (y a && y b)) = x := by
    dsimp [y]
    ext j
    by_cases hj : j = w
    · subst j
      simp [Function.update, haw, hbw]
    · simp [Function.update, hj]
  have hforward := toffoli_word_action a b w hab haw hbw y
  rw [back] at hforward
  have hlegal := toffoliCode_legal N a b w hab haw hbw
  have hcancel := (finite_gate_word_paid_adjoint_semantics N
    (toffoliCode a.val b.val w.val) (Qatlib.Foundations.PureStateMath.Ket y) hlegal).2.2.1
  simp only [finite_phase_word_run, finiteWordMatrix_append, applyGate_mul] at hcancel
  rw [hforward] at hcancel
  exact hcancel

private theorem ladder_layout {N : ℕ} {t a b w : Fin N} {cs ws : List (Fin N)}
    (h : (t :: a :: b :: (cs ++ w :: ws)).Nodup) :
    (t :: w :: (cs ++ ws)).Nodup := by
  have ht := h.notMem
  have hr := h.of_cons.of_cons.of_cons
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

/-- Actual clean-state action, uniform in the register size and every wire placement. -/
theorem rawMultiX_action {N : ℕ} (t : Fin N) (cs ws : List (Fin N))
    (hd : (t :: (cs ++ ws)).Nodup) (hw : cs.length - 1 ≤ ws.length)
    (x : Reg N) (hc : ∀ w ∈ ws, x w = false) :
    ApplyGate (finiteCodeWordMatrix N (rawMultiX t cs ws)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ cs.all x)) := by
  cases cs with
  | nil =>
    simpa [rawMultiX] using x_word_action t x
  | cons a rest =>
    cases rest with
    | nil =>
      have hat : a ≠ t := by
        have h := hd.notMem
        simp only [List.cons_append, List.nil_append, List.mem_cons, not_or] at h
        exact Ne.symm h.1
      simpa [rawMultiX] using cx_word_action a t hat x
    | cons b cs =>
      cases ws with
      | nil => simp at hw
      | cons w ws =>
        have ht : t ∉ a :: b :: (cs ++ w :: ws) := hd.notMem
        have ha : a ∉ b :: (cs ++ w :: ws) := hd.of_cons.notMem
        have hb : b ∉ cs ++ w :: ws := hd.of_cons.of_cons.notMem
        have hab : a ≠ b := by intro h; subst b; exact ha (by simp)
        have haw : a ≠ w := by intro h; subst w; exact ha (by simp)
        have hbw : b ≠ w := by intro h; subst w; exact hb (by simp)
        have htw : t ≠ w := by intro h; subst w; exact ht (by simp)
        have hta : t ≠ a := by intro h; subst a; exact ht (by simp)
        have htb : t ≠ b := by intro h; subst b; exact ht (by simp)
        let y := Function.update x w (x a && x b)
        have hpre : ApplyGate (finiteCodeWordMatrix N (toffoliCode a.val b.val w.val))
            (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket y := by
          rw [toffoli_word_action a b w hab haw hbw, hc w (by simp)]
          simp only [Bool.false_xor]
          rfl
        have htail : ∀ v ∈ ws, y v = false := by
          intro v hv
          have hvw : v ≠ w := by
            intro hvw
            subst v
            exact (ladder_layout hd).of_cons.notMem (by simp [hv])
          simp only [y, Function.update_of_ne hvw]
          exact hc v (by simp [hv])
        have hwcs : w ∉ cs := by
          intro hm
          exact (ladder_layout hd).of_cons.notMem (by simp [hm])
        have hstep := rawMultiX_action t (w :: cs) ws (ladder_layout hd)
            (by simpa using hw) y htail
        rw [rawMultiX, finiteWordMatrix_append, finiteWordMatrix_append, applyGate_mul,
          applyGate_mul, hpre, hstep, adjoint_toffoli_word_action a b w hab haw hbw]
        congr 1
        ext v
        by_cases hvt : v = t
        · subst v
          simp [y, Function.update, htw, all_update cs x w _ hwcs, Bool.and_assoc]
        · by_cases hvw : v = w
          · subst v
            simp [y, Function.update, hvt, haw, hbw, Ne.symm hta, Ne.symm htb,
              hc w (by simp)]
          · simp [y, Function.update, hvt, hvw]
termination_by cs.length

/-- The bill is the actual paid prefix and paid inverse, including unused branches. -/
theorem rawMultiX_length {N : ℕ} (t : Fin N) (cs ws : List (Fin N))
    (hw : cs.length - 1 ≤ ws.length) :
    (rawMultiX t cs ws).length = 30 * (cs.length - 1) + 1 := by
  cases cs with
  | nil => simp [rawMultiX]
  | cons a rest =>
    cases rest with
    | nil => simp [rawMultiX]
    | cons b cs =>
      cases ws with
      | nil => simp at hw
      | cons w ws =>
        have ih := rawMultiX_length t (w :: cs) ws (by simpa using hw)
        simp only [rawMultiX, List.length_append, finiteWordAdjoint, List.length_map,
          List.length_reverse, toffoliCode_length, ih, List.length_cons] at *
        omega
termination_by cs.length

theorem rawMultiX_legal {N : ℕ} (t : Fin N) (cs ws : List (Fin N))
    (hd : (t :: (cs ++ ws)).Nodup) (hw : cs.length - 1 ≤ ws.length) :
    finiteWordLegal N (rawMultiX t cs ws) = true := by
  cases cs with
  | nil => simp [rawMultiX, finiteWordLegal, finiteCodeLegal, t.isLt]
  | cons a rest =>
    cases rest with
    | nil =>
      have hat : t ≠ a := by intro h; subst a; exact hd.notMem (by simp)
      have hav : a.val ≠ t.val := fun h => hat (Fin.ext h).symm
      simp [rawMultiX, finiteWordLegal, finiteCodeLegal, a.isLt, t.isLt, hav]
    | cons b cs =>
      cases ws with
      | nil => simp at hw
      | cons w ws =>
        have ha := hd.of_cons.notMem
        have hb := hd.of_cons.of_cons.notMem
        have hab : a ≠ b := by intro h; subst b; exact ha (by simp)
        have haw : a ≠ w := by intro h; subst w; exact ha (by simp)
        have hbw : b ≠ w := by intro h; subst w; exact hb (by simp)
        have hp := toffoliCode_legal N a b w hab haw hbw
        have hi := rawMultiX_legal t (w :: cs) ws (ladder_layout hd) (by simpa using hw)
        have ha := (finite_gate_word_paid_adjoint_semantics N
          (toffoliCode a.val b.val w.val) (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) hp).1
        simpa only [rawMultiX, finiteWordLegal, List.all_append, Bool.and_eq_true] using
          And.intro (And.intro hp hi) ha
termination_by cs.length

theorem multiX_action {N : ℕ} (t : Fin N) (cs ws : List (Fin N))
    (hd : (t :: (cs ++ ws)).Nodup) (hw : cs.length - 1 ≤ ws.length)
    (x : Reg N) (hc : ∀ w ∈ ws, x w = false) :
    ApplyGate (finiteCodeWordMatrix N (multiX t cs ws)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ cs.all x)) := by
  unfold multiX
  split
  · rename_i a b
    have ht := hd.notMem
    have ha := hd.of_cons.notMem
    have hab : a ≠ b := by intro h; subst b; exact ha (by simp)
    have hat : a ≠ t := by intro h; subst a; exact ht (by simp)
    have hbt : b ≠ t := by intro h; subst b; exact ht (by simp)
    simpa using toffoli_word_action a b t hab hat hbt x
  · exact rawMultiX_action t cs ws hd hw x hc

theorem multiX_legal {N : ℕ} (t : Fin N) (cs ws : List (Fin N))
    (hd : (t :: (cs ++ ws)).Nodup) (hw : cs.length - 1 ≤ ws.length) :
    finiteWordLegal N (multiX t cs ws) = true := by
  unfold multiX
  split
  · rename_i a b
    have ht := hd.notMem
    have ha := hd.of_cons.notMem
    have hab : a ≠ b := by intro h; subst b; exact ha (by simp)
    have hat : a ≠ t := by intro h; subst a; exact ht (by simp)
    have hbt : b ≠ t := by intro h; subst b; exact ht (by simp)
    exact toffoliCode_legal N a b t hab hat hbt
  · exact rawMultiX_legal t cs ws hd hw

theorem multiX_length {N : ℕ} (t : Fin N) (cs ws : List (Fin N))
    (hw : cs.length - 1 ≤ ws.length) :
    (multiX t cs ws).length = if cs.length = 2 then 15 else 30 * (cs.length - 1) + 1 := by
  unfold multiX
  split
  · simp [toffoliCode_length]
  · rename_i h
    rw [rawMultiX_length t cs ws hw, if_neg]
    intro hlen
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hlen
    exact h a b rfl

/-- Exact forward-prefix counterpart of the candidate's `and_ladder`. -/
def ladderPrefix {N : ℕ} : List (Fin N) → List (Fin N) →
    Option (List FiniteGateCode × Fin N)
  | [], _ => none
  | [c], _ => some ([], c)
  | a :: b :: cs, w :: ws =>
      (ladderPrefix (w :: cs) ws).map
        (fun p => (toffoliCode a.val b.val w.val ++ p.1, p.2))
  | _ :: _ :: _, [] => none
termination_by cs _ => cs.length

theorem ladderPrefix_exists {N : ℕ} (cs ws : List (Fin N)) (hne : cs ≠ [])
    (hw : cs.length - 1 ≤ ws.length) : ∃ pre flag, ladderPrefix cs ws = some (pre, flag) := by
  cases cs with
  | nil => contradiction
  | cons a rest =>
    cases rest with
    | nil => exact ⟨[], a, by simp [ladderPrefix]⟩
    | cons b cs =>
      cases ws with
      | nil => simp at hw
      | cons w ws =>
        obtain ⟨pre, flag, hp⟩ := ladderPrefix_exists (w :: cs) ws (by simp) (by simpa using hw)
        exact ⟨toffoliCode a.val b.val w.val ++ pre, flag, by simp [ladderPrefix, hp]⟩
termination_by cs.length

/-- Literal compute/CX/paid-inverse concatenation, not an assumed controlled matrix. -/
theorem rawMultiX_of_prefix {N : ℕ} (t : Fin N) (cs ws : List (Fin N))
    (pre : List FiniteGateCode) (flag : Fin N) (hp : ladderPrefix cs ws = some (pre, flag)) :
    rawMultiX t cs ws = pre ++ [.cx flag.val t.val] ++ finiteWordAdjoint pre := by
  cases cs with
  | nil => simp [ladderPrefix] at hp
  | cons a rest =>
    cases rest with
    | nil =>
      simp only [ladderPrefix, Option.some.injEq, Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, rfl⟩
      simp [rawMultiX, finiteWordAdjoint]
    | cons b cs =>
      cases ws with
      | nil => simp [ladderPrefix] at hp
      | cons w ws =>
        cases hr : ladderPrefix (w :: cs) ws with
        | none => simp [ladderPrefix, hr] at hp
        | some p =>
          rcases p with ⟨p, f⟩
          simp only [ladderPrefix, hr, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at hp
          rcases hp with ⟨rfl, rfl⟩
          rw [rawMultiX, rawMultiX_of_prefix t (w :: cs) ws p f hr]
          simp [finiteWordAdjoint, List.reverse_append, List.map_append, List.append_assoc]
termination_by cs.length

/-- The emitted prefix word, its execution, validity and paid bill are one object. -/
theorem label_control_prefix_endpoint {N : ℕ} (t : Fin N) (cs ws : List (Fin N))
    (hne : cs ≠ []) (hd : (t :: (cs ++ ws)).Nodup) (hw : cs.length - 1 ≤ ws.length) :
    ∃ pre flag, ladderPrefix cs ws = some (pre, flag) ∧
      let word := pre ++ [.cx flag.val t.val] ++ finiteWordAdjoint pre
      finiteWordLegal N word = true ∧ word.length = 30 * (cs.length - 1) + 1 ∧
        ∀ x : Reg N, (∀ w ∈ ws, x w = false) →
          Run 1 (finiteCodeCircuit N word) (Qatlib.Foundations.PureStateMath.Ket x) =
            Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ cs.all x)) := by
  obtain ⟨pre, flag, hp⟩ := ladderPrefix_exists cs ws hne hw
  refine ⟨pre, flag, hp, ?_⟩
  dsimp only
  rw [← rawMultiX_of_prefix t cs ws pre flag hp]
  refine ⟨rawMultiX_legal t cs ws hd hw, rawMultiX_length t cs ws hw, ?_⟩
  intro x hx
  rw [finite_phase_word_run]
  exact rawMultiX_action t cs ws hd hw x hx

/-- The actual X conjugations used for negative controls. -/
def negativeWord {N : ℕ} (negative : List (Fin N)) : List FiniteGateCode :=
  negative.map (fun w => .x w.val)

def flipBasis {N : ℕ} : List (Fin N) → Reg N → Reg N
  | [], x => x
  | w :: ws, x => flipBasis ws (Function.update x w (!x w))

private theorem flipBasis_apply {N : ℕ} (negative : List (Fin N)) (hn : negative.Nodup)
    (x : Reg N) (v : Fin N) :
    flipBasis negative x v = (x v ^^ decide (v ∈ negative)) := by
  induction negative generalizing x with
  | nil => simp [flipBasis]
  | cons w ws ih =>
    rw [flipBasis, ih hn.of_cons]
    by_cases hv : v = w
    · subst v
      simp [Function.update, hn.notMem]
    · simp [Function.update, hv]

private theorem negativeWord_action {N : ℕ} (negative : List (Fin N)) (x : Reg N) :
    ApplyGate (finiteCodeWordMatrix N (negativeWord negative)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (flipBasis negative x) := by
  induction negative generalizing x with
  | nil => simp [negativeWord, finiteCodeWordMatrix, flipBasis, applyGate_one]
  | cons w ws ih =>
    change ApplyGate (finiteCodeWordMatrix N ([.x w.val] ++ negativeWord ws)) (Qatlib.Foundations.PureStateMath.Ket x) = _
    rw [finiteWordMatrix_append, applyGate_mul, x_word_action, ih]
    rfl

private theorem flipBasis_uncompute {N : ℕ} (negative : List (Fin N)) (hn : negative.Nodup)
    (t : Fin N) (ht : t ∉ negative) (x : Reg N) (value : Bool) :
    flipBasis negative.reverse (Function.update (flipBasis negative x) t value) =
      Function.update x t value := by
  ext v
  rw [flipBasis_apply negative.reverse (List.nodup_reverse.mpr hn)]
  simp only [List.mem_reverse]
  by_cases hv : v = t
  · subst v
    simp [Function.update, ht]
  · rw [Function.update_of_ne hv, Function.update_of_ne hv, flipBasis_apply negative hn]
    simp

/-- Public bitwise interface to the paid negative-control flips. -/
theorem flipBasis_value {N : ℕ} (negative : List (Fin N)) (hn : negative.Nodup)
    (x : Reg N) (v : Fin N) :
    flipBasis negative x v = (x v ^^ decide (v ∈ negative)) := flipBasis_apply negative hn x v

/-- Literal negative-controls wrapper, with the reverse list of paid X instructions. -/
def maskedMultiX {N : ℕ} (t : Fin N) (cs negative ws : List (Fin N)) : List FiniteGateCode :=
  negativeWord negative ++ multiX t cs ws ++ negativeWord negative.reverse

/-- The support predicate comes from physical X conjugations, not a supplied gate. -/
theorem maskedMultiX_action {N : ℕ} (t : Fin N) (cs negative ws : List (Fin N))
    (hd : (t :: (cs ++ ws)).Nodup) (hn : negative.Nodup) (hs : negative ⊆ cs)
    (hw : cs.length - 1 ≤ ws.length) (x : Reg N) (hc : ∀ w ∈ ws, x w = false) :
    ApplyGate (finiteCodeWordMatrix N (maskedMultiX t cs negative ws)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ cs.all (fun v => x v ^^ decide (v ∈ negative)))) := by
  have ht : t ∉ negative := by
    intro hm
    exact hd.notMem (List.mem_append_left _ (hs hm))
  have clean : ∀ w ∈ ws, flipBasis negative x w = false := by
    intro w hm
    have hneg : w ∉ negative := by
      intro h
      exact (List.disjoint_left.mp hd.of_cons.disjoint) (hs h) hm
    rw [flipBasis_apply negative hn]
    simp [hneg, hc w hm]
  rw [maskedMultiX, finiteWordMatrix_append, finiteWordMatrix_append,
    applyGate_mul, applyGate_mul, negativeWord_action,
    multiX_action t cs ws hd hw _ clean, negativeWord_action, flipBasis_uncompute negative hn t ht]
  have heq : flipBasis negative x = fun v => x v ^^ decide (v ∈ negative) :=
    funext (flipBasis_apply negative hn x)
  rw [heq]
  simp [ht]

private theorem negativeWord_legal {N : ℕ} (negative : List (Fin N)) :
    finiteWordLegal N (negativeWord negative) = true := by
  apply List.all_eq_true.mpr
  intro g hg
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg
  simp [finiteCodeLegal, w.isLt]

theorem maskedMultiX_legal {N : ℕ} (t : Fin N) (cs negative ws : List (Fin N))
    (hd : (t :: (cs ++ ws)).Nodup) (hw : cs.length - 1 ≤ ws.length) :
    finiteWordLegal N (maskedMultiX t cs negative ws) = true := by
  simpa only [maskedMultiX, finiteWordLegal, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro (negativeWord_legal negative) (multiX_legal t cs ws hd hw))
      (negativeWord_legal negative.reverse)

theorem maskedMultiX_length {N : ℕ} (t : Fin N) (cs negative ws : List (Fin N))
    (hw : cs.length - 1 ≤ ws.length) :
    (maskedMultiX t cs negative ws).length = 2 * negative.length +
      (if cs.length = 2 then 15 else 30 * (cs.length - 1) + 1) := by
  simp [maskedMultiX, negativeWord, multiX_length t cs ws hw]
  omega

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
