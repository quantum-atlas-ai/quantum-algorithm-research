import QuantumAlgorithmResearch.CouplingCPCharacterization.LocalEndpoint
import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelControl
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Actual neighbour compute/local/paid-uncompute word

Only the free flag is flipped by the neighbour predicate. Local environment
and three work positions have their previously proved literal semantics.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 2000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Classical

private theorem all_update_ne {N : ℕ} (cs : List (Fin N)) (x : Reg N)
    (t : Fin N) (b : Bool) (ht : t ∉ cs) : cs.all (Function.update x t b) = cs.all x := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hct : c ≠ t := by intro h; subst c; exact ht (by simp)
    have htail : t ∉ cs := fun h => ht (by simp [h])
    simp only [List.all_cons, Function.update_of_ne hct, ih htail]

/-- The actual paid inverse has the same clean-basis involution as the
emitted multi-X word, even when all other physical data are nonzero. -/
theorem multiX_paid_inverse_action {N : ℕ} (t : Fin N) (cs ws : List (Fin N))
    (hd : (t :: (cs ++ ws)).Nodup) (hw : cs.length - 1 ≤ ws.length)
    (x : Reg N) (hc : ∀ w ∈ ws, x w = false) :
    ApplyGate (finiteCodeWordMatrix N (finiteWordAdjoint (multiX t cs ws))) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ cs.all x)) := by
  have htc : t ∉ cs := fun h => hd.notMem (List.mem_append_left _ h)
  have htw : ∀ w ∈ ws, w ≠ t := by
    intro w hwt he
    subst w
    exact hd.notMem (List.mem_append_right _ hwt)
  let y := Function.update x t (x t ^^ cs.all x)
  have hy : ∀ w ∈ ws, y w = false := by
    intro w hwm
    dsimp only [y]
    rw [Function.update_of_ne (htw w hwm)]
    exact hc w hwm
  have hall : cs.all y = cs.all x := all_update_ne cs x t _ htc
  have hb : Function.update y t (y t ^^ cs.all y) = x := by
    rw [hall]
    dsimp only [y]
    ext j
    by_cases hj : j = t
    · subst j
      simp [Function.update]
    · simp [Function.update, hj]
  have hf := multiX_action t cs ws hd hw y hy
  rw [hb] at hf
  have hcanc := (finite_gate_word_paid_adjoint_semantics N _ (Qatlib.Foundations.PureStateMath.Ket y)
    (multiX_legal t cs ws hd hw)).2.2.1
  simp only [finite_phase_word_run, finiteWordMatrix_append, applyGate_mul] at hcanc
  rw [hf] at hcanc
  exact hcanc

def siteWord {N : ℕ} (wire : Fin 9 → Fin N) (neighbours work : List (Fin N)) : List FiniteGateCode :=
  multiX (wire 5) neighbours work ++ LocalRecipe.word wire ++
    finiteWordAdjoint (multiX (wire 5) neighbours work)

theorem siteWord_legal {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire)
    (neighbours work : List (Fin N)) (hd : (wire 5 :: (neighbours ++ work)).Nodup)
    (hw : neighbours.length - 1 ≤ work.length) : finiteWordLegal N (siteWord wire neighbours work) = true := by
  have hp := multiX_legal (wire 5) neighbours work hd hw
  have ha := (finite_gate_word_paid_adjoint_semantics N _ (0 : Qatlib.Foundations.PureStateMath.QState (Reg N)) hp).1
  simpa only [siteWord, finiteWordLegal, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro hp (LocalRecipe.word_legal wire hinj)) ha

theorem siteWord_length {N : ℕ} (wire : Fin 9 → Fin N) (neighbours work : List (Fin N))
    (hw : neighbours.length - 1 ≤ work.length) :
    (siteWord wire neighbours work).length =
      1415 + 2 * (if neighbours.length = 2 then 15 else 30 * (neighbours.length - 1) + 1) := by
  simp only [siteWord, List.length_append, finiteWordAdjoint, List.length_map, List.length_reverse,
    LocalRecipe.word_length, multiX_length _ _ _ hw]
  omega

namespace LocalRecipe

theorem basis_update_flag (free free' : Bool) (spin : Fin 3) (env : Fin 8) :
    Function.update (basis free spin env) 5 free' = basis free' spin env := by
  funext i
  fin_cases i <;> simp [basis, Function.update]

theorem basis_work_zero (free : Bool) (spin : Fin 3) (env : Fin 8) (i : Fin 9) (hi : 6 ≤ i.val) :
    basis free spin env i = false := by
  fin_cases i <;> simp_all [basis]

/-- Control wires are outside the entire local footprint, so the actual
neighbour predicate is unchanged by every local output column. -/
theorem all_embed_off {N : ℕ} (wire : Fin 9 → Fin N) (outside : Reg N)
    (cs : List (Fin N)) (hcs : ∀ c ∈ cs, c ∉ Set.range wire) (z : Reg 9) :
    cs.all (embed wire outside z) = cs.all outside := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.all_cons, embed_off wire outside z c (hcs c (by simp)),
      ih (fun w hw => hcs w (by simp [hw]))]
    rfl

/-- Initial clean work plus physical separation derives clean work for
every local target basis column; no cleanup conclusion is an input. -/
theorem embedded_work_zero {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire)
    (outside : Reg N) (ws : List (Fin N))
    (hsep : ∀ w ∈ ws, ∀ i : Fin 9, i.val < 6 → w ≠ wire i)
    (hc : ∀ w ∈ ws, outside w = false) (free : Bool) (spin : Fin 3) (env : Fin 8) :
    ∀ w ∈ ws, embed wire outside (basis free spin env) w = false := by
  intro w hwm
  by_cases hr : w ∈ Set.range wire
  · obtain ⟨i, rfl⟩ := hr
    have hi : 6 ≤ i.val := by
      by_contra h
      exact hsep (wire i) hwm i (by omega) rfl
    rw [embed_on wire hinj]
    exact basis_work_zero free spin env i hi
  · rw [embed_off wire outside _ w hr]
    exact hc w hwm

/-- Clean physical entry before computing the neighbour flag. -/
noncomputable def siteEntry {N : ℕ} (wire : Fin 9 → Fin N) (outside : Reg N) (a : Fin 4) : Reg N :=
  embed wire outside (basis false (contextSpin a) 0)

/-- The positive target with the free flag actually returned to zero. -/
noncomputable def siteTarget {N : ℕ} (wire : Fin 9 → Fin N) (outside : Reg N) (a : Fin 4) : Qatlib.Foundations.PureStateMath.QState (Reg N) :=
  ∑ j : Fin 3, ∑ r : Fin 8, (positiveAmplitude a j r : ℂ) •
    Qatlib.Foundations.PureStateMath.Ket (embed wire outside (basis false j r))

end LocalRecipe
end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
