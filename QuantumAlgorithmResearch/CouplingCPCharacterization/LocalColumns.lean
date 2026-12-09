import QuantumAlgorithmResearch.CouplingCPCharacterization.LocalWordSemantics
import Mathlib.Tactic.FinCases
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Complete clean columns of the literal 1415-letter fixed-angle word

The target coefficients are the independently specified trine recipe with
the common complex amplitudes S,C, not outputs copied from sparse execution.
All outside bits and the coherent free/blocked flag are retained.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle.LocalRecipe
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Classical

/-- Legal qutrit symbol and environment at the nine local positions. -/
def basis (free : Bool) (spin : Fin 3) (env : Fin 8) : Reg 9 := fun w =>
  match w.val with
  | 0 => spin.val.testBit 0
  | 1 => spin.val.testBit 1
  | 2 => env.val.testBit 0
  | 3 => env.val.testBit 1
  | 4 => env.val.testBit 2
  | 5 => free
  | _ => false

def contextFree (a : Fin 4) : Bool := decide (a.val < 3)
def contextSpin (a : Fin 4) : Fin 3 := if h : a.val < 3 then ⟨a.val, h⟩ else 2
def input (a : Fin 4) : Reg 9 := basis (contextFree a) (contextSpin a) 0

/-- S=(zeta-1)/(2i), C=(zeta+1)/2, preserving their same actual phase. -/
def sineCoeff : Coeff := ⟨0, 1 / 4, 1 / 2, -(1 / 4)⟩
def cosineCoeff : Coeff := ⟨1 / 2, 1 / 4, 0, 1 / 4⟩
def psiCoeff (j : Fin 3) : Coeff := if j.val < 2 then hscale sineCoeff else cosineCoeff

/-- Signs of the three redundant real trine coordinates; zero outside 1,2,3. -/
def planeSign (j : Fin 3) (r : Fin 8) : ℤ :=
  if (j = 0 ∧ r = 1) ∨ (j = 1 ∧ r = 2) ∨ (j = 2 ∧ r = 3) then 1
  else if (j = 0 ∧ r = 2) ∨ (j = 1 ∧ r = 3) ∨ (j = 2 ∧ r = 1) then -1 else 0

def outputCoeff (a : Fin 4) (j : Fin 3) (r : Fin 8) : Coeff :=
  if a.val < 3 then
    if a = 2 then (if r = 4 then psiCoeff j else cz)
    else if r = 0 then hscale (psiCoeff j)
    else if planeSign j r = 0 then cz
    else if (planeSign j r = 1 ↔ a = 0) then half (psiCoeff j) else cn (half (psiCoeff j))
  else if j = 2 then (if r = 0 then sineCoeff else if r = 4 then cosineCoeff else cz) else cz

def expected (a : Fin 4) : Sparse :=
  (List.ofFn (fun j : Fin 3 => List.ofFn (fun r : Fin 8 =>
    (basis (contextFree a) j r, outputCoeff a j r)))).flatten

private def negateSparse (v : Sparse) : Sparse := v.map (fun p => (p.1, cn p.2))

private theorem sv_negate {I : Type*} (ket : Reg 9 → Qatlib.Foundations.PureStateMath.QState I) (v : Sparse) :
    sv ket (negateSparse v) = -sv ket v := by
  induction v with
  | nil => simp [negateSparse, sv]
  | cons p v ih =>
    change sv ket ((p.1, cn p.2) :: negateSparse v) = -sv ket (p :: v)
    rw [sv_cons, sv_cons, cv_neg, neg_smul, ih]
    abel

private theorem sv_flatten {I : Type*} (ket : Reg 9 → Qatlib.Foundations.PureStateMath.QState I) (v : List Sparse) :
    sv ket v.flatten = (v.map (sv ket)).sum := by
  induction v with
  | nil => rfl
  | cons s v ih => simp only [List.flatten_cons, sv_append, ih, List.map_cons, List.sum_cons]

private theorem sv_ofFn {I : Type*} (ket : Reg 9 → Qatlib.Foundations.PureStateMath.QState I) {n : ℕ}
    (ps : Fin n → Reg 9 × Coeff) :
    sv ket (List.ofFn ps) = ∑ i, cv (ps i).2 • ket (ps i).1 := by
  unfold sv
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

theorem expected_value {I : Type*} (ket : Reg 9 → Qatlib.Foundations.PureStateMath.QState I) (a : Fin 4) :
    sv ket (expected a) = ∑ j : Fin 3, ∑ r : Fin 8, cv (outputCoeff a j r) • ket (basis (contextFree a) j r) := by
  rw [expected, sv_flatten, List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro j _
  exact sv_ofFn ket (fun r : Fin 8 => (basis (contextFree a) j r, outputCoeff a j r))

private def columnCheck (a : Fin 4) : Bool :=
  (collect (sparseRun atoms [(input a, co)] ++ negateSparse (expected a))).isEmpty

private theorem columns_checked (a : Fin 4) : columnCheck a = true := by
  fin_cases a <;> decide +kernel

/-- All actual clean columns in every register and at every injective physical
placement, including off-context coherent amplitudes and clean AND work. -/
theorem columns {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire)
    (outside : Reg N) (a : Fin 4) :
    Run 1 (finiteCodeCircuit N (word wire)) (Qatlib.Foundations.PureStateMath.Ket (embed wire outside (input a))) =
      ∑ j : Fin 3, ∑ r : Fin 8, cv (outputCoeff a j r) •
        Qatlib.Foundations.PureStateMath.Ket (embed wire outside (basis (contextFree a) j r)) := by
  let ket := fun z => Qatlib.Foundations.PureStateMath.Ket (embed wire outside z)
  have hinput : Qatlib.Foundations.PureStateMath.Ket (embed wire outside (input a)) = sv ket [(input a, co)] := by
    simp [sv, cv_one, ket]
  rw [finite_phase_word_run, hinput]
  change ApplyGate (finiteCodeWordMatrix N (atoms.flatMap (atomCode wire))) _ = _
  rw [sparseRun_sound wire hinj outside atoms atoms_legal]
  rw [← expected_value ket a]
  have hc := columns_checked a
  change (collect (sparseRun atoms [(input a, co)] ++ negateSparse (expected a))).isEmpty = true at hc
  have hz := List.isEmpty_iff.mp hc
  have hv := congrArg (sv ket) hz
  rw [sv_collect, sv_append, sv_negate, sv_nil] at hv
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using hv)

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle.LocalRecipe
