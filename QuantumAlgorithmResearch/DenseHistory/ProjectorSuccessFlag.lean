import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
import Qatlib.Concepts.QueryWordCore.AdjointCircuits
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit

/-!
A bounded, exact known-predicate MACRO consumer. The complete old space is
Reg m × S, including arbitrary simulation work, clocks and purifiers in S.
One actual reversible permutation XORs the OR of the m ancilla bits into a
new flag. Thus a false initial flag is false exactly on the original all-zero
ancilla event, with every other coordinate summed, without postselection.

This emits one known matrix macro, not a linear-cost elementary circuit.
It has one flag and no additional modeled work; native AND/work/synthesis
costs have NOT been obtained. A concrete finite-tag continuation is recorded
at the end. No unknown oracle, projector matrix or success law is read by
the constructor. In particular this does not replace O^2 by O for general PSD O.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.ProjectorSuccessFlag

open Matrix Qatlib
open scoped Classical BigOperators

abbrev Old (m : ℕ) (S : Type) := Reg m × S
abbrev Physical (m : ℕ) (S : Type) := Bool × Old m S

/-- Pure finite predicate: inspect exactly the m known ancilla positions. -/
def nonzero (m : ℕ) (x : Reg m) : Bool := (List.finRange m).any x

theorem nonzero_eq_false_iff (m : ℕ) (x : Reg m) :
    nonzero m x = false ↔ x = ZeroStr m := by
  have h : nonzero m x = false ↔ ∀ i : Fin m, x i = false := by
    simp [nonzero, List.any_eq_false]
  constructor
  · intro hx
    funext i
    exact h.mp hx i
  · intro hx
    apply h.mpr
    intro i
    exact congrFun hx i

/-- All old coordinates are retained; dirty incoming flags also have a
well-defined reversible action, but the event adapter initializes false. -/
def flip {S : Type} (m : ℕ) (x : Physical m S) : Physical m S :=
  (x.1 ^^ nonzero m x.2.1, x.2)

theorem flip_involutive {S : Type} (m : ℕ) : Function.Involutive (flip (S := S) m) := by
  rintro ⟨f,x,s⟩
  cases hn : nonzero m x <;> cases f <;> simp [flip, hn]

theorem zero_predicate (x : Reg 0) : nonzero 0 x = false := rfl

theorem one_predicate (x : Reg 1) : nonzero 1 x = x 0 := by
  have hr : List.finRange 1 = [(0 : Fin 1)] := by decide
  change (List.finRange 1).any x = x 0
  rw [hr]
  simp

theorem zero_flip {S : Type} (x : Physical 0 S) : flip 0 x = x := by
  rcases x with ⟨f,a,s⟩
  simp [flip, nonzero]

variable {S : Type} [Fintype S] [DecidableEq S]

/-- A specified oracle-independent reversible known macro. -/
noncomputable def gate (m : ℕ) : Matrix (Physical m S) (Physical m S) ℂ :=
  permMatrix (flip m)

omit [Fintype S] in
theorem gate_entry (m : ℕ) (x y : Physical m S) :
    gate m x y = if x = flip m y then (1 : ℂ) else 0 := rfl

noncomputable def word (m : ℕ) : List (AdjointStep (Physical m S)) := [.gate (gate m)]

theorem gate_unitary (m : ℕ) : gate (S := S) m ∈ Matrix.unitaryGroup _ ℂ :=
  permMatrix_unitary (flip_involutive m)

theorem gate_adjoint (m : ℕ) : (gate (S := S) m)ᴴ = gate m :=
  permMatrix_conjTranspose (flip_involutive m)

/-- The macro is still emitted and charged at m=0, where its action is I. -/
theorem resources (m : ℕ) : WellFormedAdjointCircuit (word (S := S) m) ∧
    (word (S := S) m).length = 1 ∧ adjointQueryCount (word (S := S) m) = 0 ∧
    adjointGateCount (word (S := S) m) = 1 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simpa only [word, Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.gate_cons_iff,
    Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.nil, and_true] using gate_unitary (S := S) m

theorem evaluate_matrix (m : ℕ) (W : Matrix (Physical m S) (Physical m S) ℂ) :
    evaluate W (word m) = gate m := by
  simp only [word, evaluate, instructionMatrix, Matrix.mul_one]

theorem basis (m : ℕ) (W : Matrix (Physical m S) (Physical m S) ℂ)
    (x : Physical m S) : evaluate W (word m) *ᵥ Qatlib.Foundations.PureStateMath.Ket x = Qatlib.Foundations.PureStateMath.Ket (flip m x) := by
  rw [evaluate_matrix]
  exact applyGate_permMatrix_ket (flip_involutive m) x

/-- Only the new flag is initialized; all old amplitudes may be entangled. -/
noncomputable def frame (m : ℕ) : Matrix (Physical m S) (Old m S) ℂ := encodingFiber false

theorem frame_isometry (m : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (frame (S := S) m) :=
  encodingFiber_isIsometry false

theorem frame_apply (m : ℕ) (psi : Qatlib.Foundations.PureStateMath.QState (Old m S)) (f : Bool) (x : Old m S) :
    (frame m *ᵥ psi) (f,x) = if f = false then psi x else 0 := by
  cases f <;> simp [frame, encodingFiber, Matrix.mulVec, dotProduct]

/-- Actual execution of the emitted known word, with a fresh false flag. -/
noncomputable def output (m : ℕ) (W : Matrix (Physical m S) (Physical m S) ℂ)
    (psi : Qatlib.Foundations.PureStateMath.QState (Old m S)) : Qatlib.Foundations.PureStateMath.QState (Physical m S) :=
  evaluate W (word m) *ᵥ (frame m *ᵥ psi)

theorem output_apply (m : ℕ) (W : Matrix (Physical m S) (Physical m S) ℂ)
    (psi : Qatlib.Foundations.PureStateMath.QState (Old m S)) (f : Bool) (x : Reg m) (s : S) :
    output m W psi (f,(x,s)) = if f = nonzero m x then psi (x,s) else 0 := by
  unfold output
  rw [evaluate_matrix]
  change ApplyGate (permMatrix (flip m)) (frame m *ᵥ psi) (f,(x,s)) = _
  rw [applyGate_permMatrix (flip_involutive m), frame_apply]
  cases hn : nonzero m x <;> cases f <;> simp [flip, hn]

/-- Complete Born-event identity. No normalization, independent-branch,
product-input, clean-old-work or supplied-probability premise is used. -/
theorem whole_born (m : ℕ) (W : Matrix (Physical m S) (Physical m S) ℂ)
    (psi : Qatlib.Foundations.PureStateMath.QState (Old m S)) :
    Qatlib.Foundations.PureStateMath.MeasureProb (output m W psi) {x | x.1 = false} =
      Qatlib.Foundations.PureStateMath.MeasureProb psi {x | x.1 = ZeroStr m} := by
  have hm (x : Reg m) (s : S) :
      BornProb (output m W psi) (false,(x,s)) =
        if x = ZeroStr m then BornProb psi (x,s) else 0 := by
    have hz : (false = nonzero m x) ↔ x = ZeroStr m :=
      (eq_comm : false = nonzero m x ↔ nonzero m x = false).trans
        (nonzero_eq_false_iff m x)
    unfold BornProb
    rw [output_apply]
    by_cases hx : x = ZeroStr m
    · rw [if_pos (hz.mpr hx), if_pos hx]
    · rw [if_neg (fun h => hx (hz.mp h)), if_neg hx]
      simp
  simp only [Qatlib.Foundations.PureStateMath.MeasureProb, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [↓reduceIte, hm]
  have hs (x : Reg m) :
      (∑ s : S, if x = ZeroStr m then BornProb psi (x,s) else 0) =
        if x = ZeroStr m then ∑ s : S, BornProb psi (x,s) else 0 := by
    by_cases hx : x = ZeroStr m <;> simp [hx]
  simp_rw [hs]
  simp

theorem word_literal_adjoint (m : ℕ) : Qatlib.Concepts.CoherentSim.CoherentOAA.adjointCircuit (word (S := S) m) = word m := by
  simp [word, Qatlib.Concepts.CoherentSim.CoherentOAA.adjointCircuit, adjointInstruction, gate_adjoint]

theorem inverse_resources (m : ℕ) :
    WellFormedAdjointCircuit (Qatlib.Concepts.CoherentSim.CoherentOAA.adjointCircuit (word (S := S) m)) ∧
    (Qatlib.Concepts.CoherentSim.CoherentOAA.adjointCircuit (word (S := S) m)).length = 1 ∧
    adjointQueryCount (Qatlib.Concepts.CoherentSim.CoherentOAA.adjointCircuit (word (S := S) m)) = 0 ∧
    adjointGateCount (Qatlib.Concepts.CoherentSim.CoherentOAA.adjointCircuit (word (S := S) m)) = 1 := by
  rw [word_literal_adjoint]
  exact resources m

/-!
Native continuation, deliberately NOT asserted by this macro theorem:
* Existing `TaylorLengthFlags.equalityInstructions m 0` computes XOR equality
  into its final output bit and restores all `(TaylorConstantCompare.eqProgram
  m 0).nodes` clean node bits. Append one actual X on that output bit to obtain
  XOR(!allZero). The finite node bound is `eqProgram_nodes_le m 0`, at most
  20*m+10, and `equality_resources m 0` gives <=600*m+301 tags before that X.
* Its real layout is [m ancilla, nodes clean, flag]; reindex to this file's
  [flag,m ancilla,S] WITH the node work retained, tensor identity on S, and prove
  the full clean-node intertwining from `equality_basis`/Boolean-DAG coherent
  semantics. That would give the real <=600*m+302 tag fee; no such emitted
  elementary word or work-restoration bridge is claimed here.
* m=0 and m=1 are already total in those producers. No Fin 0 target is needed:
  the actual output suffix always has one bit. Do not replace dirty node work
  by the clean-node law or postselect any old simulator work in whole_born.
-/

end QuantumAlgorithmResearch.DenseHistory.ProjectorSuccessFlag
