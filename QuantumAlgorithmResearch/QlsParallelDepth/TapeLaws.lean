module

public import QuantumAlgorithmResearch.QlsParallelDepth.PhysicalTape

/-!

Legality and exact cleanup for joined physical query tapes.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.TapeLaws

open PhysicalTape FixedGates

theorem legal_append {n aw slots vw : ℕ} (p q : Tape n aw slots vw) :
    (p ++ q).Legal ↔ p.Legal ∧ q.Legal := by
  constructor
  · intro h
    exact ⟨fun L hL => h L (List.mem_append_left _ hL), fun L hL => h L (List.mem_append_right _ hL)⟩
  · rintro ⟨hp, hq⟩ L hL
    exact (List.mem_append.mp hL).elim (hp L) (hq L)

theorem legal_serial {n aw slots vw : ℕ} (word : List (Gate n))
    (h : reflectionLegal (word.map denote)) :
    (serial (aw := aw) (slots := slots) (vw := vw) word).Legal := by
  intro L hL
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hL
  refine ⟨?_, by simp⟩
  intro op hop
  have h' := h (denote g) (List.mem_map.mpr ⟨g, hg, rfl⟩)
  obtain rfl := List.mem_singleton.mp hop
  cases g <;> first | exact True.intro | exact h'

theorem legal_read {n aw slots vw : ℕ} (q : Read n aw slots vw) (h : q.Legal) :
    Tape.Legal [[.query q]] := by
  intro L hL
  obtain rfl := List.mem_singleton.mp hL
  refine ⟨?_, by simp⟩
  intro op ho
  obtain rfl := List.mem_singleton.mp ho
  exact h

/-- Reversing a layer preserves each support and its disjointness. -/
theorem legal_adjoint {n aw slots vw : ℕ} (p : Tape n aw slots vw) (h : p.Legal) :
    (PhysicalTape.adjoint p).Legal := by
  have hs (op : Op n aw slots vw) : op.inverse.support = op.support := by
    cases op with
    | gate g => cases g <;> rfl
    | query q => rfl
  have hl (op : Op n aw slots vw) : op.inverse.Legal ↔ op.Legal := by
    cases op with
    | gate g => cases g <;> rfl
    | query q => rfl
  intro R hR
  obtain ⟨L, hm, rfl⟩ := List.mem_map.mp hR
  obtain ⟨ho, hd⟩ := h L (List.mem_reverse.mp hm)
  refine ⟨?_, ?_⟩
  · intro op hop
    obtain ⟨old, hm', rfl⟩ := List.mem_map.mp hop
    exact (hl old).mpr (ho old (List.mem_reverse.mp hm'))
  · rw [List.pairwise_map, List.pairwise_reverse]
    simp only [hs]
    exact hd.imp (fun h => h.symm)

theorem matrix_append {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (p q : Tape n aw slots vw) :
    matrix D (p ++ q) = matrix D q * matrix D p := by
  simp only [matrix, List.flatten_append, wordMatrix_append]

/-- A legal tape followed by its emitted adjoint uncomputes every
wire of the state, with the reverse queries still counted. -/
theorem run_rewind {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (p : Tape n aw slots vw)
    (h : p.Legal) (ψ : QState (Reg n)) :
    PhysicalTape.run D (PhysicalTape.adjoint p) (PhysicalTape.run D p ψ) = ψ := by
  have hu : (matrix D p)ᴴ * matrix D p = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (matrix_unitary D p h)
  rw [PhysicalTape.run_matrix, matrix_adjoint _ _ h, PhysicalTape.run_matrix, ← applyGate_mul,
    hu, applyGate_one]

end QuantumAlgorithmResearch.QlsParallelDepth.TapeLaws
