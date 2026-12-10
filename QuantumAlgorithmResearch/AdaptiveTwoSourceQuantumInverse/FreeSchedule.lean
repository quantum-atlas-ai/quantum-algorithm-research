module

public import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.FreeInstrument
import Mathlib.Data.List.OfFn

/-!

# Joining free instruments along the charged clock
-/

namespace QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse

open Finset
open scoped BigOperators

@[expose] public section

variable {I H A : Type} [Fintype I] [Fintype H] [Fintype A] [DecidableEq H] {T : ℕ}

/-- A history schedule specifies each finite free circuit between consecutive charged
calls. Its outgoing paths are indexed by the actual resolved boundaries of that circuit.
Halted histories can run free terminal operations and remain halted. -/
structure FreeInstrumentSchedule (I H A : Type) [Fintype I] [Fintype H] [Fintype A]
    [DecidableEq H] (T : ℕ) where
  layout : I ≃ H × A
  initial : Amplitudes I
  initial_bound : ‖initial‖ ≤ 1
  live : ℕ → Finset H
  initial_live : ∀ h ∉ live 0, historySlice layout initial h = 0
  oracle : AmplitudeOperator A
  oracle_skew : oracle ∈ skewAdjoint (AmplitudeOperator A)
  oracle_contracts : ‖oracle‖ ≤ 1
  action : Fin T → H → OracleAction
  parent : Fin T → H → H
  parent_live : ∀ i j, j ∈ live (i.val + 1) → parent i j ∈ live i.val
  segment : Fin T → H → FreeInstrumentTree A Unit
  childIndex : ∀ i h, h ∈ live i.val →
    {j // j ∈ (live (i.val + 1)).filter (fun j => parent i j = h)} ≃
      Fin (segment i h).collapse.length
  halted_stays : ∀ i (hn : i.val + 1 < T) j, j ∈ live (i.val + 1) →
    action i (parent i j) = .halted → action ⟨i.val + 1, hn⟩ j = .halted

namespace FreeInstrumentSchedule

variable (P : FreeInstrumentSchedule I H A T)

/-- An edge operator is the product of the real Kraus choices in its free circuit. -/
noncomputable def resolve (i : Fin T) (j : H) : AmplitudeOperator A :=
  if hj : j ∈ (P.live (i.val + 1)).filter (fun u => P.parent i u = P.parent i j) then
    let hp := P.parent_live i j (mem_filter.mp hj).1
    ((P.segment i (P.parent i j)).collapse.get (P.childIndex i (P.parent i j) hp ⟨j, hj⟩)).2
  else 0

/-- The map assigned to a resolved child is the operator at its enumerated free path. -/
theorem resolve_on_fiber (i : Fin T) (h : H)
    (hh : h ∈ P.live i.val)
    (j : {j // j ∈ (P.live (i.val + 1)).filter (fun j => P.parent i j = h)}) :
    P.resolve i j =
      ((P.segment i h).collapse.get (P.childIndex i h hh j)).2 := by
  obtain ⟨j, hj⟩ := j
  obtain ⟨hLive, hParent⟩ := mem_filter.mp hj
  subst h
  simp [resolve, hLive]

/-- The complete instrument follows from the actual free tree; it is independent of
the angle and preserves all outcomes, including duplicate reported labels. -/
theorem resolve_complete (i : Fin T) (h : H) (hh : h ∈ P.live i.val) (ψ : Amplitudes A) :
    (∑ j ∈ (P.live (i.val + 1)).filter (fun j => P.parent i j = h),
      ‖P.resolve i j ψ‖ ^ 2) = ‖ψ‖ ^ 2 := by
  let js := (P.live (i.val + 1)).filter (fun j => P.parent i j = h)
  let ls := (P.segment i h).collapse
  calc
    _ = ∑ j : js, ‖P.resolve i j ψ‖ ^ 2 := by
      rw [Finset.univ_eq_attach]
      exact (Finset.sum_attach js (fun j => ‖P.resolve i j ψ‖ ^ 2)).symm
    _ = ∑ j : Fin ls.length, ‖(ls.get j).2 ψ‖ ^ 2 :=
      Fintype.sum_equiv (P.childIndex i h hh) _ _ fun j => by rw [P.resolve_on_fiber i h hh]
    _ = (ls.map fun p => ‖p.2 ψ‖ ^ 2).sum := by
      change ((List.finRange ls.length).map fun j => ‖(ls.get j).2 ψ‖ ^ 2).sum = _
      rw [← List.ofFn_eq_map]
      exact congrArg List.sum (List.ofFn_getElem_eq_map ls (fun p => ‖p.2 ψ‖ ^ 2))
    _ = _ := (P.segment i h).collapse_complete ψ

/-- Compile all free segments into the single-parent charged instrument tree. -/
noncomputable def resolveTree : InstrumentTree I H A T where
  layout := P.layout
  initial := P.initial
  initial_bound := P.initial_bound
  live := P.live
  initial_live := P.initial_live
  oracle := P.oracle
  oracle_skew := P.oracle_skew
  oracle_contracts := P.oracle_contracts
  action := P.action
  parent := P.parent
  parent_live := P.parent_live
  kraus := P.resolve
  complete := P.resolve_complete
  halted_stays := P.halted_stays

end FreeInstrumentSchedule

end
end QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse
