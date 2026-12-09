module

import QuantumAlgorithmResearch.SinglePairResistance.UniformComplexity

/-!

Strict consumers of the physical upper bound, full-class main lower bound, and independent
replacement of legal port orders.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped Classical

noncomputable section

namespace QuantumAlgorithmResearchTests.SinglePairResistanceFullClass

open QuantumAlgorithmResearch.SinglePairResistance

/-- Reversing the order of every row keeps the same legal graph and endpoints. -/
private def reversePorts {V : Type*} [Fintype V] {s t : V} (G : PromisedNetwork s t) :
    PromisedNetwork s t :=
  { G with
    neighbors := fun v => (G.neighbors v).reverse
    covers := fun u v => by simpa using G.covers u v
    nodup := fun u => List.nodup_reverse.mpr (G.nodup u)
    cap := fun u => by simpa using G.cap u
    sourceDegree := by simpa using G.sourceDegree
    sinkDegree := by simpa using G.sinkDegree }

/-- One physical scan applies both to any legal table and to its reversed port ordering. -/
theorem same_scan_with_reversed_ports {V : Type*} [Fintype V] (s t : V)
    [Fintype (BitVec (PortCode.width V))]
    [Fintype (PortAddress V → BitVec (PortCode.width V))] :
    ∃ P : Query.Program (PortAddress V) (BitVec (PortCode.width V) ×
        (PortAddress V → BitVec (PortCode.width V))) (13 * Fintype.card V),
      ∀ (G : PromisedNetwork s t) (E : ℝ → Prop),
        Query.probability P.outcome E
          (P.run (ScanCircuit.oracle (G.words PortCode.encode)) Fin.elim0 (13 * Fintype.card V)) =
          (if E G.resistance then 1 else 0) ∧
        Query.probability P.outcome E
          (P.run (ScanCircuit.oracle ((reversePorts G).words PortCode.encode)) Fin.elim0
            (13 * Fintype.card V)) =
          (if E G.resistance then 1 else 0) := by
  obtain ⟨P, h⟩ := PromisedNetwork.uniform_word_scan s t PortCode.encode PortCode.decode
    PortCode.degree_roundtrip PortCode.empty_roundtrip PortCode.edge_roundtrip
  exact ⟨P, fun G E => ⟨h G E, h (reversePorts G) E⟩⟩

/-- At main precision, one fixed-size physical scan and the lower bound for algorithms with
general finite instruments and POVMs quantify over the same full promise class. -/
theorem main_precision {a T : ℕ} (ha : 0 < a) (W H O : Type*)
    [Fintype W] [Fintype H] [Fintype O]
    [Fintype (BitVec (PortCode.width (Direct.Vertex (Direct.completeSize a))))]
    [Fintype (PortAddress (Direct.Vertex (Direct.completeSize a)) →
      BitVec (PortCode.width (Direct.Vertex (Direct.completeSize a))))] :
    let V := Direct.Vertex (Direct.completeSize a)
    let s : V := (false, Direct.root (Direct.completeSize a))
    let t : V := (true, Direct.root (Direct.completeSize a))
    let n := Fintype.card V
    let w := PortCode.width V
    (∃ P : Query.Program (PortAddress V) (BitVec w × (PortAddress V → BitVec w)) (13 * n),
      ∀ (G : PromisedNetwork s t) (E : ℝ → Prop),
        Query.probability P.outcome E
          (P.run (ScanCircuit.oracle (G.words PortCode.encode)) Fin.elim0 (13 * n)) =
          if E G.resistance then 1 else 0) ∧
    (∀ P : ComplexQuery.MeasuredProgram (PortAddress V) w W H O T,
      (∀ G : PromisedNetwork s t,
        (2 : ℝ) / 3 ≤ P.outputProbability (G.words PortCode.encode)
          (Acceptable (1 / (2 * (n : ℝ) ^ 2)) G.resistance)) →
      (n : ℝ) / 10368 ≤ T) :=
  fullClass_main_bounds ha PortCode.encode PortCode.decode PortCode.degree_roundtrip
    PortCode.empty_roundtrip PortCode.edge_roundtrip

end QuantumAlgorithmResearchTests.SinglePairResistanceFullClass
