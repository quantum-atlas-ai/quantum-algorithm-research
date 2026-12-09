module

public import QuantumAlgorithmResearch.SinglePairResistance.PromisedResistance
public import QuantumAlgorithmResearch.SinglePairResistance.MeasuredQuery
public import QuantumAlgorithmResearch.SinglePairResistance.ScanCircuit

/-!

The main-precision matching bounds on one full promise class. Only the lower-bound proof
substitutes the explicit hard family.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped Classical

noncomputable section

namespace QuantumAlgorithmResearch.SinglePairResistance

/-- The number of public vertices on the infinite sequence of hard instances. -/
theorem completeMgg_card (a : ℕ) :
    Fintype.card (Direct.Vertex (Direct.completeSize a)) = 4 * 4 ^ a - 2 := by
  rw [Direct.card_vertex]
  have h : 0 < 4 ^ a := Nat.pow_pos (by decide)
  unfold Direct.completeSize
  omega

variable {w T : ℕ} {W H O : Type*}

/-- The physical response word for any input is its literal answer encoded in the public format. -/
def PromisedNetwork.words {V : Type*} [Fintype V] {s t : V}
    (G : PromisedNetwork s t) (encode : Direct.Reply V → BitVec w) : PortAddress V → BitVec w :=
  fun p => encode (G.answer p)

variable [Fintype (BitVec w)] [Fintype W] [Fintype H] [Fintype O]

/-- Restrict a general adaptive algorithm promised success on the entire graph class to the
explicit MGG graphs. The reduction preserves its event probabilities and worst-case call budget. -/
theorem fullClass_main_lower {a : ℕ} (ha : 0 < a)
    (encode : Direct.Reply (Direct.Vertex (Direct.completeSize a)) → BitVec w)
    (P : ComplexQuery.MeasuredProgram (PortAddress (Direct.Vertex (Direct.completeSize a))) w W H O T)
    (success : ∀ G : PromisedNetwork (false, Direct.root (Direct.completeSize a))
        (true, Direct.root (Direct.completeSize a)),
      2 / 3 ≤ P.outputProbability (G.words encode)
        (Acceptable (1 / (2 * (Fintype.card (Direct.Vertex (Direct.completeSize a)) : ℝ) ^ 2))
          G.resistance)) :
    (Fintype.card (Direct.Vertex (Direct.completeSize a)) : ℝ) / 10368 ≤ (T : ℝ) := by
  apply Direct.completeMgg_main_lower ha encode (((W × (H × Option O)) × BitVec w) × Bool)
    P.record.defer.pad.realify
  intro x
  let G := Direct.completeMggNetwork ha x
  have hw : ∀ p, encode (Direct.answer (Direct.completeMgg a) x p) = G.words encode p := by
    intro p
    change encode _ = encode (G.answer p)
    rw [Direct.completeMggNetwork_answer ha x p]
  rw [P.compile_probability (Direct.wordOracle (Direct.completeMgg a) encode _) x
    (G.words encode) (fun ψ p b => by rw [Direct.wordOracle_act, hw])]
  rw [← Direct.completeMggNetwork_resistance ha x]
  exact success G

namespace PortCode

variable (V : Type*) [Fintype V]

/-- The finite legal reply alphabet for the public vertex type. -/
abbrev Token := Option (Fin 13 ⊕ (V × Bool))

/-- A sufficient public word width. Query cost counts a full word. -/
def width : ℕ := Fintype.card (Token V)

variable {V}

/-- Encode a legal reply as its public finite alphabet index. -/
def encode (r : Direct.Reply V) : BitVec (width V) :=
  let token : Token V := match r with
    | .empty => none
    | .degree k => if h : k < 13 then some (.inl ⟨k,h⟩) else none
    | .edge v b => some (.inr (v,b))
  let i := Fintype.equivFin (Token V) token
  BitVec.ofNatLT i.val (i.isLt.trans Nat.lt_two_pow_self)

/-- Decode a word, returning the empty symbol for unused encodings. -/
def decode (b : BitVec (width V)) : Direct.Reply V :=
  if h : b.toNat < width V then
    match (Fintype.equivFin (Token V)).symm ⟨b.toNat,h⟩ with
    | none => .empty
    | some (.inl k) => .degree k
    | some (.inr (v,bit)) => .edge v bit
  else .empty

/-- Every degree reply in the permitted range round-trips. -/
theorem degree_roundtrip (k : ℕ) (h : k ≤ 12) :
    decode (encode (.degree k : Direct.Reply V)) = .degree k := by
  have h' : k < 13 := by omega
  simp [decode, encode, h', show (Fintype.equivFin (Token V) (some (.inl ⟨k,h'⟩))).val <
    width V from (Fintype.equivFin (Token V) (some (.inl ⟨k,h'⟩))).isLt]

/-- The empty reply round-trips. -/
theorem empty_roundtrip : decode (encode (.empty : Direct.Reply V)) = .empty := by
  simp [decode, encode, show (Fintype.equivFin (Token V) none).val < width V from
    (Fintype.equivFin (Token V) none).isLt]

/-- Every neighbor and conductance reply round-trips. -/
theorem edge_roundtrip (v : V) (b : Bool) : decode (encode (.edge v b)) = .edge v b := by
  simp [decode, encode, show (Fintype.equivFin (Token V) (some (.inr (v,b)))).val <
    width V from (Fintype.equivFin (Token V) (some (.inr (v,b)))).isLt]

end PortCode

/-- Exact physical scan using any fixed public encoding and a decoder for its legal replies. -/
theorem PromisedNetwork.uniform_word_scan {V : Type*} [Fintype V]
    [Fintype (PortAddress V → BitVec w)] (s t : V)
    (encode : Direct.Reply V → BitVec w) (readWord : BitVec w → Direct.Reply V)
    (degree : ∀ k ≤ 12, readWord (encode (.degree k)) = .degree k)
    (empty : readWord (encode .empty) = .empty)
    (edge : ∀ v b, readWord (encode (.edge v b)) = .edge v b) :
    ∃ P : Query.Program (PortAddress V) (BitVec w × (PortAddress V → BitVec w))
        (13 * Fintype.card V), ∀ (G : PromisedNetwork s t) (E : ℝ → Prop),
      Query.probability P.outcome E (P.run (ScanCircuit.oracle (G.words encode)) Fin.elim0
        (13 * Fintype.card V)) = if E G.resistance then 1 else 0 := by
  let e : Fin (13 * Fintype.card V) ≃ PortAddress V := PromisedNetwork.scanAddress V
  let decode := fun table : PortAddress V → BitVec w =>
    PromisedNetwork.decode s t (fun i => readWord (table (e i)))
  refine ⟨ScanCircuit.program (A := PortAddress V) (w := w) e (s, none) decode, ?_⟩
  intro G E
  rw [ScanCircuit.probability_run]
  have replies (p : PortAddress V) : readWord (G.words encode p) = G.answer p := by
    obtain ⟨u, slot⟩ := p
    cases slot with
    | none => exact degree _ (G.cap u)
    | some k =>
      cases he : (G.neighbors u)[k.val]? <;>
        simp [PromisedNetwork.words, PromisedNetwork.answer, he, empty, edge]
  have eq : (fun i => readWord (G.words encode (e i))) = PromisedNetwork.scan G.answer :=
    funext fun i => replies (e i)
  change (if E (PromisedNetwork.decode s t (fun i => readWord (G.words encode (e i)))) then 1
    else 0) = _
  rw [eq, G.decode_scan]

/-- The main-precision lower bound and the exact full scan use the same promised-network
interface. The decoder is chosen before the graph, including before its port ordering. -/
theorem fullClass_main_bounds {a : ℕ}
    [Fintype (PortAddress (Direct.Vertex (Direct.completeSize a)) → BitVec w)] (ha : 0 < a)
    (encode : Direct.Reply (Direct.Vertex (Direct.completeSize a)) → BitVec w)
    (readWord : BitVec w → Direct.Reply (Direct.Vertex (Direct.completeSize a)))
    (degree : ∀ k ≤ 12, readWord (encode (.degree k)) = .degree k)
    (empty : readWord (encode .empty) = .empty)
    (edge : ∀ v b, readWord (encode (.edge v b)) = .edge v b) :
    (∃ P : Query.Program (PortAddress (Direct.Vertex (Direct.completeSize a)))
          (BitVec w × (PortAddress (Direct.Vertex (Direct.completeSize a)) → BitVec w))
          (13 * Fintype.card (Direct.Vertex (Direct.completeSize a))),
      ∀ (G : PromisedNetwork (false, Direct.root (Direct.completeSize a))
          (true, Direct.root (Direct.completeSize a))) (E : ℝ → Prop),
        Query.probability P.outcome E (P.run (ScanCircuit.oracle (G.words encode)) Fin.elim0
          (13 * Fintype.card (Direct.Vertex (Direct.completeSize a)))) =
            if E G.resistance then 1 else 0) ∧
    (∀ (P : ComplexQuery.MeasuredProgram (PortAddress (Direct.Vertex (Direct.completeSize a))) w W H O T),
      (∀ G : PromisedNetwork (false, Direct.root (Direct.completeSize a))
          (true, Direct.root (Direct.completeSize a)),
        2 / 3 ≤ P.outputProbability (G.words encode)
          (Acceptable (1 / (2 * (Fintype.card (Direct.Vertex (Direct.completeSize a)) : ℝ) ^ 2))
            G.resistance)) →
      (Fintype.card (Direct.Vertex (Direct.completeSize a)) : ℝ) / 10368 ≤ (T : ℝ)) :=
  ⟨PromisedNetwork.uniform_word_scan _ _ encode readWord degree empty edge,
    fun P => fullClass_main_lower ha encode P⟩

end QuantumAlgorithmResearch.SinglePairResistance
