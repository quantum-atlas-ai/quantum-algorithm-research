module

public import QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerStageProducers
public import QuantumAlgorithmResearch.MultivarNorm.FixedLedgerCodecStep
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Indices
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Traversal

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Paid saved-fold tables in one actual transfer step
Each product stage consumes the preceding saved value. Old scalar bounds
are used only in proofs; all supplemental fields come from actual runs.
-/
namespace QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerStepTables

open GaussianLedgerAssembly (Producer leaf toProducer)

structure Stages (k r : ℕ) where
  left : Producer (Vector (GaussianRationalTable r) k)
  terms : Producer (Vector (GaussianRationalTable r) k)
  next : Producer (GaussianRationalTable r)

def Stages.work {k r : ℕ} (s : Stages k r) := s.left.work+s.terms.work+s.next.work
def Stages.cells {k r : ℕ} (s : Stages k r) := s.left.cells+s.terms.cells+s.next.cells

def leftRef {k r : ℕ} (is : List (Fin r)) (hi : is = List.finRange r)
    (js : List (Fin k)) (hj : js = List.finRange k)
    (A : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r) :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing js hj (fun j => GaussianTraversal.tableUsing is hi
    (fun i l => Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift
      (GaussianStructural.dot (fun h : Fin r => A[j][i][h]) (fun h : Fin r => Y[h][l]) is)))

def termsRef {k r : ℕ} (is : List (Fin r)) (hi : is = List.finRange r)
    (js : List (Fin k)) (hj : js = List.finRange k)
    (left adj : Vector (GaussianRationalTable r) k) :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing js hj (fun j => GaussianTraversal.tableUsing is hi
    (fun i l => Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift
      (GaussianStructural.dot (fun h : Fin r => left[j][i][h]) (fun h : Fin r => adj[j][h][l]) is)))

def nextRef {k r : ℕ} (is : List (Fin r)) (hi : is = List.finRange r)
    (js : List (Fin k)) (terms : Vector (GaussianRationalTable r) k) :=
  GaussianTraversal.tableUsing is hi (fun i l => Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift
    (GaussianStructural.sum (fun j : Fin k => terms[j][i][l]) js))

def Matches {k r : ℕ} (is : List (Fin r)) (hi : is = List.finRange r)
    (js : List (Fin k)) (hj : js = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r)
    (s : Stages k r) : Prop :=
  let left := leftRef is hi js hj A Y
  let terms := termsRef is hi js hj left.arithmetic.value adj
  s.left.observed = left ∧ s.terms.observed = terms ∧
    s.next.observed = nextRef is hi js terms.arithmetic.value

def tableFactor (k r : ℕ) := 80*(2*k*(r*(r+1)+1)+r*(r+1))

private theorem stage_caps {k r : ℕ} (C : ℕ)
    (is : List (Fin r)) (hi : is = List.finRange r)
    (js : List (Fin k)) (hj : js = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r)
    (h : CompactTailFixedLedger.stepLedgerBound is hi js hj A adj Y C C) :
    let left := leftRef is hi js hj A Y
    let terms := termsRef is hi js hj left.arithmetic.value adj
    GaussianLedgerCommonCap.Caps C left ∧ GaussianLedgerCommonCap.Caps C terms ∧
      GaussianLedgerCommonCap.Caps C (nextRef is hi js terms.arithmetic.value) :=
  ⟨⟨h.1.1.1.1,h.2.1.1.1⟩,⟨h.1.1.2.1.1,h.2.1.2.1.1⟩,
    ⟨h.1.2.2.1.1,h.2.2.2.1.1⟩⟩

def cached {k r : ℕ} (C : ℕ)
    (is : List (Fin r)) (hi : is = List.finRange r)
    (js : List (Fin k)) (hj : js = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r)
    (h : CompactTailFixedLedger.stepLedgerBound is hi js hj A adj Y C C) :
    {s : Stages k r // Matches is hi js hj A adj Y s ∧
      s.cells ≤ s.work ∧ s.work ≤ tableFactor k r*(C.size+1)^2} :=
  have caps :
      let left := leftRef is hi js hj A Y
      let terms := termsRef is hi js hj left.arithmetic.value adj
      GaussianLedgerCommonCap.Caps C left ∧ GaussianLedgerCommonCap.Caps C terms ∧
        GaussianLedgerCommonCap.Caps C (nextRef is hi js terms.arithmetic.value) := by
    exact stage_caps C is hi js hj A adj Y h
  let lf := fun (j : Fin k) (i l : Fin r) =>
    GaussianStructural.dot (fun h : Fin r => A[j][i][h]) (fun h : Fin r => Y[h][l]) is
  let left := GaussianLedgerStageProducers.family C is hi js hj lf caps.1
  have leq : left.val.observed = leftRef is hi js hj A Y := left.property.1
  let tf := fun (j : Fin k) (i l : Fin r) =>
    GaussianStructural.dot (fun h : Fin r => left.val.observed.arithmetic.value[j][i][h])
      (fun h : Fin r => adj[j][h][l]) is
  have tc : GaussianLedgerCommonCap.Caps C
      (termsRef is hi js hj left.val.observed.arithmetic.value adj) := by
    rw [leq]
    exact caps.2.1
  let terms := GaussianLedgerStageProducers.family C is hi js hj tf tc
  have teq₀ : terms.val.observed = termsRef is hi js hj left.val.observed.arithmetic.value adj :=
    terms.property.1
  have teq : terms.val.observed = termsRef is hi js hj
      (leftRef is hi js hj A Y).arithmetic.value adj :=
    teq₀.trans (congrArg (fun z : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed (Vector (GaussianRationalTable r) k) =>
      termsRef is hi js hj z.arithmetic.value adj) leq)
  let nf := fun (i l : Fin r) =>
    GaussianStructural.sum (fun j : Fin k => terms.val.observed.arithmetic.value[j][i][l]) js
  have nc : GaussianLedgerCommonCap.Caps C (nextRef is hi js terms.val.observed.arithmetic.value) := by
    rw [teq]
    exact caps.2.2
  let next := GaussianLedgerStageProducers.table C is hi nf nc
  have neq₀ : next.val.observed = nextRef is hi js terms.val.observed.arithmetic.value :=
    next.property.1
  have neq : next.val.observed = nextRef is hi js
      (termsRef is hi js hj (leftRef is hi js hj A Y).arithmetic.value adj).arithmetic.value :=
    neq₀.trans (congrArg (fun z : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed (Vector (GaussianRationalTable r) k) =>
      nextRef is hi js z.arithmetic.value) teq)
  let s : Stages k r := ⟨left.val,terms.val,next.val⟩
  ⟨s,⟨leq,teq,neq⟩,
    Nat.add_le_add (Nat.add_le_add left.property.2.1 terms.property.2.1) next.property.2.1,by
      change left.val.work+terms.val.work+next.val.work ≤ _
      calc
        _ ≤ 80*k*(r*(r+1)+1)*(C.size+1)^2+
            80*k*(r*(r+1)+1)*(C.size+1)^2+
            80*r*(r+1)*(C.size+1)^2 :=
          Nat.add_le_add (Nat.add_le_add left.property.2.2 terms.property.2.2) next.property.2.2
        _ = tableFactor k r*(C.size+1)^2 := by unfold tableFactor; ring⟩

end QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerStepTables
