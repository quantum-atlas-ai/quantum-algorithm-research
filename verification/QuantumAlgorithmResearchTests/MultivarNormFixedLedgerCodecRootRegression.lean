import QuantumAlgorithmResearch.MultivarNorm.FixedLedgerRootDriver
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
open Qatlib.Concepts.SdpDuality.StrongDuality

namespace Tests.MultivarNormFixedLedgerCodecRoot
open QuantumAlgorithmResearch.MultivarNorm
open GaussianTraversal CompactTailShared GaussianIndexGeneration

/-- Literal local contract, including both scalar values and all retained fees. -/
example {α : Type} {n : ℕ} (C aw ac bw bc cw cc : ℕ)
    (child : FixedLedgerCodecJoin.Result C.size α n)
    (hw : aw+bw+cw+child.bits.observed.spine.arithmetic.work ≤ C)
    (hc : ac+bc+cc+child.bits.observed.spine.arithmetic.cells ≤ C)
    (hchild : child.cells ≤ child.work) :
    let out := FixedLedgerCodecRoot.join C aw ac bw bc cw cc child hw hc
    out.workValue = aw+bw+cw+child.bits.observed.spine.arithmetic.work ∧
    out.cellsValue = ac+bc+cc+child.bits.observed.spine.arithmetic.cells ∧
    out.words.workBits.length = C.size ∧ out.words.cellsBits.length = C.size ∧
    out.cells ≤ out.work ∧ out.codecWork ≤ child.codecWork+80*(C.size+1)^2 ∧
    out.work ≤ child.work+200*(C.size+1)^2 :=
  FixedLedgerCodecRoot.join_spec C aw ac bw bc cw cc child hw hc hchild

/-- Original inputs supply every cap; no words or intermediate bounds are requested. -/
example (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    let C := workCap k r D (compactTailRunTraceExponent k r D*B.size+1)
    let out := FixedLedgerRootDriver.indexedListDriver k r D v A B hB hv hA
    out.observed = CompactTailFixedLedger.indexedListDriver v A D ∧
    out.observed.value.observed.assembled.arithmetic.value = compactTailTables v A D ∧
    out.observed.value.observed.assembled.arithmetic.cells ≤
      out.observed.value.observed.assembled.arithmetic.work ∧
    out.observed.value.observed.assembled.arithmetic.work ≤ C ∧
    out.observed.adds = 8*D+6 ∧
    out.words.workBits.length = C.size ∧ out.words.cellsBits.length = C.size ∧
    out.cells ≤ out.work ∧ out.work ≤ (140*D+200)*(C.size+1)^2 ∧
    out.ledger.codecWork ≤ (60*D+80)*(C.size+1)^2 :=
  FixedLedgerRootDriver.indexedListDriver_spec k r D v A B hB hv hA

private theorem saved_word_fields {w : ℕ} {α : Type} {workOf cellsOf : α → ℕ}
    (out : FixedLedgerRootDriver.Result w α workOf cellsOf) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue out.words.workBits = workOf out.observed ∧
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue out.words.cellsBits = cellsOf out.observed ∧
    out.words.workBits = out.ledger.words.workBits ∧
    out.words.cellsBits = out.ledger.words.cellsBits :=
  ⟨out.words.workValue,out.words.cellsValue,rfl,rfl⟩

/-- These are root words, bound to the final indexed scalar ledger. -/
example (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    let out := FixedLedgerRootDriver.indexedListDriver k r D v A B hB hv hA
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue out.words.workBits = out.observed.value.observed.assembled.arithmetic.work ∧
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue out.words.cellsBits = out.observed.value.observed.assembled.arithmetic.cells ∧
    out.words.workBits = out.ledger.words.workBits ∧
    out.words.cellsBits = out.ledger.words.cellsBits :=
  saved_word_fields (FixedLedgerRootDriver.indexedListDriver k r D v A B hB hv hA)

/-- The actual list entry retains the whole root result, not merely its total fee. -/
example {k r : ℕ} (C : ℕ)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k) (D : ℕ)
    (h : CompactTailFixedLedger.driverLedgerBound states hs letters hl v A D C C) :
    let cv := CompactTailObserved.conjugates states hs v
    let adj := CompactTailObserved.adjoints states hs letters hl A
    let initial := CompactTailObserved.outer states hs v cv.arithmetic.value
    let tails := FixedLedgerCodecRun.runList C states hs letters hl A adj.arithmetic.value
      D initial.arithmetic.value h.2.2
    ∃ hw hc, (FixedLedgerRootDriver.listDriverUsing C states hs letters hl v A D h).ledger =
      FixedLedgerCodecRoot.join C cv.arithmetic.work cv.arithmetic.cells
        adj.arithmetic.work adj.arithmetic.cells initial.arithmetic.work initial.arithmetic.cells
        tails.val.paid hw hc := by
  dsimp only
  refine ⟨?_,?_,rfl⟩
  all_goals
    have hv := congrArg FixedLedger.Observed.value
      (FixedLedgerCodecRun.runList C states hs letters hl A
        (CompactTailObserved.adjoints states hs letters hl A).arithmetic.value D
        (CompactTailObserved.outer states hs v
          (CompactTailObserved.conjugates states hs v).arithmetic.value).arithmetic.value
        h.2.2).property.1
    dsimp only [FixedLedgerCodecRun.Result.toFixed] at hv
    rw [hv]
  · exact h.1.2.2.2.1
  · exact h.2.1.2.2.2.1

/-- Indexing reuses the complete list root, including all four fee fields. -/
example (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    (FixedLedgerRootDriver.indexedListDriver k r D v A B hB hv hA).ledger =
      (FixedLedgerRootDriver.listDriverUsing (FixedLedgerRootDriver.inputCap k r D B)
        (generate r).value (generate_value r) (generate k).value (generate_value k) v A D
        (CompactTailFixedLedger.indexedListDriver_ledgerBound k r D v A B hB hv hA)).ledger := rfl

private def emptyV : Vector GaussianRational 0 := #v[]
private def emptyA : Vector (GaussianRationalTable 0) 0 := #v[]
private def emptyResult (D : ℕ) :=
  FixedLedgerRootDriver.indexedListDriver 0 0 D emptyV emptyA 2 (by decide)
    (by intro i; exact Fin.elim0 i) (by intro j; exact Fin.elim0 j)

example : (emptyResult 0).observed.adds = 6 ∧
    (emptyResult 0).work = 26 ∧ (emptyResult 0).cells = 6 ∧
    (emptyResult 0).ledger.bitWork = 18 ∧ (emptyResult 0).ledger.codecWork = 8 ∧
    (emptyResult 0).ledger.bitCells = 6 ∧ (emptyResult 0).ledger.codecCells = 0 := by
  decide +kernel

example : (emptyResult 1).observed.adds = 14 ∧
    (emptyResult 1).work = 44 ∧ (emptyResult 1).cells = 10 ∧
    (emptyResult 1).ledger.bitWork = 30 ∧ (emptyResult 1).ledger.codecWork = 14 ∧
    (emptyResult 1).ledger.bitCells = 10 ∧ (emptyResult 1).ledger.codecCells = 0 := by
  decide +kernel

example : (emptyResult 2).observed.adds = 22 ∧
    (emptyResult 2).work = 62 ∧ (emptyResult 2).cells = 14 ∧
    (emptyResult 2).ledger.bitWork = 42 ∧ (emptyResult 2).ledger.codecWork = 20 ∧
    (emptyResult 2).ledger.bitCells = 14 ∧ (emptyResult 2).ledger.codecCells = 0 ∧
    (emptyResult 2).ledger.workValue = 0 ∧ (emptyResult 2).ledger.cellsValue = 0 ∧
    (emptyResult 2).words.workBits = [] ∧ (emptyResult 2).words.cellsBits = [] := by
  decide +kernel

example : (emptyResult 2).observed.value.observed.assembled.arithmetic.value =
    #v[(#v[] : GaussianRationalTable 0),#v[],#v[]] := by
  decide +kernel

/-- The final addition must propagate the carry generated by the first three operands. -/
example : (LedgerBitAddition.merge4 3 [true] [true] [true] [true,false,false]).value =
    [false,false,true] := by decide +kernel

private theorem enc0 : BinomialStructural.encode 0 = ⟨[],1,0⟩ := by
  rw [BinomialStructural.encode,dite_eq_left rfl]
private theorem enc1 : BinomialStructural.encode 1 = ⟨[true],8,1⟩ := by
  rw [BinomialStructural.encode,dite_eq_right (by decide)]
  norm_num [Nat.div2_val,Nat.bodd,enc0]
private theorem enc3 : BinomialStructural.encode 3 = ⟨[true,true],18,2⟩ := by
  rw [BinomialStructural.encode,dite_eq_right (by decide)]
  norm_num [Nat.div2_val,Nat.bodd,enc1]
  all_goals decide

private def separate :=
  FixedLedgerCodecRoot.join 3 1 1 1 0 1 0
    (FixedLedgerCodecRun.zero (r:=0) 2).paid (by decide) (by decide)
private def regrouped :=
  FixedLedgerCodecRoot.join 3 3 1 0 0 0 0
    (FixedLedgerCodecRun.zero (r:=0) 2).paid (by decide) (by decide)

/-- Equal scalar totals do not permit replacing the three actual encodings by regrouping. -/
example : separate.workValue = 3 ∧ separate.cellsValue = 1 ∧
    separate.words.workBits = [true,true] ∧ separate.words.cellsBits = [true,false] ∧
    separate.codecWork = 51 ∧ separate.codecCells = 4 ∧
    regrouped.workValue = 3 ∧ regrouped.cellsValue = 1 ∧
    regrouped.words.workBits = separate.words.workBits ∧
    regrouped.words.cellsBits = separate.words.cellsBits ∧
    regrouped.codecWork = 47 ∧ regrouped.codecCells = 3 := by
  simp only [separate,regrouped,FixedLedgerCodecRoot.join,FixedLedgerCodecJoin.encodePair,
    enc0,enc1,enc3]
  decide +kernel

private def nonemptyV : Vector GaussianRational 1 := #v[1]
private def noLetters : Vector (GaussianRationalTable 1) 0 := #v[]
private def nonemptyBase :=
  FixedLedgerRootDriver.indexedListDriver 0 1 0 nonemptyV noLetters 2 (by decide)
    (by intro i; have hi : i = 0 := Subsingleton.elim _ _; subst i; decide)
    (by intro j; exact Fin.elim0 j)

example : 0 < nonemptyBase.observed.value.observed.assembled.arithmetic.work ∧
    nonemptyBase.observed.adds = 6 := by
  have hv := FixedLedgerRootDriver.indexedListDriver_value_eq 0 1 0 nonemptyV noLetters 2
    (by decide)
    (by intro i; have hi : i = 0 := Subsingleton.elim _ _; subst i; decide)
    (by intro j; exact Fin.elim0 j)
  change nonemptyBase.observed = _ at hv
  rw [hv]
  decide +kernel

private theorem encode_cells (n : ℕ) :
    (BinomialStructural.encode n).cells = n.size := (BinomialStructural.encode_spec n).2.1
private theorem decode_cells (bs : List Bool) :
    (BinomialStructural.decode bs).cells = 0 := (BinomialStructural.decode_spec bs).2.1

/-- Unlike the return-only entry, nonempty depth zero pays actual root encoder cells. -/
example : 0 < nonemptyBase.ledger.codecCells := by
  simp only [nonemptyBase,FixedLedgerRootDriver.indexedListDriver,
    FixedLedgerRootDriver.listDriverUsing,FixedLedgerCodecRoot.join,
    FixedLedgerCodecRun.runList,FixedLedgerCodecRun.zero,FixedLedgerCodecJoin.encodePair,
    encode_cells,decode_cells]
  decide +kernel

#print axioms LedgerBitAddition.merge4_spec
#print axioms FixedLedgerCodecRoot.join_spec
#print axioms FixedLedgerCodecRoot.join_bound
#print axioms FixedLedgerRootDriver.indexedListDriver_value_eq
#print axioms FixedLedgerRootDriver.indexedListDriver_spec

end Tests.MultivarNormFixedLedgerCodecRoot
