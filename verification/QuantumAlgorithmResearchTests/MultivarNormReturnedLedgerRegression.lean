import QuantumAlgorithmResearch.MultivarNorm.ReturnedLedgerAccounting
import QuantumAlgorithmResearch.MultivarNorm.StagedLedgerDriver
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
open Qatlib.Concepts.SdpDuality.StrongDuality

namespace Tests.MultivarNormReturnedLedger
open QuantumAlgorithmResearch.MultivarNorm

/- Original-input contract: no caller-supplied intermediate caps or paid budgets. -/
example (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    let C := ReturnedLedgerDriver.inputCap k r D B
    let out := ReturnedLedgerDriver.indexedListDriver k r D v A B hB hv hA
    out.observed = CompactTailFixedLedger.indexedListDriver v A D ∧
    out.observed.value.observed.assembled.arithmetic.value = compactTailTables v A D ∧
    out.observed.value.observed.assembled.arithmetic.cells ≤
      out.observed.value.observed.assembled.arithmetic.work ∧
    out.observed.value.observed.assembled.arithmetic.work ≤ C ∧
    out.observed.adds = 8*D+6 ∧
    out.words.workBits.length = C.size ∧ out.words.cellsBits.length = C.size ∧
    out.cells ≤ out.work ∧ out.work ≤ GaussianLedgerInitialization.workCap k r B+((GaussianLedgerStepTables.tableFactor k r+GaussianLedgerHead.tableFactor r+280)*D+200)*(C.size+1)^2 ∧
    out.ledger.codecWork ≤ GaussianLedgerInitialization.workCap k r B+((GaussianLedgerStepTables.tableFactor k r+GaussianLedgerHead.tableFactor r+120)*D+80)*(C.size+1)^2 :=
  ReturnedLedgerDriver.indexedListDriver_spec k r D v A B hB hv hA

private def empty (k D : ℕ) := ReturnedLedgerDriver.indexedListDriver k 0 D
  #v[] (Vector.replicate k (#v[] : GaussianRationalTable 0)) 2 (by decide)
  (fun i => Fin.elim0 i) (fun _ i => Fin.elim0 i)

example : (empty 0 0).work = 26 ∧ (empty 0 0).cells = 6 ∧
    (empty 0 1).work = 62 ∧ (empty 0 1).cells = 14 ∧
    (empty 0 2).work = 98 ∧ (empty 0 2).cells = 22 := by
  decide +kernel

/-- Empty matrices still traverse two nonempty letter lists at each step. -/
example : (empty 2 0).work = 46 ∧ (empty 2 0).cells = 10 ∧
    (empty 2 1).work = 122 ∧ (empty 2 1).cells = 26 ∧
    (empty 2 2).work = 198 ∧ (empty 2 2).cells = 42 ∧
    (empty 2 2).ledger.bitWork = 126 ∧ (empty 2 2).ledger.codecWork = 72 ∧
    (empty 2 2).ledger.workValue = 0 ∧ (empty 2 2).ledger.cellsValue = 0 ∧
    (empty 2 2).words.workBits = [] ∧ (empty 2 2).words.cellsBits = [] ∧
    (empty 2 2).observed.adds = 22 := by
  decide +kernel

example : (empty 2 2).observed.value.observed.assembled.arithmetic.value =
    #v[(#v[] : GaussianRationalTable 0),#v[],#v[]] := by
  decide +kernel

private def v : Vector GaussianRational 1 := #v[1]
private def a : Vector (GaussianRationalTable 1) 1 := #v[#v[#v[2]]]
private theorem hv : ∀ i : Fin 1, compactGaussianHeight v[i] ≤ 4 := by
  intro i; have hi : i=0 := Subsingleton.elim _ _; subst i; decide
private theorem ha : ∀ j i l : Fin 1, compactGaussianHeight a[j][i][l] ≤ 4 := by
  intro j i l
  have hj : j=0 := Subsingleton.elim _ _
  have hi : i=0 := Subsingleton.elim _ _
  have hl : l=0 := Subsingleton.elim _ _
  subst j; subst i; subst l; decide
private def positive (D : ℕ) := ReturnedLedgerDriver.indexedListDriver 1 1 D v a 4 (by decide) hv ha
private def previous (D : ℕ) := StagedLedgerDriver.indexedListDriver 1 1 D v a 4 (by decide) hv ha

example : (positive 2).observed.value.observed.assembled.arithmetic.value =
    #v[(#v[#v[5]] : GaussianRationalTable 1),#v[#v[4]],#v[#v[0]]] := by
  have h := ReturnedLedgerDriver.indexedListDriver_value_eq 1 1 2 v a 4 (by decide) hv ha
  change (positive 2).observed = _ at h
  rw [h]
  decide +kernel

/-- The original initialization is preserved, including at depth zero. -/
example : (positive 0).ledger.bitWork = 37272 ∧ (positive 0).ledger.bitCells = 2838 ∧
    (positive 0).ledger.codecWork = 5554 ∧ (positive 0).ledger.codecCells = 126 := by
  decide +kernel


/-- The actual head producer retains its complete old table observation. -/
example {r : ℕ} (C : ℕ) (is : List (Fin r)) (hi : is = List.finRange r)
    (X Y : GaussianRationalTable r)
    (h : GaussianLedgerCommonCap.Caps C (CompactTailObserved.tailAdd is hi X Y)) :
    let out := (GaussianLedgerHead.tailAdd C is hi X Y h).val
    out.observed = CompactTailObserved.tailAdd is hi X Y ∧
    out.cells ≤ out.work ∧ out.work ≤ 80*r*(r+1)*(C.size+1)^2 :=
  (GaussianLedgerHead.tailAdd C is hi X Y h).property

/-- Fee inheritance changes neither the scalar return nor its actual words. -/
example {α : Type} {w n : ℕ} (head : GaussianLedgerAssembly.Producer α)
    (out : FixedLedgerCodecJoin.Result w α n) :
    (GaussianLedgerHead.attach head out).bits.observed = out.bits.observed ∧
    (GaussianLedgerHead.attach head out).bits.words.workBits = out.bits.words.workBits ∧
    (GaussianLedgerHead.attach head out).bits.words.cellsBits = out.bits.words.cellsBits ∧
    (GaussianLedgerHead.attach head out).bits.bitWork = head.bitWork+out.bits.bitWork ∧
    (GaussianLedgerHead.attach head out).bits.bitCells = head.bitCells+out.bits.bitCells ∧
    (GaussianLedgerHead.attach head out).codecWork = head.codecWork+out.codecWork ∧
    (GaussianLedgerHead.attach head out).codecCells = head.codecCells+out.codecCells :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private abbrev C := ReturnedLedgerDriver.inputCap 1 1 2 4
private def head0 := (GaussianLedgerHead.tailAdd C [0] rfl
  (#v[#v[1]] : GaussianRationalTable 1) #v[#v[4]] (by constructor <;> decide +kernel)).val
private def head1 := (GaussianLedgerHead.tailAdd C [0] rfl
  (#v[#v[4]] : GaussianRationalTable 1) #v[#v[0]] (by constructor <;> decide +kernel)).val

/-- Both real returning tables enter all four root fields exactly once. -/
example : (positive 2).ledger.bitWork = 278794 ∧ (positive 2).ledger.bitCells = 20250 ∧
    (positive 2).ledger.codecWork = 45078 ∧ (positive 2).ledger.codecCells = 681 ∧
    (previous 2).ledger.bitWork+head0.bitWork+head1.bitWork = (positive 2).ledger.bitWork ∧
    (previous 2).ledger.bitCells+head0.bitCells+head1.bitCells = (positive 2).ledger.bitCells ∧
    (previous 2).ledger.codecWork+head0.codecWork+head1.codecWork = (positive 2).ledger.codecWork ∧
    (previous 2).ledger.codecCells+head0.codecCells+head1.codecCells = (positive 2).ledger.codecCells := by
  decide +kernel

example : head0.bitWork = 17132 ∧ head0.bitCells = 1236 ∧
    head0.codecWork = 2900 ∧ head0.codecCells = 36 ∧
    head1.bitWork = 17132 ∧ head1.bitCells = 1236 ∧
    head1.codecWork = 2900 ∧ head1.codecCells = 36 := by
  decide +kernel

example (D : ℕ) : (positive D).observed = (previous D).observed :=
  (ReturnedLedgerDriver.indexedListDriver_value_eq 1 1 D v a 4 (by decide) hv ha).trans
    (StagedLedgerDriver.indexedListDriver_value_eq 1 1 D v a 4 (by decide) hv ha).symm

private def noA : Vector (GaussianRationalTable 1) 0 := #v[]
private def letterless := ReturnedLedgerDriver.indexedListDriver 0 1 2 v noA 4
  (by decide) hv (fun j => Fin.elim0 j)
private def letterlessOld := StagedLedgerDriver.indexedListDriver 0 1 2 v noA 4
  (by decide) hv (fun j => Fin.elim0 j)

/-- No input letters does not erase the two nonempty returning head tables. -/
example : letterless.ledger.bitWork = 159954 ∧ letterless.ledger.bitCells = 11680 ∧
    letterless.ledger.codecWork = 16702 ∧ letterless.ledger.codecCells = 174 ∧
    letterlessOld.ledger.bitWork+32280 = letterless.ledger.bitWork ∧
    letterlessOld.ledger.bitCells+2344 = letterless.ledger.bitCells ∧
    letterlessOld.ledger.codecWork+5052 = letterless.ledger.codecWork ∧
    letterlessOld.ledger.codecCells+60 = letterless.ledger.codecCells := by
  decide +kernel

example : letterless.observed.value.observed.assembled.arithmetic.value =
    #v[(#v[#v[1]] : GaussianRationalTable 1),#v[#v[0]],#v[#v[0]]] := by
  have h := ReturnedLedgerDriver.indexedListDriver_value_eq 0 1 2 v noA 4
    (by decide) hv (fun j => Fin.elim0 j)
  change letterless.observed = _ at h
  rw [h]
  decide +kernel

/-- The actual head is re-encoded at the existing return boundary; its fees remain. -/
example {α : Type} {n : ℕ} (C : ℕ)
    (next : FixedLedgerCodecStep.StepResult C.size α)
    (child : FixedLedgerCodecJoin.Result C.size α n) (head : GaussianLedgerAssembly.Producer α)
    (hw : FixedLedger.Merge3Bound C next.observed.value.arithmetic.work
      child.bits.observed.spine.arithmetic.work head.observed.arithmetic.work)
    (hc : FixedLedger.Merge3Bound C next.observed.value.arithmetic.cells
      child.bits.observed.spine.arithmetic.cells head.observed.arithmetic.cells) :
    GaussianLedgerHead.join C next child head hw hc =
      GaussianLedgerHead.attach head (FixedLedgerStepJoin.join C next child head.observed hw hc) :=
  GaussianLedgerHead.join_eq C next child head hw hc

private theorem word_binding {w : ℕ} {α : Type}
    (out : FixedLedgerRootDriver.IndexedResult w α) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue out.words.workBits = out.observed.value.observed.assembled.arithmetic.work ∧
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue out.words.cellsBits = out.observed.value.observed.assembled.arithmetic.cells :=
  ⟨out.words.workValue,out.words.cellsValue⟩

example (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    let out := ReturnedLedgerDriver.indexedListDriver k r D v A B hB hv hA
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue out.words.workBits = out.observed.value.observed.assembled.arithmetic.work ∧
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue out.words.cellsBits = out.observed.value.observed.assembled.arithmetic.cells :=
  word_binding _

private def complexV : Vector GaussianRational 2 := #v[1,⟨0,1⟩]
private def complexA : Vector (GaussianRationalTable 2) 1 :=
  #v[#v[#v[1,⟨0,1⟩],#v[0,0]]]
private theorem complexHV : ∀ i : Fin 2, compactGaussianHeight complexV[i] ≤ 4 := by
  intro i; fin_cases i <;> decide
private theorem complexHA : ∀ j : Fin 1, ∀ i l : Fin 2,
    compactGaussianHeight complexA[j][i][l] ≤ 4 := by
  intro j i l; fin_cases j; fin_cases i <;> fin_cases l <;> decide
private def complexOut := ReturnedLedgerDriver.indexedListDriver 1 2 2
  complexV complexA 4 (by decide) complexHV complexHA

/-- A nonreal singular Gram is annihilated by the nonnormal input matrix. -/
example : complexOut.observed.value.observed.assembled.arithmetic.value =
    #v[(#v[#v[1,⟨0,-1⟩],#v[⟨0,1⟩,1]] : GaussianRationalTable 2),
      #v[#v[0,0],#v[0,0]],#v[#v[0,0],#v[0,0]]] := by
  have h := ReturnedLedgerDriver.indexedListDriver_value_eq 1 2 2
    complexV complexA 4 (by decide) complexHV complexHA
  change complexOut.observed = _ at h
  rw [h]
  decide +kernel

/-- Uniform original-input bound tied to the same execution's logical fold count. -/
example (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    let C := ReturnedLedgerDriver.inputCap k r D B
    let Q := (2*D+1)*k+(1+(2*D+1)*(k+1)*(r+1))*r
    let out := ReturnedLedgerDriver.indexedListDriver k r D v A B hB hv hA
    out.observed.value.observed.counts .ledgerAdd = 2*Q ∧
    out.cells ≤ out.work ∧ out.work ≤ (80*Q+280*D+200)*(C.size+1)^2 ∧
    out.ledger.codecWork ≤ (80*Q+120*D+80)*(C.size+1)^2 :=
  ReturnedLedgerAccounting.indexed_spec k r D v A B hB hv hA

example : (positive 2).observed.value.observed.counts .ledgerAdd = 52 ∧
    letterless.observed.value.observed.counts .ledgerAdd = 22 ∧
    (empty 2 2).observed.value.observed.counts .ledgerAdd = 20 := by
  decide +kernel

#print axioms ReturnedLedgerAccounting.initialization_bound
#print axioms ReturnedLedgerAccounting.indexed_spec

#print axioms GaussianLedgerHead.attach_totals
#print axioms GaussianLedgerHead.join_spec
#print axioms GaussianLedgerReturnRun.runList_spec
#print axioms ReturnedLedgerDriver.indexedListDriver_spec

end Tests.MultivarNormReturnedLedger
