import QuantumAlgorithmResearch.MultivarNorm.StagedLedgerDriver
import QuantumAlgorithmResearch.MultivarNorm.InitializedLedgerDriver
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.SdpDuality.StrongDuality

namespace Tests.MultivarNormStagedLedger
open QuantumAlgorithmResearch.MultivarNorm

/- Original-input contract: no caller-supplied intermediate caps or paid budgets. -/
example (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    let C := StagedLedgerDriver.inputCap k r D B
    let out := StagedLedgerDriver.indexedListDriver k r D v A B hB hv hA
    out.observed = CompactTailFixedLedger.indexedListDriver v A D ∧
    out.observed.value.observed.assembled.arithmetic.value = compactTailTables v A D ∧
    out.observed.value.observed.assembled.arithmetic.cells ≤
      out.observed.value.observed.assembled.arithmetic.work ∧
    out.observed.value.observed.assembled.arithmetic.work ≤ C ∧
    out.observed.adds = 8*D+6 ∧
    out.words.workBits.length = C.size ∧ out.words.cellsBits.length = C.size ∧
    out.cells ≤ out.work ∧ out.work ≤ GaussianLedgerInitialization.workCap k r B+((GaussianLedgerStepTables.tableFactor k r+280)*D+200)*(C.size+1)^2 ∧
    out.ledger.codecWork ≤ GaussianLedgerInitialization.workCap k r B+((GaussianLedgerStepTables.tableFactor k r+120)*D+80)*(C.size+1)^2 :=
  StagedLedgerDriver.indexedListDriver_spec k r D v A B hB hv hA

/- Componentwise identity rules out dropping or recharging saved table fees. -/
example {k r : ℕ} (C : ℕ)
    (is : List (Fin r)) (hi : is = List.finRange r)
    (js : List (Fin k)) (hj : js = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r)
    (h : CompactTailFixedLedger.stepLedgerBound is hi js hj A adj Y C C) :
    (GaussianLedgerStepTables.step C is hi js hj A adj Y h).ledger =
      GaussianLedgerStepTables.attach (GaussianLedgerStepTables.cached C is hi js hj A adj Y h).val
        (FixedLedgerCodecStep.step C is hi js hj A adj Y h).ledger :=
  GaussianLedgerStepTables.step_ledger_eq C is hi js hj A adj Y h


private def empty (k D : ℕ) := StagedLedgerDriver.indexedListDriver k 0 D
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
private def positive (D : ℕ) := StagedLedgerDriver.indexedListDriver 1 1 D v a 4 (by decide) hv ha
private def previous (D : ℕ) := InitializedLedgerDriver.indexedListDriver 1 1 D v a 4 (by decide) hv ha

example : (positive 2).observed.value.observed.assembled.arithmetic.value =
    #v[(#v[#v[5]] : GaussianRationalTable 1),#v[#v[4]],#v[#v[0]]] := by
  have h := StagedLedgerDriver.indexedListDriver_value_eq 1 1 2 v a 4 (by decide) hv ha
  change (positive 2).observed = _ at h
  rw [h]
  decide +kernel

/-- The original initialization is preserved, including at depth zero. -/
example : (positive 0).ledger.bitWork = 37272 ∧ (positive 0).ledger.bitCells = 2838 ∧
    (positive 0).ledger.codecWork = 5554 ∧ (positive 0).ledger.codecCells = 126 := by
  decide +kernel

/-- Four distinct fields make missing nested fees and swaps detectable. -/
example : (positive 2).ledger.bitWork = 244530 ∧ (positive 2).ledger.bitCells = 17778 ∧
    (positive 2).ledger.codecWork = 39278 ∧ (positive 2).ledger.codecCells = 609 ∧
    (previous 2).ledger.bitWork+137056 = (positive 2).ledger.bitWork ∧
    (previous 2).ledger.bitCells+9888 = (positive 2).ledger.bitCells ∧
    (previous 2).ledger.codecWork+25294 = (positive 2).ledger.codecWork ∧
    (previous 2).ledger.codecCells+326 = (positive 2).ledger.codecCells := by
  decide +kernel

private def leaf (_ : Fin 1) (_ _ : Fin 2) : GaussianLedgerAssembly.Producer GaussianRational :=
  ⟨⟨⟨1,1,0⟩,0⟩,5,1,7,2⟩
private def freeLeaf (_ : Fin 1) (_ _ : Fin 2) : GaussianLedgerAssembly.Producer GaussianRational :=
  ⟨⟨⟨1,1,0⟩,0⟩,0,0,0,0⟩
private def family := GaussianLedgerCommonCap.family 4 (List.finRange 2) rfl [0] rfl leaf
  (by constructor <;> decide +kernel)
private def freeFamily := GaussianLedgerCommonCap.family 4 (List.finRange 2) rfl [0] rfl freeLeaf
  (by constructor <;> decide +kernel)

/-- Each of four leaves contributes each supplied fee exactly once. -/
example : freeFamily.ledger.bitWork+20 = family.ledger.bitWork ∧
    freeFamily.ledger.bitCells+4 = family.ledger.bitCells ∧
    freeFamily.ledger.codecWork+28 = family.ledger.codecWork ∧
    freeFamily.ledger.codecCells+8 = family.ledger.codecCells ∧
    family.observed.arithmetic.work = 4 ∧ family.observed.arithmetic.cells = 0 ∧
    family.words.workBits = [false,false,true] ∧ family.words.cellsBits = [false,false,false] := by
  decide +kernel

example : family.observed = freeFamily.observed := by
  simp only [family,freeFamily,GaussianLedgerCommonCap.family_observed,leaf,freeLeaf]

example (D : ℕ) : (positive D).observed = (previous D).observed :=
  (StagedLedgerDriver.indexedListDriver_value_eq 1 1 D v a 4 (by decide) hv ha).trans
    (InitializedLedgerDriver.indexedListDriver_value_eq 1 1 D v a 4 (by decide) hv ha).symm

private abbrev C := StagedLedgerDriver.inputCap 1 1 2 4
private def adj := CompactTailObserved.adjoints [0] rfl [0] rfl a
private def initial := CompactTailObserved.outer [0] rfl v
  (CompactTailObserved.conjugates [0] rfl v).arithmetic.value
private theorem rb : CompactTailFixedLedger.runLedgerBound [0] rfl [0] rfl a
    adj.arithmetic.value 2 initial.arithmetic.value C C :=
  (CompactTailFixedLedger.indexedListDriver_ledgerBound 1 1 2 v a 4 (by decide) hv ha).2.2
private def s0 := (GaussianLedgerStepTables.cached C [0] rfl [0] rfl a
  adj.arithmetic.value initial.arithmetic.value rb.1).val
private def s1 := (GaussianLedgerStepTables.cached C [0] rfl [0] rfl a adj.arithmetic.value
  (CompactTailFixedLedger.step [0] rfl [0] rfl a adj.arithmetic.value
    initial.arithmetic.value).value.arithmetic.value rb.2.2.2.1).val
private def stageBW (s : GaussianLedgerStepTables.Stages 1 1) :=
  s.left.bitWork+s.terms.bitWork+s.next.bitWork
private def stageBC (s : GaussianLedgerStepTables.Stages 1 1) :=
  s.left.bitCells+s.terms.bitCells+s.next.bitCells
private def stageEW (s : GaussianLedgerStepTables.Stages 1 1) :=
  s.left.codecWork+s.terms.codecWork+s.next.codecWork
private def stageEC (s : GaussianLedgerStepTables.Stages 1 1) :=
  s.left.codecCells+s.terms.codecCells+s.next.codecCells

/-- The root difference is exactly the fees of both actual saved stages. -/
example : (previous 2).ledger.bitWork+stageBW s0+stageBW s1 = (positive 2).ledger.bitWork ∧
    (previous 2).ledger.bitCells+stageBC s0+stageBC s1 = (positive 2).ledger.bitCells ∧
    (previous 2).ledger.codecWork+stageEW s0+stageEW s1 = (positive 2).ledger.codecWork ∧
    (previous 2).ledger.codecCells+stageEC s0+stageEC s1 = (positive 2).ledger.codecCells := by
  decide +kernel

private theorem word_binding {w : ℕ} {α : Type}
    (out : FixedLedgerRootDriver.IndexedResult w α) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue out.words.workBits = out.observed.value.observed.assembled.arithmetic.work ∧
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue out.words.cellsBits = out.observed.value.observed.assembled.arithmetic.cells :=
  ⟨out.words.workValue,out.words.cellsValue⟩

example (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    let out := StagedLedgerDriver.indexedListDriver k r D v A B hB hv hA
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
private def complexOut := StagedLedgerDriver.indexedListDriver 1 2 2
  complexV complexA 4 (by decide) complexHV complexHA

/-- A nonreal singular Gram is annihilated by the nonnormal input matrix. -/
example : complexOut.observed.value.observed.assembled.arithmetic.value =
    #v[(#v[#v[1,⟨0,-1⟩],#v[⟨0,1⟩,1]] : GaussianRationalTable 2),
      #v[#v[0,0],#v[0,0]],#v[#v[0,0],#v[0,0]]] := by
  have h := StagedLedgerDriver.indexedListDriver_value_eq 1 2 2
    complexV complexA 4 (by decide) complexHV complexHA
  change complexOut.observed = _ at h
  rw [h]
  decide +kernel

#print axioms GaussianLedgerCommonCap.family_bound
#print axioms GaussianLedgerStepTables.prepared_eq
#print axioms GaussianLedgerStepTables.step_spec
#print axioms GaussianLedgerTableRun.runList_spec
#print axioms StagedLedgerDriver.indexedListDriver_spec

end Tests.MultivarNormStagedLedger
