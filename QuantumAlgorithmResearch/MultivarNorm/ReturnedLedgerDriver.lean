module

public import QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerReturnDriver
public import QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerInitialization
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Cached initialization and paid head-table returns in one driver

Initialization uses paid tables. Their four fees enter the same executed root
once, separately from the paid step/head-table folds and fixed step/return/root tariff.
-/
namespace QuantumAlgorithmResearch.MultivarNorm.ReturnedLedgerDriver

open GaussianTraversal CompactTailShared GaussianIndexGeneration
open FixedLedgerRootDriver (ListResult IndexedResult)

def prepared {k r : ℕ} (C : ℕ)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k) (D : ℕ)
    (init : GaussianLedgerInitialization.Result k r)
    (he : init.cv.observed = CompactTailObserved.conjugates states hs v ∧
      init.adj.observed = CompactTailObserved.adjoints states hs letters hl A ∧
      init.initial.observed = CompactTailObserved.outer states hs v
        (CompactTailObserved.conjugates states hs v).arithmetic.value)
    (h : CompactTailFixedLedger.driverLedgerBound states hs letters hl v A D C C) :
    ListResult C.size (Vector (GaussianRationalTable r) (D+1)) :=
  let cv := init.cv.observed
  let adj := init.adj.observed
  let initial := init.initial.observed
  have hinit : cv = CompactTailObserved.conjugates states hs v ∧
      adj = CompactTailObserved.adjoints states hs letters hl A ∧
      initial = CompactTailObserved.outer states hs v
        (CompactTailObserved.conjugates states hs v).arithmetic.value :=
    he
  have hrun : CompactTailFixedLedger.runLedgerBound states hs letters hl A
      adj.arithmetic.value D initial.arithmetic.value C C := by
    rw [hinit.2.1,hinit.2.2]
    exact h.2.2
  let tails := GaussianLedgerReturnRun.runList C states hs letters hl A adj.arithmetic.value
    D initial.arithmetic.value hrun
  have hv := congrArg FixedLedger.Observed.value tails.property.1
  let ledger := FixedLedgerCodecRoot.join C cv.arithmetic.work cv.arithmetic.cells
    adj.arithmetic.work adj.arithmetic.cells initial.arithmetic.work initial.arithmetic.cells
    tails.val.paid
    (by rw [show tails.val.paid.bits.observed = _ from hv]
        rw [hinit.1,hinit.2.1,hinit.2.2]
        exact h.1.2.2.2.1)
    (by rw [show tails.val.paid.bits.observed = _ from hv]
        rw [hinit.1,hinit.2.1,hinit.2.2]
        exact h.2.1.2.2.2.1)
  let out := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.finish tails.val.paid.bits.observed.spine.arithmetic.value
  ⟨⟨⟨⟨⟨out.value,ledger.workValue,ledger.cellsValue⟩,
    ⟨tails.val.paid.bits.observed.spine.packets,tails.val.paid.bits.observed.spine.cons+1,
      out.calls,out.pushes,1,D+1⟩⟩,
    cv.counts+adj.counts+initial.counts+tails.val.paid.bits.observed.counts⟩,
    tails.val.fixedAdds+6⟩,GaussianLedgerInitialization.attach init ledger,rfl,rfl⟩

theorem prepared_eq {k r : ℕ} (C : ℕ)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k) (D : ℕ)
    (init : GaussianLedgerInitialization.Result k r)
    (he : init.cv.observed = CompactTailObserved.conjugates states hs v ∧
      init.adj.observed = CompactTailObserved.adjoints states hs letters hl A ∧
      init.initial.observed = CompactTailObserved.outer states hs v
        (CompactTailObserved.conjugates states hs v).arithmetic.value)
    (h : CompactTailFixedLedger.driverLedgerBound states hs letters hl v A D C C) :
    (prepared C states hs letters hl v A D init he h).observed =
      (GaussianLedgerReturnDriver.listDriverUsing C states hs letters hl v A D h).observed ∧
    (prepared C states hs letters hl v A D init he h).ledger =
      GaussianLedgerInitialization.attach init
        (GaussianLedgerReturnDriver.listDriverUsing C states hs letters hl v A D h).ledger := by
  rcases init with ⟨⟨cv,bw₁,bc₁,ew₁,ec₁⟩,⟨adj,bw₂,bc₂,ew₂,ec₂⟩,⟨initial,bw₃,bc₃,ew₃,ec₃⟩⟩
  rcases he with ⟨hcv,hadj,hinitial⟩
  dsimp only at hcv hadj hinitial
  subst cv
  subst adj
  subst initial
  exact ⟨rfl,rfl⟩

def listDriverUsing {k r : ℕ} (C B : ℕ) (hB : 2 ≤ B)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k) (D : ℕ)
    (hvB : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hAB : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B)
    (h : CompactTailFixedLedger.driverLedgerBound states hs letters hl v A D C C) :
    ListResult C.size (Vector (GaussianRationalTable r) (D+1)) :=
  let init := GaussianLedgerInitialization.cached B hB states hs letters hl v A hvB hAB
  prepared C states hs letters hl v A D init
    (GaussianLedgerInitialization.cached_observed B hB states hs letters hl v A hvB hAB) h

theorem listDriverUsing_value_eq {k r : ℕ} (C B : ℕ) (hB : 2 ≤ B)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k) (D : ℕ)
    (hvB : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hAB : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B)
    (h : CompactTailFixedLedger.driverLedgerBound states hs letters hl v A D C C) :
    (listDriverUsing C B hB states hs letters hl v A D hvB hAB h).observed =
      CompactTailFixedLedger.listDriverUsing states hs letters hl v A D := by
  exact (prepared_eq C states hs letters hl v A D
    (GaussianLedgerInitialization.cached B hB states hs letters hl v A hvB hAB)
    (GaussianLedgerInitialization.cached_observed B hB states hs letters hl v A hvB hAB) h).1.trans
    (GaussianLedgerReturnDriver.listDriverUsing_value_eq C states hs letters hl v A D h)

theorem listDriverUsing_ledger_eq {k r : ℕ} (C B : ℕ) (hB : 2 ≤ B)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k) (D : ℕ)
    (hvB : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hAB : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B)
    (h : CompactTailFixedLedger.driverLedgerBound states hs letters hl v A D C C) :
    (listDriverUsing C B hB states hs letters hl v A D hvB hAB h).ledger =
      GaussianLedgerInitialization.attach
        (GaussianLedgerInitialization.cached B hB states hs letters hl v A hvB hAB)
        (GaussianLedgerReturnDriver.listDriverUsing C states hs letters hl v A D h).ledger := by
  exact (prepared_eq C states hs letters hl v A D
    (GaussianLedgerInitialization.cached B hB states hs letters hl v A hvB hAB)
    (GaussianLedgerInitialization.cached_observed B hB states hs letters hl v A hvB hAB) h).2

theorem listDriverUsing_spec {k r : ℕ} (C B : ℕ) (hB : 2 ≤ B)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k) (D : ℕ)
    (hvB : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hAB : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B)
    (h : CompactTailFixedLedger.driverLedgerBound states hs letters hl v A D C C) :
    let out := listDriverUsing C B hB states hs letters hl v A D hvB hAB h
    out.observed = CompactTailFixedLedger.listDriverUsing states hs letters hl v A D ∧
    out.observed.adds = 8*D+6 ∧
    out.words.workBits.length = C.size ∧ out.words.cellsBits.length = C.size ∧
    out.cells ≤ out.work ∧
    out.work ≤ GaussianLedgerInitialization.workCap k r B+((GaussianLedgerStepTables.tableFactor k r+GaussianLedgerHead.tableFactor r+280)*D+200)*(C.size+1)^2 ∧
    out.ledger.codecWork ≤ GaussianLedgerInitialization.workCap k r B+((GaussianLedgerStepTables.tableFactor k r+GaussianLedgerHead.tableFactor r+120)*D+80)*(C.size+1)^2 := by
  let init := GaussianLedgerInitialization.cached B hB states hs letters hl v A hvB hAB
  have hi := GaussianLedgerInitialization.cached_bound B hB states hs letters hl v A hvB hAB
  have ho := GaussianLedgerReturnDriver.listDriverUsing_spec C states hs letters hl v A D h
  have he := listDriverUsing_ledger_eq C B hB states hs letters hl v A D hvB hAB h
  dsimp only
  refine ⟨listDriverUsing_value_eq C B hB states hs letters hl v A D hvB hAB h,?_,?_,?_,?_,?_,?_⟩
  · rw [listDriverUsing_value_eq,CompactTailFixedLedger.listDriverUsing_adds]
  · change (listDriverUsing C B hB states hs letters hl v A D hvB hAB h).ledger.words.workBits.length = _
    rw [he]
    exact ho.2.2.1
  · change (listDriverUsing C B hB states hs letters hl v A D hvB hAB h).ledger.words.cellsBits.length = _
    rw [he]
    exact ho.2.2.2.1
  · change (listDriverUsing C B hB states hs letters hl v A D hvB hAB h).ledger.cells ≤
      (listDriverUsing C B hB states hs letters hl v A D hvB hAB h).ledger.work
    rw [he,(GaussianLedgerInitialization.attach_totals _ _).1,
      (GaussianLedgerInitialization.attach_totals _ _).2]
    exact Nat.add_le_add hi.1 ho.2.2.2.2.1
  · change (listDriverUsing C B hB states hs letters hl v A D hvB hAB h).ledger.work ≤ _
    rw [he,(GaussianLedgerInitialization.attach_totals _ _).1]
    exact Nat.add_le_add hi.2 ho.2.2.2.2.2.1
  · change (listDriverUsing C B hB states hs letters hl v A D hvB hAB h).ledger.codecWork ≤ _
    rw [he]
    change init.codecWork+(GaussianLedgerReturnDriver.listDriverUsing C states hs letters hl v A D h).ledger.codecWork ≤ _
    have hic : init.codecWork ≤ GaussianLedgerInitialization.workCap k r B := by
      have hle : init.codecWork ≤ init.work := by
        dsimp only [GaussianLedgerInitialization.Result.work]
        omega
      exact hle.trans hi.2
    exact Nat.add_le_add hic ho.2.2.2.2.2.2

abbrev inputCap (k r D B : ℕ) := FixedLedgerCodecDriver.inputCap k r D B

def indexedListDriver (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    IndexedResult (inputCap k r D B).size
      (Vector (GaussianRationalTable r) (D+1)) :=
  let states := generate r
  let letters := generate k
  let core := listDriverUsing (inputCap k r D B) B hB states.value (generate_value r)
    letters.value (generate_value k) v A D hv hA
    (CompactTailFixedLedger.indexedListDriver_ledgerBound k r D v A B hB hv hA)
  ⟨⟨⟨core.observed.value,states.checks+letters.checks,states.cons+letters.cons,
    states.tailCalls+letters.tailCalls⟩,core.observed.adds⟩,
    core.ledger,core.workValue_eq,core.cellsValue_eq⟩

theorem indexedListDriver_value_eq (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    (indexedListDriver k r D v A B hB hv hA).observed =
      CompactTailFixedLedger.indexedListDriver v A D := by
  simp only [indexedListDriver,listDriverUsing_value_eq,CompactTailFixedLedger.indexedListDriver]

theorem indexedListDriver_spec (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    let C := inputCap k r D B
    let out := indexedListDriver k r D v A B hB hv hA
    out.observed = CompactTailFixedLedger.indexedListDriver v A D ∧
    out.observed.value.observed.assembled.arithmetic.value = compactTailTables v A D ∧
    out.observed.value.observed.assembled.arithmetic.cells ≤
      out.observed.value.observed.assembled.arithmetic.work ∧
    out.observed.value.observed.assembled.arithmetic.work ≤ C ∧
    out.observed.adds = 8*D+6 ∧
    out.words.workBits.length = C.size ∧ out.words.cellsBits.length = C.size ∧
    out.cells ≤ out.work ∧ out.work ≤ GaussianLedgerInitialization.workCap k r B+((GaussianLedgerStepTables.tableFactor k r+GaussianLedgerHead.tableFactor r+280)*D+200)*(C.size+1)^2 ∧
    out.ledger.codecWork ≤ GaussianLedgerInitialization.workCap k r B+((GaussianLedgerStepTables.tableFactor k r+GaussianLedgerHead.tableFactor r+120)*D+80)*(C.size+1)^2 := by
  have h := CompactTailFixedLedger.indexedListDriver_spec k r D v A B hB hv hA
  have hr := listDriverUsing_spec (inputCap k r D B) B hB
    (generate r).value (generate_value r) (generate k).value (generate_value k) v A D hv hA
    (CompactTailFixedLedger.indexedListDriver_ledgerBound k r D v A B hB hv hA)
  dsimp only
  refine ⟨indexedListDriver_value_eq k r D v A B hB hv hA,?_,?_,?_,?_,
    hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2.1,hr.2.2.2.2.2.2⟩
  · rw [indexedListDriver_value_eq]; exact h.2.1
  · rw [indexedListDriver_value_eq]; exact h.2.2.1
  · rw [indexedListDriver_value_eq]; exact h.2.2.2.1
  · rw [indexedListDriver_value_eq]; exact h.2.2.2.2.1

theorem indexedListDriver_ledger_eq (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    (indexedListDriver k r D v A B hB hv hA).ledger =
      GaussianLedgerInitialization.attach
        (GaussianLedgerInitialization.cached B hB (generate r).value (generate_value r)
          (generate k).value (generate_value k) v A hv hA)
        (GaussianLedgerReturnDriver.indexedListDriver k r D v A B hB hv hA).ledger := by
  simp only [indexedListDriver,GaussianLedgerReturnDriver.indexedListDriver,listDriverUsing_ledger_eq]

end QuantumAlgorithmResearch.MultivarNorm.ReturnedLedgerDriver
