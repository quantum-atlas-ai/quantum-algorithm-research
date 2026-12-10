import QuantumAlgorithmResearch.MultivarNorm.InitializedLedgerDriver
open Qatlib.Concepts.SdpDuality.StrongDuality

namespace Tests.MultivarNormInitializedLedger
open QuantumAlgorithmResearch.MultivarNorm
open GaussianIndexGeneration

example (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    let C := InitializedLedgerDriver.inputCap k r D B
    let out := InitializedLedgerDriver.indexedListDriver k r D v A B hB hv hA
    out.observed = CompactTailFixedLedger.indexedListDriver v A D ∧
    out.observed.value.observed.assembled.arithmetic.value = compactTailTables v A D ∧
    out.observed.value.observed.assembled.arithmetic.cells ≤
      out.observed.value.observed.assembled.arithmetic.work ∧
    out.observed.value.observed.assembled.arithmetic.work ≤ C ∧
    out.observed.adds = 8*D+6 ∧
    out.words.workBits.length = C.size ∧ out.words.cellsBits.length = C.size ∧
    out.cells ≤ out.work ∧ out.work ≤ GaussianLedgerInitialization.workCap k r B+(280*D+200)*(C.size+1)^2 ∧
    out.ledger.codecWork ≤ GaussianLedgerInitialization.workCap k r B+(120*D+80)*(C.size+1)^2 :=
  InitializedLedgerDriver.indexedListDriver_spec k r D v A B hB hv hA


example (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    (InitializedLedgerDriver.indexedListDriver k r D v A B hB hv hA).ledger =
      GaussianLedgerInitialization.attach
        (GaussianLedgerInitialization.cached B hB (generate r).value (generate_value r)
          (generate k).value (generate_value k) v A hv hA)
        (FixedLedgerStepDriver.indexedListDriver k r D v A B hB hv hA).ledger :=
  InitializedLedgerDriver.indexedListDriver_ledger_eq k r D v A B hB hv hA

/-- The outer producer consumes the saved new conjugates; no second generator is used. -/
example {k r : ℕ} (B : ℕ) (hB : 2 ≤ B)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    let cv := GaussianLedgerInitialization.conjugates B hB states hs v hv
    let out := GaussianLedgerInitialization.cached B hB states hs letters hl v A hv hA
    out.cv = GaussianLedgerAssembly.toProducer cv ∧
    out.adj = GaussianLedgerAssembly.toProducer
      (GaussianLedgerInitialization.adjoints B hB states hs letters hl A hA) ∧
    out.initial = GaussianLedgerAssembly.toProducer
      (GaussianLedgerInitialization.outerUsing B states hs v cv.observed.arithmetic.value hv
        (GaussianLedgerInitialization.conjugates_height B hB states hs v hv)) :=
  ⟨rfl,rfl,rfl⟩

example {k r : ℕ} (B : ℕ) (hB : 2 ≤ B)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    let out := GaussianLedgerInitialization.cached B hB states hs letters hl v A hv hA
    out.cells ≤ out.work ∧ out.work ≤ GaussianLedgerInitialization.workCap k r B :=
  GaussianLedgerInitialization.cached_bound B hB states hs letters hl v A hv hA

private def emptyV : Vector GaussianRational 0 := #v[]
private def emptyA (k : ℕ) : Vector (GaussianRationalTable 0) k := Vector.ofFn (fun _ => #v[])
private def emptyResult (k D : ℕ) :=
  InitializedLedgerDriver.indexedListDriver k 0 D emptyV (emptyA k) 2 (by decide)
    (fun i => Fin.elim0 i) (fun _ i => Fin.elim0 i)

example : (emptyResult 0 0).work = 26 ∧ (emptyResult 0 0).cells = 6 ∧
    (emptyResult 0 1).work = 62 ∧ (emptyResult 0 1).cells = 14 ∧
    (emptyResult 0 2).work = 98 ∧ (emptyResult 0 2).cells = 22 := by
  decide +kernel

/-- Nonempty letter lists still require adjoint ledger folds when all matrices are empty. -/
example : (emptyResult 2 0).work = 46 ∧ (emptyResult 2 0).cells = 10 ∧
    (emptyResult 2 0).ledger.bitWork = 30 ∧ (emptyResult 2 0).ledger.codecWork = 16 ∧
    (emptyResult 2 0).ledger.workValue = 0 ∧ (emptyResult 2 0).words.workBits = [] ∧
    (emptyResult 2 2).work = 118 ∧ (emptyResult 2 2).cells = 26 ∧
    (emptyResult 2 2).observed.adds = 22 := by
  decide +kernel

example : (emptyResult 2 2).observed.value.observed.assembled.arithmetic.value =
    #v[(#v[] : GaussianRationalTable 0),#v[],#v[]] := by decide +kernel

private def v : Vector GaussianRational 1 := #v[1]
private def a : Vector (GaussianRationalTable 1) 1 := #v[#v[#v[2]]]
private theorem hv : ∀ i : Fin 1, compactGaussianHeight v[i] ≤ 4 := by
  intro i; have hi : i=0 := Subsingleton.elim _ _; subst i; decide
private theorem ha : ∀ j : Fin 1, ∀ i l : Fin 1, compactGaussianHeight a[j][i][l] ≤ 4 := by
  intro j i l
  have hj : j=0 := Subsingleton.elim _ _
  have hi : i=0 := Subsingleton.elim _ _
  have hl : l=0 := Subsingleton.elim _ _
  subst j; subst i; subst l; decide
private def ini := GaussianLedgerInitialization.cached 4 (by decide) [0] rfl [0] rfl v a hv ha
private def positive (D : ℕ) := InitializedLedgerDriver.indexedListDriver 1 1 D v a 4 (by decide) hv ha
private def previous (D : ℕ) := FixedLedgerStepDriver.indexedListDriver 1 1 D v a 4 (by decide) hv ha

/-- Real nonzero initialization fees expose each independent inherited channel. -/
example : ini.cv.bitWork = 2208 ∧ ini.cv.bitCells = 182 ∧
    ini.cv.codecWork = 538 ∧ ini.cv.codecCells = 12 ∧
    ini.adj.bitWork = 6624 ∧ ini.adj.bitCells = 546 ∧
    ini.adj.codecWork = 1614 ∧ ini.adj.codecCells = 36 ∧
    ini.initial.bitWork = 4416 ∧ ini.initial.bitCells = 364 ∧
    ini.initial.codecWork = 1592 ∧ ini.initial.codecCells = 36 := by
  decide +kernel

example : ini.bitWork = 13248 ∧ ini.bitCells = 1092 ∧
    ini.codecWork = 3744 ∧ ini.codecCells = 84 ∧ ini.work = 16992 ∧ ini.cells = 1176 := by
  decide +kernel

/-- Four exact differences, not a subtraction of upper bounds. -/
example : (positive 2).ledger.bitWork = (previous 2).ledger.bitWork+13248 ∧
    (positive 2).ledger.bitCells = (previous 2).ledger.bitCells+1092 ∧
    (positive 2).ledger.codecWork = (previous 2).ledger.codecWork+3744 ∧
    (positive 2).ledger.codecCells = (previous 2).ledger.codecCells+84 := by
  have he := InitializedLedgerDriver.indexedListDriver_ledger_eq 1 1 2 v a 4 (by decide) hv ha
  change (positive 2).ledger = GaussianLedgerInitialization.attach ini (previous 2).ledger at he
  rw [he]
  have h : ini.bitWork = 13248 ∧ ini.bitCells = 1092 ∧
      ini.codecWork = 3744 ∧ ini.codecCells = 84 := by decide +kernel
  dsimp only [GaussianLedgerInitialization.attach]
  constructor
  · omega
  constructor
  · omega
  constructor <;> omega

example : (positive 2).observed.value.observed.assembled.arithmetic.value =
    #v[(#v[#v[5]] : GaussianRationalTable 1),#v[#v[4]],#v[#v[0]]] := by
  have h := InitializedLedgerDriver.indexedListDriver_value_eq 1 1 2 v a 4 (by decide) hv ha
  change (positive 2).observed = _ at h
  rw [h]
  decide +kernel

/-- The same initialization is paid once, including at depth zero. -/
example (D : ℕ) : (positive D).work = ini.work+(previous D).work ∧
    (positive D).cells = ini.cells+(previous D).cells := by
  have he := InitializedLedgerDriver.indexedListDriver_ledger_eq 1 1 D v a 4 (by decide) hv ha
  change (positive D).ledger = GaussianLedgerInitialization.attach ini (previous D).ledger at he
  change (positive D).ledger.work = _ ∧ (positive D).ledger.cells = _
  rw [he]
  exact GaussianLedgerInitialization.attach_totals ini (previous D).ledger

private theorem inherited_words {k r w : ℕ} {α : Type} {fw fc : α → ℕ}
    (init : GaussianLedgerInitialization.Result k r)
    (x y : FixedLedgerRootDriver.Result w α fw fc)
    (h : x.ledger = GaussianLedgerInitialization.attach init y.ledger) :
    x.words.workBits = y.words.workBits ∧ x.words.cellsBits = y.words.cellsBits := by
  change x.ledger.words.workBits = y.ledger.words.workBits ∧
    x.ledger.words.cellsBits = y.ledger.words.cellsBits
  rw [h]
  exact ⟨rfl,rfl⟩

example (D : ℕ) : (positive D).words.workBits = (previous D).words.workBits ∧
    (positive D).words.cellsBits = (previous D).words.cellsBits := by
  have he := InitializedLedgerDriver.indexedListDriver_ledger_eq 1 1 D v a 4 (by decide) hv ha
  change (positive D).ledger = GaussianLedgerInitialization.attach ini (previous D).ledger at he
  exact inherited_words ini (positive D) (previous D) he

example (D : ℕ) : (positive D).observed = (previous D).observed :=
  (InitializedLedgerDriver.indexedListDriver_value_eq 1 1 D v a 4 (by decide) hv ha).trans
    (FixedLedgerStepDriver.indexedListDriver_value_eq 1 1 D v a 4 (by decide) hv ha).symm

#print axioms GaussianLedgerInitialization.conjugates_spec
#print axioms GaussianLedgerInitialization.adjoints_spec
#print axioms GaussianLedgerInitialization.outerUsing_spec
#print axioms GaussianLedgerInitialization.cached_observed
#print axioms GaussianLedgerInitialization.cached_bound
#print axioms InitializedLedgerDriver.prepared_eq
#print axioms InitializedLedgerDriver.indexedListDriver_spec
#print axioms InitializedLedgerDriver.indexedListDriver_ledger_eq

end Tests.MultivarNormInitializedLedger
