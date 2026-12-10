module

public import QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerTabulate
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Traversal

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Cached initialization with paid saved-table ledgers

Each initialization producer executes once. The outer table consumes the
actual saved conjugate values; the bundle keeps all four supplementary fees.
Local fold widths are not identified with the root's global width.
-/
namespace QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerInitialization
set_option backward.isDefEq.respectTransparency false


abbrev scalarCap (B : ℕ) := GaussianStructural.workCap B.size
def vectorFee (r B : ℕ) := 80*r*((r*scalarCap B).size+1)^2
def tableFee (r B : ℕ) := 80*r*(r+1)*((r^2*scalarCap B).size+1)^2
def adjointFee (k r B : ℕ) :=
  k*tableFee r B+80*k*((k*(r^2*scalarCap B)).size+1)^2
def workCap (k r B : ℕ) := vectorFee r B+adjointFee k r B+tableFee r B

private theorem conj_source_bound (B : ℕ) (hB : 2 ≤ B)
    (x : GaussianRational) (hx : compactGaussianHeight x ≤ B) :
    (GaussianStructural.conj x).cells ≤ (GaussianStructural.conj x).work ∧
    (GaussianStructural.conj x).work ≤ scalarCap B :=
  GaussianStructural.conj_bound x B.size (Nat.size_pos.mpr (by omega))
    (Nat.size_le_size hx)

def conjugates {r : ℕ} (B : ℕ) (hB : 2 ≤ B)
    (is : List (Fin r)) (hi : is = List.finRange r) (v : Vector GaussianRational r)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B) :
    GaussianLedgerAssembly.Result (r*scalarCap B).size (Vector GaussianRational r) :=
  GaussianLedgerAssembly.tabulateUsing (scalarCap B) is hi
    (fun i => GaussianLedgerAssembly.leaf (GaussianStructural.conj v[i]))
    (fun i => by exact conj_source_bound B hB v[i] (hv i))

theorem conjugates_spec {r : ℕ} (B : ℕ) (hB : 2 ≤ B)
    (is : List (Fin r)) (hi : is = List.finRange r) (v : Vector GaussianRational r)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B) :
    let out := conjugates B hB is hi v hv
    out.observed = CompactTailObserved.conjugates is hi v ∧
    out.observed.arithmetic.cells ≤ out.observed.arithmetic.work ∧
    out.observed.arithmetic.work ≤ r*scalarCap B ∧
    out.cells ≤ out.work ∧ out.work ≤ vectorFee r B := by
  let f := fun (i : Fin r) => GaussianLedgerAssembly.leaf (GaussianStructural.conj v[i])
  have hf := fun i => conj_source_bound B hB v[i] (hv i)
  have ho := GaussianLedgerAssembly.tabulateUsing_observed (scalarCap B) is hi f hf
  have hs := GaussianLedgerAssembly.tabulateUsing_scalar (scalarCap B) is hi f hf
  have hb := GaussianLedgerAssembly.tabulateUsing_bound (scalarCap B) 0 is hi f hf
    (fun _ => ⟨Nat.le_refl 0,Nat.le_refl 0⟩)
  refine ⟨?_,hs.1,hs.2,hb.1,?_⟩
  · simpa only [conjugates,f,GaussianLedgerAssembly.leaf,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift,
      CompactTailObserved.conjugates] using ho
  · simpa only [conjugates,vectorFee,Nat.mul_zero,Nat.zero_add] using hb.2

def adjoints {k r : ℕ} (B : ℕ) (hB : 2 ≤ B)
    (is : List (Fin r)) (hi : is = List.finRange r)
    (js : List (Fin k)) (hj : js = List.finRange k) (A : Vector (GaussianRationalTable r) k)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    GaussianLedgerAssembly.Result (k*(r^2*scalarCap B)).size
      (Vector (GaussianRationalTable r) k) :=
  let f := fun (j : Fin k) (i l : Fin r) =>
    GaussianLedgerAssembly.leaf (GaussianStructural.conj A[j][l][i])
  have hf (j : Fin k) (i l : Fin r) :
      (GaussianStructural.conj A[j][l][i]).cells ≤ (GaussianStructural.conj A[j][l][i]).work ∧
      (GaussianStructural.conj A[j][l][i]).work ≤ scalarCap B := by
    exact conj_source_bound B hB A[j][l][i] (hA j l i)
  GaussianLedgerAssembly.tabulateUsing (r^2*scalarCap B) js hj
    (fun j => GaussianLedgerAssembly.toProducer
      (GaussianLedgerAssembly.tableUsing (scalarCap B) is hi (f j) (hf j)))
    (fun j => GaussianLedgerAssembly.tableUsing_scalar (scalarCap B) is hi (f j) (hf j))

theorem adjoints_spec {k r : ℕ} (B : ℕ) (hB : 2 ≤ B)
    (is : List (Fin r)) (hi : is = List.finRange r)
    (js : List (Fin k)) (hj : js = List.finRange k) (A : Vector (GaussianRationalTable r) k)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    let out := adjoints B hB is hi js hj A hA
    out.observed = CompactTailObserved.adjoints is hi js hj A ∧
    out.observed.arithmetic.cells ≤ out.observed.arithmetic.work ∧
    out.observed.arithmetic.work ≤ k*(r^2*scalarCap B) ∧
    out.cells ≤ out.work ∧ out.work ≤ adjointFee k r B := by
  let f := fun (j : Fin k) (i l : Fin r) =>
    GaussianLedgerAssembly.leaf (GaussianStructural.conj A[j][l][i])
  let hf := fun j i l => conj_source_bound B hB A[j][l][i] (hA j l i)
  let rows := fun j => GaussianLedgerAssembly.toProducer
    (GaussianLedgerAssembly.tableUsing (scalarCap B) is hi (f j) (hf j))
  have hr := fun j => GaussianLedgerAssembly.tableUsing_scalar (scalarCap B) is hi (f j) (hf j)
  have hp : ∀ j, (rows j).cells ≤ (rows j).work ∧ (rows j).work ≤ tableFee r B := by
    intro j
    have h := GaussianLedgerAssembly.tableUsing_bound (scalarCap B) 0 is hi (f j) (hf j)
      (fun _ _ => ⟨Nat.le_refl 0,Nat.le_refl 0⟩)
    exact ⟨h.1,by simpa only [rows,GaussianLedgerAssembly.toProducer,
      FixedLedgerCodecDriver.Result.work,FixedLedgerRootDriver.Result.work,FixedLedgerCodecRoot.Result.work,tableFee,
      Nat.mul_zero,Nat.zero_add] using h.2⟩
  have ho := GaussianLedgerAssembly.tabulateUsing_observed (r^2*scalarCap B) js hj rows hr
  have hs := GaussianLedgerAssembly.tabulateUsing_scalar (r^2*scalarCap B) js hj rows hr
  have hb := GaussianLedgerAssembly.tabulateUsing_bound (r^2*scalarCap B) (tableFee r B)
    js hj rows hr hp
  refine ⟨?_,hs.1,hs.2,hb.1,hb.2⟩
  simpa only [adjoints,rows,f,GaussianLedgerAssembly.toProducer,
    GaussianLedgerAssembly.tableUsing_observed,GaussianLedgerAssembly.leaf,
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift,CompactTailObserved.adjoints] using ho

def outerUsing {r : ℕ} (B : ℕ)
    (is : List (Fin r)) (hi : is = List.finRange r) (v cv : Vector GaussianRational r)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hc : ∀ i : Fin r, compactGaussianHeight cv[i] ≤ B) :
    GaussianLedgerAssembly.Result (r*(r*scalarCap B)).size (GaussianRationalTable r) :=
  GaussianLedgerAssembly.tableUsing (scalarCap B) is hi
    (fun i l => GaussianLedgerAssembly.leaf (GaussianStructural.mul v[i] cv[l]))
    (fun i l => GaussianStructural.mul_bound _ _ B.size
      (Nat.size_le_size (hv i)) (Nat.size_le_size (hc l)))

theorem outerUsing_spec {r : ℕ} (B : ℕ)
    (is : List (Fin r)) (hi : is = List.finRange r) (v cv : Vector GaussianRational r)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hc : ∀ i : Fin r, compactGaussianHeight cv[i] ≤ B) :
    let out := outerUsing B is hi v cv hv hc
    out.observed = CompactTailObserved.outer is hi v cv ∧
    out.observed.arithmetic.cells ≤ out.observed.arithmetic.work ∧
    out.observed.arithmetic.work ≤ r^2*scalarCap B ∧
    out.cells ≤ out.work ∧ out.work ≤ tableFee r B := by
  let f := fun (i l : Fin r) => GaussianLedgerAssembly.leaf (GaussianStructural.mul v[i] cv[l])
  have hf := fun (i l : Fin r) => GaussianStructural.mul_bound _ _ B.size
    (Nat.size_le_size (hv i)) (Nat.size_le_size (hc l))
  have ho := GaussianLedgerAssembly.tableUsing_observed (scalarCap B) is hi f hf
  have hs := GaussianLedgerAssembly.tableUsing_scalar (scalarCap B) is hi f hf
  have hb := GaussianLedgerAssembly.tableUsing_bound (scalarCap B) 0 is hi f hf
    (fun _ _ => ⟨Nat.le_refl 0,Nat.le_refl 0⟩)
  refine ⟨?_,hs.1,hs.2,hb.1,?_⟩
  · simpa only [outerUsing,f,GaussianLedgerAssembly.leaf,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift,
      CompactTailObserved.outer] using ho
  · simpa only [outerUsing,tableFee,Nat.mul_zero,Nat.zero_add] using hb.2

structure Result (k r : ℕ) where
  cv : GaussianLedgerAssembly.Producer (Vector GaussianRational r)
  adj : GaussianLedgerAssembly.Producer (Vector (GaussianRationalTable r) k)
  initial : GaussianLedgerAssembly.Producer (GaussianRationalTable r)

def Result.bitWork {k r : ℕ} (x : Result k r) := x.cv.bitWork+x.adj.bitWork+x.initial.bitWork
def Result.bitCells {k r : ℕ} (x : Result k r) := x.cv.bitCells+x.adj.bitCells+x.initial.bitCells
def Result.codecWork {k r : ℕ} (x : Result k r) := x.cv.codecWork+x.adj.codecWork+x.initial.codecWork
def Result.codecCells {k r : ℕ} (x : Result k r) := x.cv.codecCells+x.adj.codecCells+x.initial.codecCells
def Result.work {k r : ℕ} (x : Result k r) := x.bitWork+x.codecWork
def Result.cells {k r : ℕ} (x : Result k r) := x.bitCells+x.codecCells

theorem conjugates_height {r : ℕ} (B : ℕ) (hB : 2 ≤ B)
    (is : List (Fin r)) (hi : is = List.finRange r) (v : Vector GaussianRational r)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B) (i : Fin r) :
    compactGaussianHeight (conjugates B hB is hi v hv).observed.arithmetic.value[i] ≤ B := by
  rw [(conjugates_spec B hB is hi v hv).1,CompactTailObserved.conjugates_arithmetic_eq,
    CompactTailShared.conjugates_value,compact_gaussian_star_height]
  exact hv i

/-- Cache each actual initialization once. The outer table does not produce its own conjugates. -/
def cached {k r : ℕ} (B : ℕ) (hB : 2 ≤ B)
    (is : List (Fin r)) (hi : is = List.finRange r)
    (js : List (Fin k)) (hj : js = List.finRange k)
    (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) : Result k r :=
  let cv := conjugates B hB is hi v hv
  let adj := adjoints B hB is hi js hj A hA
  let initial := outerUsing B is hi v cv.observed.arithmetic.value hv
    (conjugates_height B hB is hi v hv)
  ⟨GaussianLedgerAssembly.toProducer cv,GaussianLedgerAssembly.toProducer adj,
    GaussianLedgerAssembly.toProducer initial⟩

theorem cached_observed {k r : ℕ} (B : ℕ) (hB : 2 ≤ B)
    (is : List (Fin r)) (hi : is = List.finRange r)
    (js : List (Fin k)) (hj : js = List.finRange k)
    (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    let out := cached B hB is hi js hj v A hv hA
    out.cv.observed = CompactTailObserved.conjugates is hi v ∧
    out.adj.observed = CompactTailObserved.adjoints is hi js hj A ∧
    out.initial.observed = CompactTailObserved.outer is hi v
      (CompactTailObserved.conjugates is hi v).arithmetic.value := by
  have hc := (conjugates_spec B hB is hi v hv).1
  have ha := (adjoints_spec B hB is hi js hj A hA).1
  have ho := (outerUsing_spec B is hi v
    (conjugates B hB is hi v hv).observed.arithmetic.value hv
    (conjugates_height B hB is hi v hv)).1
  refine ⟨hc,ha,?_⟩
  dsimp only [cached,GaussianLedgerAssembly.toProducer]
  rw [ho,hc]

theorem cached_bound {k r : ℕ} (B : ℕ) (hB : 2 ≤ B)
    (is : List (Fin r)) (hi : is = List.finRange r)
    (js : List (Fin k)) (hj : js = List.finRange k)
    (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    let out := cached B hB is hi js hj v A hv hA
    out.cells ≤ out.work ∧ out.work ≤ workCap k r B := by
  have hc := (conjugates_spec B hB is hi v hv).2.2.2
  have ha := (adjoints_spec B hB is hi js hj A hA).2.2.2
  have ho := (outerUsing_spec B is hi v
    (conjugates B hB is hi v hv).observed.arithmetic.value hv
    (conjugates_height B hB is hi v hv)).2.2.2
  dsimp only [cached,Result.cells,Result.work,Result.bitWork,Result.bitCells,
    Result.codecWork,Result.codecCells,GaussianLedgerAssembly.toProducer,
    FixedLedgerRootDriver.Result.cells,FixedLedgerRootDriver.Result.work,
    FixedLedgerCodecRoot.Result.cells,FixedLedgerCodecRoot.Result.work,workCap] at hc ha ho ⊢
  constructor <;> omega

/-- Add already incurred initialization fees without changing root scalars or words. -/
def attach {k r w : ℕ} (init : Result k r) (root : FixedLedgerCodecRoot.Result w) :
    FixedLedgerCodecRoot.Result w :=
  { root with
    bitWork := init.bitWork+root.bitWork
    bitCells := init.bitCells+root.bitCells
    codecWork := init.codecWork+root.codecWork
    codecCells := init.codecCells+root.codecCells }

theorem attach_totals {k r w : ℕ} (init : Result k r) (root : FixedLedgerCodecRoot.Result w) :
    (attach init root).work = init.work+root.work ∧
    (attach init root).cells = init.cells+root.cells := by
  simp only [attach,Result.work,Result.cells,FixedLedgerCodecRoot.Result.work,
    FixedLedgerCodecRoot.Result.cells]
  constructor <;> omega

end QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerInitialization
