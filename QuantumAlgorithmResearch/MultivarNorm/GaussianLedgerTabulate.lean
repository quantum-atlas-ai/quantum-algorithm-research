module

public import QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerAssembly
public import QuantumAlgorithmResearch.MultivarNorm.GaussianSourceIndices
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Indices
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Traversal

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Paid saved-list tabulators with inherited child fees

The scalar cap is derived from bounds on the actual children, independently
of their new paid costs. Both row and outer assembly consume saved Runs.
-/
namespace QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerAssembly

open GaussianTraversal

private theorem generated_caps {α : Type} {n : ℕ} (L : ℕ)
    (is : List (Fin n)) (hi : is = List.finRange n) (f : Fin n → Producer α)
    (hf : ∀ i, (f i).observed.arithmetic.cells ≤ (f i).observed.arithmetic.work ∧
      (f i).observed.arithmetic.work ≤ L) :
    ((generate f is).observed.runs.map (fun q => q.work)).sum ≤ n*L ∧
    ((generate f is).observed.runs.map (fun q => q.cells)).sum ≤ n*L := by
  have hq : ∀ q ∈ (generate f is).observed.runs, q.cells ≤ q.work ∧ q.work ≤ L := by
    intro q hq
    rw [generate_observed,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.generate_runs] at hq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    exact hf i
  have hn : (generate f is).observed.runs.length = n := by
    simp [generate_observed,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.generate_runs,hi]
  have hw := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sumField_bound (fun q => q.work)
    (generate f is).observed.runs L (fun q h => (hq q h).2)
  have hc := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sumField_bound (fun q => q.cells)
    (generate f is).observed.runs L (fun q h => (hq q h).1.trans (hq q h).2)
  rw [(Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sumField_spec _ _).1] at hw hc
  simpa only [hn] using And.intro hw hc

def tabulateUsing {α : Type} {n : ℕ} (L : ℕ)
    (is : List (Fin n)) (hi : is = List.finRange n) (f : Fin n → Producer α)
    (hf : ∀ i, (f i).observed.arithmetic.cells ≤ (f i).observed.arithmetic.work ∧
      (f i).observed.arithmetic.work ≤ L) : Result (n*L).size (Vector α n) :=
  let saved := generate f is
  assemble (n*L) saved (by simp [saved,generate_observed,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.generate_runs,hi])
    (by exact (generated_caps L is hi f hf).1)
    (by exact (generated_caps L is hi f hf).2)

theorem tabulateUsing_observed {α : Type} {n : ℕ} (L : ℕ)
    (is : List (Fin n)) (hi : is = List.finRange n) (f : Fin n → Producer α)
    (hf : ∀ i, (f i).observed.arithmetic.cells ≤ (f i).observed.arithmetic.work ∧
      (f i).observed.arithmetic.work ≤ L) :
    (tabulateUsing L is hi f hf).observed =
      Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing is hi (fun i => (f i).observed) := by
  simp only [tabulateUsing,assemble_observed,generate_observed,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.tabulateUsing]

theorem tabulateUsing_scalar {α : Type} {n : ℕ} (L : ℕ)
    (is : List (Fin n)) (hi : is = List.finRange n) (f : Fin n → Producer α)
    (hf : ∀ i, (f i).observed.arithmetic.cells ≤ (f i).observed.arithmetic.work ∧
      (f i).observed.arithmetic.work ≤ L) :
    (tabulateUsing L is hi f hf).observed.arithmetic.cells ≤
      (tabulateUsing L is hi f hf).observed.arithmetic.work ∧
    (tabulateUsing L is hi f hf).observed.arithmetic.work ≤ n*L := by
  rw [tabulateUsing_observed,GaussianTraversal.tabulateUsing_arithmetic_eq]
  exact GaussianStructural.tabulate_bound (fun i => (f i).observed.arithmetic) L hf

theorem tabulateUsing_bound {α : Type} {n : ℕ} (L P : ℕ)
    (is : List (Fin n)) (hi : is = List.finRange n) (f : Fin n → Producer α)
    (hf : ∀ i, (f i).observed.arithmetic.cells ≤ (f i).observed.arithmetic.work ∧
      (f i).observed.arithmetic.work ≤ L)
    (hp : ∀ i, (f i).cells ≤ (f i).work ∧ (f i).work ≤ P) :
    let out := tabulateUsing L is hi f hf
    out.cells ≤ out.work ∧ out.work ≤ n*P+80*n*((n*L).size+1)^2 := by
  have hg := generate_bound f is P (fun i _ => hp i)
  have hs : (generate f is).work ≤ n*P := by simpa only [hi,List.length_finRange] using hg.2
  have ha := assemble_spec (n:=n) (n*L) (generate f is)
    (by simp [generate_observed,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.generate_runs,hi])
    (generated_caps L is hi f hf).1 (generated_caps L is hi f hf).2 hg.1
  exact ⟨ha.2.2.2.1,ha.2.2.2.2.1.trans (Nat.add_le_add_right hs _)⟩

/-- Forget only the word representation; keep the actual result and all four fees. -/
def toProducer {α : Type} {w : ℕ} (out : Result w α) : Producer α :=
  ⟨out.observed,out.ledger.bitWork,out.ledger.bitCells,out.ledger.codecWork,out.ledger.codecCells⟩

def tableUsing {r : ℕ} (L : ℕ) (is : List (Fin r)) (hi : is = List.finRange r)
    (f : Fin r → Fin r → Producer GaussianRational)
    (hf : ∀ i j, (f i j).observed.arithmetic.cells ≤ (f i j).observed.arithmetic.work ∧
      (f i j).observed.arithmetic.work ≤ L) :
    Result (r*(r*L)).size (GaussianRationalTable r) :=
  tabulateUsing (r*L) is hi (fun i => toProducer (tabulateUsing L is hi (f i) (hf i)))
    (fun i => tabulateUsing_scalar L is hi (f i) (hf i))

theorem tableUsing_observed {r : ℕ} (L : ℕ) (is : List (Fin r)) (hi : is = List.finRange r)
    (f : Fin r → Fin r → Producer GaussianRational)
    (hf : ∀ i j, (f i j).observed.arithmetic.cells ≤ (f i j).observed.arithmetic.work ∧
      (f i j).observed.arithmetic.work ≤ L) :
    (tableUsing L is hi f hf).observed =
      GaussianTraversal.tableUsing is hi (fun i j => (f i j).observed) := by
  simp only [tableUsing,tabulateUsing_observed,toProducer,GaussianTraversal.tableUsing]

theorem tableUsing_bound {r : ℕ} (L P : ℕ) (is : List (Fin r)) (hi : is = List.finRange r)
    (f : Fin r → Fin r → Producer GaussianRational)
    (hf : ∀ i j, (f i j).observed.arithmetic.cells ≤ (f i j).observed.arithmetic.work ∧
      (f i j).observed.arithmetic.work ≤ L)
    (hp : ∀ i j, (f i j).cells ≤ (f i j).work ∧ (f i j).work ≤ P) :
    let out := tableUsing L is hi f hf
    out.cells ≤ out.work ∧
    out.work ≤ r^2*P+80*r*(r+1)*((r^2*L).size+1)^2 := by
  have hrow := fun i => tabulateUsing_bound L P is hi (f i) (hf i) (hp i)
  have hout := tabulateUsing_bound (r*L) (r*P+80*r*((r*L).size+1)^2) is hi
    (fun i => toProducer (tabulateUsing L is hi (f i) (hf i)))
    (fun i => tabulateUsing_scalar L is hi (f i) (hf i)) hrow
  have hrr : r ≤ r^2 := by
    cases r with
    | zero => simp
    | succ r => nlinarith
  have hr : r*L ≤ r^2*L := Nat.mul_le_mul_right L hrr
  have hwidth : ((r*L).size+1)^2 ≤ ((r^2*L).size+1)^2 :=
    Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.size_le_size hr) 1) 2
  refine ⟨hout.1,?_⟩
  calc
    (tableUsing L is hi f hf).work ≤
        r*(r*P+80*r*((r*L).size+1)^2)+80*r*((r^2*L).size+1)^2 := by
      simpa only [tableUsing,pow_two,Nat.mul_assoc] using hout.2
    _ ≤ r*(r*P+80*r*((r^2*L).size+1)^2)+80*r*((r^2*L).size+1)^2 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left r
        (Nat.add_le_add_left (Nat.mul_le_mul_left (80*r) hwidth) (r*P))) _
    _ = r^2*P+80*r*(r+1)*((r^2*L).size+1)^2 := by ring

theorem tableUsing_scalar {r : ℕ} (L : ℕ) (is : List (Fin r)) (hi : is = List.finRange r)
    (f : Fin r → Fin r → Producer GaussianRational)
    (hf : ∀ i j, (f i j).observed.arithmetic.cells ≤ (f i j).observed.arithmetic.work ∧
      (f i j).observed.arithmetic.work ≤ L) :
    (tableUsing L is hi f hf).observed.arithmetic.cells ≤
      (tableUsing L is hi f hf).observed.arithmetic.work ∧
    (tableUsing L is hi f hf).observed.arithmetic.work ≤ r^2*L := by
  rw [tableUsing_observed,GaussianTraversal.tableUsing_arithmetic_eq]
  exact GaussianStructural.table_bound (fun i j => (f i j).observed.arithmetic) L hf

/-- Leaf source arithmetic remains in the old scalar ledger; no new fold fees yet. -/
def leaf {α : Type} (q : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run α) : Producer α :=
  ⟨⟨q,0⟩,0,0,0,0⟩

private theorem outer_entry_bound {r : ℕ} (B : ℕ)
    (is : List (Fin r)) (hi : is = List.finRange r) (v : Vector GaussianRational r)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B) (i j : Fin r) :
    let cv := CompactTailObserved.conjugates is hi v
    (GaussianStructural.mul v[i] cv.arithmetic.value[j]).cells ≤
      (GaussianStructural.mul v[i] cv.arithmetic.value[j]).work ∧
    (GaussianStructural.mul v[i] cv.arithmetic.value[j]).work ≤ GaussianStructural.workCap B.size := by
  apply GaussianStructural.mul_bound _ _ B.size (Nat.size_le_size (hv i))
  rw [CompactTailObserved.conjugates_arithmetic_eq,CompactTailShared.conjugates_value,
    compact_gaussian_star_height]
  exact Nat.size_le_size (hv j)

/-- Actual initial outer table, with no supplied intermediate scalar cap.
Only this table's ledger folds are priced here, not the preceding conjugate table. -/
def outer {r : ℕ} (B : ℕ) (is : List (Fin r)) (hi : is = List.finRange r)
    (v : Vector GaussianRational r) (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B) :
    Result (r*(r*GaussianStructural.workCap B.size)).size (GaussianRationalTable r) :=
  let cv := CompactTailObserved.conjugates is hi v
  tableUsing (GaussianStructural.workCap B.size) is hi
    (fun i j => leaf (GaussianStructural.mul v[i] cv.arithmetic.value[j]))
    (by exact outer_entry_bound B is hi v hv)

theorem outer_spec {r : ℕ} (B : ℕ) (is : List (Fin r)) (hi : is = List.finRange r)
    (v : Vector GaussianRational r) (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B) :
    let L := GaussianStructural.workCap B.size
    let out := outer B is hi v hv
    out.observed = CompactTailObserved.outer is hi v
      (CompactTailObserved.conjugates is hi v).arithmetic.value ∧
    out.observed.arithmetic.cells ≤ out.observed.arithmetic.work ∧
    out.observed.arithmetic.work ≤ r^2*L ∧
    out.cells ≤ out.work ∧ out.work ≤ 80*r*(r+1)*((r^2*L).size+1)^2 := by
  let cv := CompactTailObserved.conjugates is hi v
  let f := fun (i j : Fin r) => leaf (GaussianStructural.mul v[i] cv.arithmetic.value[j])
  have ho := tableUsing_observed (GaussianStructural.workCap B.size) is hi f
    (outer_entry_bound B is hi v hv)
  have hs := tableUsing_scalar (GaussianStructural.workCap B.size) is hi f
    (outer_entry_bound B is hi v hv)
  have hb := tableUsing_bound (GaussianStructural.workCap B.size) 0 is hi f
    (outer_entry_bound B is hi v hv) (fun _ _ => ⟨Nat.le_refl 0,Nat.le_refl 0⟩)
  refine ⟨?_,hs.1,hs.2,hb.1,?_⟩
  · simpa only [outer,f,leaf,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.lift,CompactTailObserved.outer] using ho
  · simpa only [outer,f,Nat.mul_zero,Nat.zero_add] using hb.2

end QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerAssembly
