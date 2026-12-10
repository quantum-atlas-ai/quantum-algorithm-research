import QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerTabulate
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data
import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Tabulate
import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Traversal
open Qatlib.Concepts.SdpDuality.StrongDuality

namespace Tests.MultivarNormGaussianLedgerFold
open QuantumAlgorithmResearch.MultivarNorm

example {α : Type} (C : ℕ) (field : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run α → ℕ)
    (qs : List (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run α)) (h : (qs.map field).sum ≤ C) :
    let out := (GaussianLedgerFold.sumField C field qs h).val
    out.observed = Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.sumField field qs ∧
    out.bits.length = (if qs.length=0 then 0 else C.size) ∧
    out.cells ≤ out.work ∧ out.work ≤ 40*qs.length*(C.size+1)^2 ∧
    out.codecWork ≤ 20*qs.length*(C.size+1)^2 :=
  GaussianLedgerFold.sumField_spec C field qs h

/-- All fee fields of every actual child are retained, not just their sum. -/
example {ι α : Type} (f : ι → GaussianLedgerAssembly.Producer α) (is : List ι) :
    (GaussianLedgerAssembly.generate f is).bitWork = (is.map (fun i => (f i).bitWork)).sum ∧
    (GaussianLedgerAssembly.generate f is).bitCells = (is.map (fun i => (f i).bitCells)).sum ∧
    (GaussianLedgerAssembly.generate f is).codecWork = (is.map (fun i => (f i).codecWork)).sum ∧
    (GaussianLedgerAssembly.generate f is).codecCells = (is.map (fun i => (f i).codecCells)).sum :=
  GaussianLedgerAssembly.generate_fees f is

example {α : Type} {n : ℕ} (C : ℕ) (saved : GaussianLedgerAssembly.Saved α)
    (hn : saved.observed.runs.length = n)
    (hw : (saved.observed.runs.map (fun q => q.work)).sum ≤ C)
    (hc : (saved.observed.runs.map (fun q => q.cells)).sum ≤ C)
    (hs : saved.cells ≤ saved.work) :
    let out := GaussianLedgerAssembly.assemble C saved hn hw hc
    out.observed = Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.assemble saved.observed hn ∧
    out.words.workBits.length = (if n=0 then 0 else C.size) ∧
    out.words.cellsBits.length = (if n=0 then 0 else C.size) ∧
    out.cells ≤ out.work ∧ out.work ≤ saved.work+80*n*(C.size+1)^2 ∧
    out.ledger.codecWork ≤ saved.codecWork+40*n*(C.size+1)^2 :=
  GaussianLedgerAssembly.assemble_spec C saved hn hw hc hs

example {r : ℕ} (L P : ℕ) (is : List (Fin r)) (hi : is = List.finRange r)
    (f : Fin r → Fin r → GaussianLedgerAssembly.Producer GaussianRational)
    (hf : ∀ i j, (f i j).observed.arithmetic.cells ≤ (f i j).observed.arithmetic.work ∧
      (f i j).observed.arithmetic.work ≤ L)
    (hp : ∀ i j, (f i j).cells ≤ (f i j).work ∧ (f i j).work ≤ P) :
    let out := GaussianLedgerAssembly.tableUsing L is hi f hf
    out.observed = GaussianTraversal.tableUsing is hi (fun i j => (f i j).observed) ∧
    out.cells ≤ out.work ∧
    out.work ≤ r^2*P+80*r*(r+1)*((r^2*L).size+1)^2 :=
  ⟨GaussianLedgerAssembly.tableUsing_observed L is hi f hf,
    GaussianLedgerAssembly.tableUsing_bound L P is hi f hf hp⟩

/-- A real outer-table consumer obtains its cap only from original input heights. -/
example {r : ℕ} (B : ℕ) (is : List (Fin r)) (hi : is = List.finRange r)
    (v : Vector GaussianRational r) (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B) :
    let L := GaussianStructural.workCap B.size
    let out := GaussianLedgerAssembly.outer B is hi v hv
    out.observed = CompactTailObserved.outer is hi v
      (CompactTailObserved.conjugates is hi v).arithmetic.value ∧
    out.observed.arithmetic.cells ≤ out.observed.arithmetic.work ∧
    out.observed.arithmetic.work ≤ r^2*L ∧
    out.cells ≤ out.work ∧ out.work ≤ 80*r*(r+1)*((r^2*L).size+1)^2 :=
  GaussianLedgerAssembly.outer_spec B is hi v hv

private def qs : List (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run ℕ) := [⟨7,1,0⟩,⟨7,1,0⟩,⟨7,1,0⟩]
private def folded := (GaussianLedgerFold.sumField 3 (fun q => q.work) qs (by decide)).val

/-- Equal nonzero values occur three times, with three actual encodings. -/
example : folded.observed.value = 3 ∧ folded.observed.checks = 4 ∧ folded.observed.reads = 3 ∧
    folded.bits = [true,true] ∧ folded.work = 168 ∧ folded.cells = 18 ∧
    folded.bitWork = 117 ∧ folded.bitCells = 15 ∧
    folded.codecWork = 51 ∧ folded.codecCells = 3 := by
  decide +kernel

private def zeroQs : List (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run ℕ) := [⟨5,0,0⟩,⟨5,0,0⟩]
private def zeroFold := (GaussianLedgerFold.sumField 0 (fun q => q.work) zeroQs (by decide)).val
example : zeroFold.work = 10 ∧ zeroFold.cells = 2 ∧ zeroFold.bits = [] ∧
    zeroFold.bitWork = 6 ∧ zeroFold.codecWork = 4 ∧
    zeroFold.observed.checks = 3 ∧ zeroFold.observed.reads = 2 := by
  decide +kernel

example (C : ℕ) :
    (GaussianLedgerFold.sumField C (fun q : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run ℕ => q.work) [] (Nat.zero_le C)).val.work = 0 ∧
    (GaussianLedgerFold.sumField C (fun q : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run ℕ => q.work) [] (Nat.zero_le C)).val.bits = [] :=
  ⟨rfl,rfl⟩

/-- Synthetic inherited fees have distinct fields to catch swaps and duplicate accumulation. -/
private def f (i : Fin 2) : GaussianLedgerAssembly.Producer ℕ :=
  ⟨⟨⟨i.val,1,0⟩,fun _ => i.val+1⟩,5,1,7,2⟩
private def vec := GaussianLedgerAssembly.tabulateUsing 1 (List.finRange 2) rfl f
  (fun _ => ⟨Nat.zero_le 1,Nat.le_refl 1⟩)

example : vec.observed.arithmetic.value = #v[0,1] ∧
    vec.observed.arithmetic.work = 2 ∧ vec.observed.arithmetic.cells = 0 ∧
    vec.work = 229 ∧ vec.cells = 28 ∧
    vec.ledger.bitWork = 166 ∧ vec.ledger.bitCells = 22 ∧
    vec.ledger.codecWork = 63 ∧ vec.ledger.codecCells = 6 ∧
    vec.observed.counts .child = 5 ∧ vec.observed.counts .ledgerAdd = 7 := by
  decide +kernel

private def g (_ _ : Fin 2) : GaussianLedgerAssembly.Producer GaussianRational :=
  ⟨⟨⟨1,1,0⟩,fun _ => 3⟩,5,1,7,2⟩
private def g0 (_ _ : Fin 2) : GaussianLedgerAssembly.Producer GaussianRational :=
  ⟨⟨⟨1,1,0⟩,fun _ => 3⟩,0,0,0,0⟩
private def mat := GaussianLedgerAssembly.tableUsing 1 (List.finRange 2) rfl g
  (fun _ _ => ⟨Nat.zero_le 1,Nat.le_refl 1⟩)
private def mat0 := GaussianLedgerAssembly.tableUsing 1 (List.finRange 2) rfl g0
  (fun _ _ => ⟨Nat.zero_le 1,Nat.le_refl 1⟩)

/-- Actual row and outer fees survive; equal scalar fields are never deduplicated. -/
example : mat.observed.arithmetic.work = 4 ∧ mat.observed.arithmetic.cells = 0 ∧
    mat.work = 779 ∧ mat.cells = 88 ∧ mat.ledger.bitWork = 564 ∧ mat.ledger.bitCells = 72 ∧
    mat.ledger.codecWork = 215 ∧ mat.ledger.codecCells = 16 ∧
    mat.words.workBits = [false,false,true] ∧ mat.words.cellsBits = [false,false,false] ∧
    mat.observed.counts .child = 18 ∧ mat.observed.counts .ledgerAdd = 24 := by
  decide +kernel

example : mat0.ledger.bitWork+20 = mat.ledger.bitWork ∧
    mat0.ledger.bitCells+4 = mat.ledger.bitCells ∧
    mat0.ledger.codecWork+28 = mat.ledger.codecWork ∧
    mat0.ledger.codecCells+8 = mat.ledger.codecCells := by
  decide +kernel

example : mat.observed = mat0.observed := by
  simp only [mat,mat0,GaussianLedgerAssembly.tableUsing_observed,g,g0]

private def emptyF : Fin 0 → Fin 0 → GaussianLedgerAssembly.Producer GaussianRational :=
  fun i => Fin.elim0 i
private def emptyTable := GaussianLedgerAssembly.tableUsing 19 [] rfl emptyF
  (fun i => Fin.elim0 i)

example : emptyTable.work = 0 ∧ emptyTable.cells = 0 ∧
    emptyTable.words.workBits = [] ∧ emptyTable.words.cellsBits = [] ∧
    emptyTable.observed.counts .check = 5 ∧ emptyTable.observed.counts .reserve = 1 ∧
    emptyTable.observed.counts .ledgerAdd = 0 := by
  decide +kernel

private def originalV : Vector GaussianRational 1 := #v[1]
private theorem originalHeight : ∀ i : Fin 1, compactGaussianHeight originalV[i] ≤ 2 := by
  intro i; have hi : i = 0 := Subsingleton.elim _ _; subst i; decide
private def originalOut := GaussianLedgerAssembly.outer 2 [0] rfl originalV originalHeight

example : originalOut.observed.arithmetic.value = #v[#v[1]] := by
  have h := (GaussianLedgerAssembly.outer_spec 2 [0] rfl originalV originalHeight).1
  change originalOut.observed = _ at h
  rw [h]
  decide +kernel

example : 0 < originalOut.ledger.codecCells := by
  decide +kernel

/-- Saved lists represent the final old scalar fields, not the new fee counters. -/
example {w : ℕ} {α : Type} (out : GaussianLedgerAssembly.Result w α) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue out.words.workBits = out.observed.arithmetic.work ∧
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue out.words.cellsBits = out.observed.arithmetic.cells :=
  ⟨out.words.workValue,out.words.cellsValue⟩

#print axioms GaussianLedgerFold.prepend_spec
#print axioms GaussianLedgerFold.sumField_spec
#print axioms GaussianLedgerAssembly.generate_fees
#print axioms GaussianLedgerAssembly.assemble_spec
#print axioms GaussianLedgerAssembly.tableUsing_bound
#print axioms GaussianLedgerAssembly.outer_spec

end Tests.MultivarNormGaussianLedgerFold
