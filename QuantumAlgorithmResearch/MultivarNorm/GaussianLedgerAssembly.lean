module

public import QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerFold
public import QuantumAlgorithmResearch.MultivarNorm.FixedLedgerRootDriver
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Tabulate
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Traversal
/-! # Saved-child assembly with paid ledger folds

The generator saves each actual child once and inherits all four fee fields.
Assembly receives no producer function. Its two paid folds supply the returned
scalar ledger and retained words, without losing nested fees or observations.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerAssembly
open GaussianTraversal CompactTailShared

abbrev Producer (α : Type) := FixedLedgerCodecDriver.Result (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α)
abbrev Saved (α : Type) := FixedLedgerCodecDriver.Result (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Generated α)
abbrev Result (w : ℕ) (α : Type) :=
  FixedLedgerRootDriver.Result w (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α)
    (fun x => x.arithmetic.work) (fun x => x.arithmetic.cells)

def generate {ι α : Type} (f : ι → Producer α) : List ι → Saved α
  | [] => ⟨⟨[],0,1,0⟩,0,0,0,0⟩
  | i::is =>
    let child := f i
    let tail := generate f is
    ⟨⟨child.observed.arithmetic::tail.observed.runs,
      child.observed.counts+tail.observed.nested,
      tail.observed.checks+1,tail.observed.items+1⟩,
      child.bitWork+tail.bitWork,child.bitCells+tail.bitCells,
      child.codecWork+tail.codecWork,child.codecCells+tail.codecCells⟩

theorem generate_observed {ι α : Type} (f : ι → Producer α) (is : List ι) :
    (generate f is).observed = Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.generate (fun i => (f i).observed) is := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [generate,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.generate,ih]

theorem generate_fees {ι α : Type} (f : ι → Producer α) (is : List ι) :
    (generate f is).bitWork = (is.map (fun i => (f i).bitWork)).sum ∧
    (generate f is).bitCells = (is.map (fun i => (f i).bitCells)).sum ∧
    (generate f is).codecWork = (is.map (fun i => (f i).codecWork)).sum ∧
    (generate f is).codecCells = (is.map (fun i => (f i).codecCells)).sum := by
  induction is with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons i is ih => simp only [generate,List.map_cons,List.sum_cons,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2]; tauto

theorem generate_bound {ι α : Type} (f : ι → Producer α) (is : List ι) (P : ℕ)
    (h : ∀ i ∈ is, (f i).cells ≤ (f i).work ∧ (f i).work ≤ P) :
    (generate f is).cells ≤ (generate f is).work ∧
    (generate f is).work ≤ is.length*P := by
  induction is with
  | nil => simp [generate,FixedLedgerCodecDriver.Result.work,FixedLedgerCodecDriver.Result.cells]
  | cons i is ih =>
    have hi := h i (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    dsimp only [generate,FixedLedgerCodecDriver.Result.work,FixedLedgerCodecDriver.Result.cells] at *
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def assemble {α : Type} {n : ℕ} (C : ℕ) (saved : Saved α)
    (hn : saved.observed.runs.length = n)
    (hw : (saved.observed.runs.map (fun q => q.work)).sum ≤ C)
    (hc : (saved.observed.runs.map (fun q => q.cells)).sum ≤ C) :
    Result C.size (Vector α n) :=
  let values := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.project saved.observed.runs
  let work := GaussianLedgerFold.sumField C (fun q => q.work) saved.observed.runs hw
  let cells := GaussianLedgerFold.sumField C (fun q => q.cells) saved.observed.runs hc
  let out := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.collect values.values (Array.emptyWithCapacity n)
  let vector : Vector α n := ⟨out.value,by
    simp [out,values,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.collect_size,(Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.project_spec saved.observed.runs).1,hn]⟩
  let observed : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed (Vector α n) :=
    ⟨⟨vector,work.val.observed.value,cells.val.observed.value⟩,saved.observed.nested + fun
      | .child => saved.observed.items
      | .check => saved.observed.checks+values.checks+work.val.observed.checks+cells.val.observed.checks+out.calls
      | .cons => saved.observed.items+values.reads
      | .field => values.reads+work.val.observed.reads+cells.val.observed.reads
      | .ledgerAdd => work.val.observed.reads+cells.val.observed.reads
      | .reserve => 1
      | .push => out.pushes
      | .slot => n⟩
  ⟨observed,⟨work.val.observed.value,cells.val.observed.value,
    ⟨work.val.bits,cells.val.bits,work.val.length_le,cells.val.length_le,
      work.val.bitValue_eq,cells.val.bitValue_eq⟩,
    saved.bitWork+(work.val.bitWork+cells.val.bitWork),
    saved.bitCells+(work.val.bitCells+cells.val.bitCells),
    saved.codecWork+(work.val.codecWork+cells.val.codecWork),
    saved.codecCells+(work.val.codecCells+cells.val.codecCells)⟩,rfl,rfl⟩

theorem assemble_observed {α : Type} {n : ℕ} (C : ℕ) (saved : Saved α)
    (hn : saved.observed.runs.length = n)
    (hw : (saved.observed.runs.map (fun q => q.work)).sum ≤ C)
    (hc : (saved.observed.runs.map (fun q => q.cells)).sum ≤ C) :
    (assemble C saved hn hw hc).observed = Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.assemble saved.observed hn := by
  have hw' := (GaussianLedgerFold.sumField C (fun q => q.work) saved.observed.runs hw).property.1
  have hc' := (GaussianLedgerFold.sumField C (fun q => q.cells) saved.observed.runs hc).property.1
  dsimp only [assemble,Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.assemble]
  rw [hw',hc']
  rfl

theorem assemble_spec {α : Type} {n : ℕ} (C : ℕ) (saved : Saved α)
    (hn : saved.observed.runs.length = n)
    (hw : (saved.observed.runs.map (fun q => q.work)).sum ≤ C)
    (hc : (saved.observed.runs.map (fun q => q.cells)).sum ≤ C)
    (hs : saved.cells ≤ saved.work) :
    let out := assemble C saved hn hw hc
    out.observed = Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.assemble saved.observed hn ∧
    out.words.workBits.length = (if n=0 then 0 else C.size) ∧
    out.words.cellsBits.length = (if n=0 then 0 else C.size) ∧
    out.cells ≤ out.work ∧ out.work ≤ saved.work+80*n*(C.size+1)^2 ∧
    out.ledger.codecWork ≤ saved.codecWork+40*n*(C.size+1)^2 := by
  subst n
  have a := (GaussianLedgerFold.sumField C (fun q => q.work) saved.observed.runs hw).property
  have b := (GaussianLedgerFold.sumField C (fun q => q.cells) saved.observed.runs hc).property
  have al := a.2.1
  have bl := b.2.1
  refine ⟨assemble_observed C saved rfl hw hc,al,bl,?_,?_,?_⟩
  · dsimp only [assemble,FixedLedgerRootDriver.Result.work,FixedLedgerRootDriver.Result.cells,
      FixedLedgerCodecRoot.Result.work,FixedLedgerCodecRoot.Result.cells,
      FixedLedgerCodecDriver.Result.work,FixedLedgerCodecDriver.Result.cells] at hs ⊢
    have aw := a.2.2.1
    have bw := b.2.2.1
    dsimp only [GaussianLedgerFold.Result.cells,GaussianLedgerFold.Result.work] at aw bw
    omega
  · have aw := a.2.2.2.1
    have bw := b.2.2.2.1
    dsimp only [assemble,FixedLedgerRootDriver.Result.work,FixedLedgerCodecRoot.Result.work,
      FixedLedgerCodecDriver.Result.work,GaussianLedgerFold.Result.work] at aw bw ⊢
    nlinarith
  · have aw := a.2.2.2.2
    have bw := b.2.2.2.2
    dsimp only [assemble]
    nlinarith

end QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerAssembly
