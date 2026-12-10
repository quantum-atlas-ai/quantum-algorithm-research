module

public import QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerStepTables

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Saved-fold stages feeding the actual fixed step merge
The merge still executes and pays its six encoders. Saved table fees are
attached componentwise; the old reference step is used only in proofs.
-/
namespace QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerStepTables

open FixedLedgerCodecStep (StepResult)

def attach {k r w : ℕ} (s : Stages k r) (q : FixedLedgerCodecRoot.Result w) :
    FixedLedgerCodecRoot.Result w :=
  {q with
    bitWork := s.left.bitWork+s.terms.bitWork+s.next.bitWork+q.bitWork
    bitCells := s.left.bitCells+s.terms.bitCells+s.next.bitCells+q.bitCells
    codecWork := s.left.codecWork+s.terms.codecWork+s.next.codecWork+q.codecWork
    codecCells := s.left.codecCells+s.terms.codecCells+s.next.codecCells+q.codecCells}

theorem attach_totals {k r w : ℕ} (s : Stages k r) (q : FixedLedgerCodecRoot.Result w) :
    (attach s q).work = s.work+q.work ∧ (attach s q).cells = s.cells+q.cells := by
  dsimp only [attach,Stages.work,Stages.cells,FixedLedgerCodecDriver.Result.work,
    FixedLedgerCodecDriver.Result.cells,FixedLedgerCodecRoot.Result.work,FixedLedgerCodecRoot.Result.cells]
  constructor <;> omega

theorem attach_codec {k r w : ℕ} (s : Stages k r) (q : FixedLedgerCodecRoot.Result w) :
    (attach s q).codecWork ≤ s.work+q.codecWork := by
  dsimp only [attach,Stages.work,FixedLedgerCodecDriver.Result.work]
  omega

/-- The supplied stages are actual saved outputs; Matches is proof-only. -/
def prepared {k r : ℕ} (C : ℕ)
    (is : List (Fin r)) (hi : is = List.finRange r)
    (js : List (Fin k)) (hj : js = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r)
    (s : Stages k r) (he : Matches is hi js hj A adj Y s)
    (h : CompactTailFixedLedger.stepLedgerBound is hi js hj A adj Y C C) :
    StepResult C.size (GaussianRationalTable r) :=
  let ledger := FixedLedgerCodecStep.merge C
    s.left.observed.arithmetic.work s.left.observed.arithmetic.cells
    s.terms.observed.arithmetic.work s.terms.observed.arithmetic.cells
    s.next.observed.arithmetic.work s.next.observed.arithmetic.cells
    (by rw [he.1,he.2.1,he.2.2]; exact h.1.2.2.2.1)
    (by rw [he.1,he.2.1,he.2.2]; exact h.2.2.2.2.1)
  ⟨⟨⟨⟨s.next.observed.arithmetic.value,ledger.workValue,ledger.cellsValue⟩,
    s.left.observed.counts+s.terms.observed.counts+s.next.observed.counts⟩,4⟩,
    attach s ledger,rfl,rfl⟩

theorem prepared_eq {k r : ℕ} (C : ℕ)
    (is : List (Fin r)) (hi : is = List.finRange r)
    (js : List (Fin k)) (hj : js = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r)
    (s : Stages k r) (he : Matches is hi js hj A adj Y s)
    (h : CompactTailFixedLedger.stepLedgerBound is hi js hj A adj Y C C) :
    (prepared C is hi js hj A adj Y s he h).observed =
      (FixedLedgerCodecStep.step C is hi js hj A adj Y h).observed ∧
    (prepared C is hi js hj A adj Y s he h).ledger =
      attach s (FixedLedgerCodecStep.step C is hi js hj A adj Y h).ledger := by
  rcases s with ⟨⟨left,bw₁,bc₁,ew₁,ec₁⟩,⟨terms,bw₂,bc₂,ew₂,ec₂⟩,
    ⟨next,bw₃,bc₃,ew₃,ec₃⟩⟩
  rcases he with ⟨hl,ht,hn⟩
  dsimp only at hl ht hn
  subst left
  subst terms
  subst next
  exact ⟨rfl,rfl⟩

def step {k r : ℕ} (C : ℕ)
    (is : List (Fin r)) (hi : is = List.finRange r)
    (js : List (Fin k)) (hj : js = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r)
    (h : CompactTailFixedLedger.stepLedgerBound is hi js hj A adj Y C C) :
    StepResult C.size (GaussianRationalTable r) :=
  let s := cached C is hi js hj A adj Y h
  prepared C is hi js hj A adj Y s.val s.property.1 h

theorem step_value_eq {k r : ℕ} (C : ℕ)
    (is : List (Fin r)) (hi : is = List.finRange r)
    (js : List (Fin k)) (hj : js = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r)
    (h : CompactTailFixedLedger.stepLedgerBound is hi js hj A adj Y C C) :
    (step C is hi js hj A adj Y h).observed =
      CompactTailFixedLedger.step is hi js hj A adj Y := by
  exact (prepared_eq C is hi js hj A adj Y (cached C is hi js hj A adj Y h).val
    (cached C is hi js hj A adj Y h).property.1 h).1.trans
    (FixedLedgerCodecStep.step_value_eq C is hi js hj A adj Y h)

theorem step_ledger_eq {k r : ℕ} (C : ℕ)
    (is : List (Fin r)) (hi : is = List.finRange r)
    (js : List (Fin k)) (hj : js = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r)
    (h : CompactTailFixedLedger.stepLedgerBound is hi js hj A adj Y C C) :
    (step C is hi js hj A adj Y h).ledger =
      attach (cached C is hi js hj A adj Y h).val
        (FixedLedgerCodecStep.step C is hi js hj A adj Y h).ledger :=
  (prepared_eq C is hi js hj A adj Y (cached C is hi js hj A adj Y h).val
    (cached C is hi js hj A adj Y h).property.1 h).2

theorem step_spec {k r : ℕ} (C : ℕ)
    (is : List (Fin r)) (hi : is = List.finRange r)
    (js : List (Fin k)) (hj : js = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r)
    (h : CompactTailFixedLedger.stepLedgerBound is hi js hj A adj Y C C) :
    let out := step C is hi js hj A adj Y h
    out.observed = CompactTailFixedLedger.step is hi js hj A adj Y ∧
    out.observed.adds = 4 ∧
    out.words.workBits.length = C.size ∧ out.words.cellsBits.length = C.size ∧
    out.cells ≤ out.work ∧ out.work ≤ (tableFactor k r+160)*(C.size+1)^2 ∧
    out.ledger.codecWork ≤ (tableFactor k r+80)*(C.size+1)^2 := by
  let s := cached C is hi js hj A adj Y h
  let old := FixedLedgerCodecStep.step C is hi js hj A adj Y h
  have ho := FixedLedgerCodecStep.step_spec C is hi js hj A adj Y h
  have he := step_ledger_eq C is hi js hj A adj Y h
  have totals := attach_totals s.val old.ledger
  dsimp only
  refine ⟨step_value_eq C is hi js hj A adj Y h,?_,?_,?_,?_,?_,?_⟩
  · rw [step_value_eq]; rfl
  · change (step C is hi js hj A adj Y h).ledger.words.workBits.length = _
    rw [he]; exact ho.2.2.1
  · change (step C is hi js hj A adj Y h).ledger.words.cellsBits.length = _
    rw [he]; exact ho.2.2.2.1
  · change (step C is hi js hj A adj Y h).ledger.cells ≤
      (step C is hi js hj A adj Y h).ledger.work
    rw [he,totals.1,totals.2]
    exact Nat.add_le_add s.property.2.1 ho.2.2.2.2.1
  · change (step C is hi js hj A adj Y h).ledger.work ≤ _
    rw [he,totals.1]
    calc
      _ ≤ tableFactor k r*(C.size+1)^2+160*(C.size+1)^2 :=
        Nat.add_le_add s.property.2.2 ho.2.2.2.2.2.1
      _ = _ := by ring
  · rw [he]
    calc
      _ ≤ s.val.work+old.ledger.codecWork := attach_codec s.val old.ledger
      _ ≤ tableFactor k r*(C.size+1)^2+80*(C.size+1)^2 :=
        Nat.add_le_add s.property.2.2 ho.2.2.2.2.2.2
      _ = _ := by ring

end QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerStepTables
