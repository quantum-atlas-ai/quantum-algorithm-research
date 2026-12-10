module

public import QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerHead
public import QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerPaidStep

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Recursive execution with paid saved-fold step and returning head tables

Each left/product/letter producer and recursive child execute once. The return executes paid head folds and still encodes head;
its result already includes both saved fee records. Old cap proofs are erased.
-/
namespace QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerReturnRun
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

open GaussianTraversal CompactTailShared
open FixedLedgerCodecRun (Result zero)

def Invariant {α : Type} (k r C n : ℕ)
    (reference : FixedLedger.Observed (CompactTailObserved.SpineObserved α n))
    (out : Result C.size α n) : Prop :=
  out.toFixed = reference ∧
    out.paid.bits.words.workBits.length = (if n=0 then 0 else C.size) ∧
    out.paid.bits.words.cellsBits.length = (if n=0 then 0 else C.size) ∧
    out.paid.cells ≤ out.paid.work ∧
    out.paid.work ≤ (GaussianLedgerStepTables.tableFactor k r+GaussianLedgerHead.tableFactor r+280)*n*(C.size+1)^2 ∧
    out.paid.codecWork ≤ (GaussianLedgerStepTables.tableFactor k r+GaussianLedgerHead.tableFactor r+120)*n*(C.size+1)^2

private theorem observed_ext {α : Type} {x y : FixedLedger.Observed α}
    (hv : x.value = y.value) (ha : x.adds = y.adds) : x = y := by
  cases x
  cases y
  simp_all

/-- Execute each paid step and child once, then reuse their checked return. -/
def runList {k r : ℕ} (C : ℕ)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) :
    (n : ℕ) → (Y : GaussianRationalTable r) →
    CompactTailFixedLedger.runLedgerBound states hs letters hl A adj n Y C C →
    {out : Result C.size (GaussianRationalTable r) n //
      Invariant k r C n (CompactTailFixedLedger.runList states hs letters hl A adj n Y) out}
  | 0, _, _ => ⟨zero C.size,rfl,rfl,rfl,Nat.le_refl _,Nat.zero_le _,Nat.zero_le _⟩
  | n+1, Y, h =>
    -- One paid return reuses the already executed step and an abstract checked child.
    let joinStep {k r : ℕ} (C : ℕ)
        (states : List (Fin r)) (hs : states = List.finRange r)
        (letters : List (Fin k)) (hl : letters = List.finRange k)
        (A adj : Vector (GaussianRationalTable r) k) (n : ℕ) (Y : GaussianRationalTable r)
        (h : CompactTailFixedLedger.runLedgerBound states hs letters hl A adj (n+1) Y C C)
        (next : FixedLedgerCodecStep.StepResult C.size (GaussianRationalTable r))
        (hnext : next = GaussianLedgerStepTables.step C states hs letters hl A adj Y h.1)
        (child : {out : Result C.size (GaussianRationalTable r) n //
          Invariant k r C n (CompactTailFixedLedger.runList states hs letters hl A adj n
            next.observed.value.arithmetic.value) out}) :
        {out : Result C.size (GaussianRationalTable r) (n+1) //
          Invariant k r C (n+1) (CompactTailFixedLedger.runList states hs letters hl A adj (n+1) Y) out} :=
      have hn : next.observed = CompactTailFixedLedger.step states hs letters hl A adj Y :=
        by rw [hnext]; exact GaussianLedgerStepTables.step_value_eq C states hs letters hl A adj Y h.1
      have sn : next.observed = CompactTailFixedLedger.step states hs letters hl A adj Y ∧
          next.observed.adds = 4 ∧ next.words.workBits.length = C.size ∧
          next.words.cellsBits.length = C.size ∧ next.cells ≤ next.work ∧
          next.work ≤ (GaussianLedgerStepTables.tableFactor k r+160)*(C.size+1)^2 ∧
          next.ledger.codecWork ≤ (GaussianLedgerStepTables.tableFactor k r+80)*(C.size+1)^2 := by
        rw [hnext]
        exact GaussianLedgerStepTables.step_spec C states hs letters hl A adj Y h.1
      have hv : child.val.paid.bits.observed =
          (CompactTailFixedLedger.runList states hs letters hl A adj n
            next.observed.value.arithmetic.value).value :=
        congrArg FixedLedger.Observed.value child.property.1
      have headCap : GaussianLedgerCommonCap.Caps C (CompactTailObserved.tailAdd states hs Y
          child.val.paid.bits.observed.spine.arithmetic.value.head) := by
        have bw := (FixedLedger.merge3_bound_iff _ _ _ _).mp h.2.1
        have bc := (FixedLedger.merge3_bound_iff _ _ _ _).mp h.2.2.1
        exact ⟨by simpa only [hv,hn] using bw.2.2.1.1,
          by simpa only [hv,hn] using bc.2.2.1.1⟩
      let head := GaussianLedgerHead.tailAdd C states hs Y
        child.val.paid.bits.observed.spine.arithmetic.value.head headCap
      have he := head.property.1
      have hcode : head.val.codecWork ≤ GaussianLedgerHead.tableFactor r*(C.size+1)^2 := by
        have hle : head.val.codecWork ≤ head.val.work := by
          dsimp only [FixedLedgerCodecDriver.Result.work]; omega
        exact hle.trans head.property.2.2
      have hw : FixedLedger.Merge3Bound C next.observed.value.arithmetic.work
          child.val.paid.bits.observed.spine.arithmetic.work head.val.observed.arithmetic.work := by
        simpa only [he,hv,hn] using h.2.1
      have hc : FixedLedger.Merge3Bound C next.observed.value.arithmetic.cells
          child.val.paid.bits.observed.spine.arithmetic.cells head.val.observed.arithmetic.cells := by
        simpa only [he,hv,hn] using h.2.2.1
      let joined := GaussianLedgerHead.join C next child.val.paid head.val hw hc
      let out : Result C.size (GaussianRationalTable r) (n+1) :=
        ⟨joined,next.observed.adds+child.val.fixedAdds+4⟩
      have hj := GaussianLedgerHead.join_spec C next child.val.paid head.val hw hc
        sn.2.2.2.2.1 child.property.2.2.2.1 head.property.2.1
      have hf : out.toFixed = CompactTailFixedLedger.join next.observed child.val.toFixed head.val.observed := by
        apply observed_ext
        · exact hj.1
        · exact (CompactTailFixedLedger.join_adds next.observed child.val.toFixed head.val.observed).symm
      ⟨out,by
        rw [hf,child.property.1]
        rw [he,hv,hn]
        rfl,
      by simpa using hj.2.1,
      by simpa using hj.2.2.1,
      hj.2.2.2.1,by
        change joined.work ≤ (GaussianLedgerStepTables.tableFactor k r+GaussianLedgerHead.tableFactor r+280)*(n+1)*(C.size+1)^2
        calc
          joined.work ≤ head.val.work+next.work+child.val.paid.work+120*(C.size+1)^2 := hj.2.2.2.2.2
          _ ≤ GaussianLedgerHead.tableFactor r*(C.size+1)^2+(GaussianLedgerStepTables.tableFactor k r+160)*(C.size+1)^2+(GaussianLedgerStepTables.tableFactor k r+GaussianLedgerHead.tableFactor r+280)*n*(C.size+1)^2+120*(C.size+1)^2 :=
            Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add head.property.2.2 sn.2.2.2.2.2.1) child.property.2.2.2.2.1) _
          _ = (GaussianLedgerStepTables.tableFactor k r+GaussianLedgerHead.tableFactor r+280)*(n+1)*(C.size+1)^2 := by ring,
      by
        change joined.codecWork ≤ (GaussianLedgerStepTables.tableFactor k r+GaussianLedgerHead.tableFactor r+120)*(n+1)*(C.size+1)^2
        calc
          joined.codecWork ≤ head.val.codecWork+next.ledger.codecWork+child.val.paid.codecWork+40*(C.size+1)^2 :=
            hj.2.2.2.2.1
          _ ≤ GaussianLedgerHead.tableFactor r*(C.size+1)^2+(GaussianLedgerStepTables.tableFactor k r+80)*(C.size+1)^2+(GaussianLedgerStepTables.tableFactor k r+GaussianLedgerHead.tableFactor r+120)*n*(C.size+1)^2+40*(C.size+1)^2 :=
            Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hcode sn.2.2.2.2.2.2) child.property.2.2.2.2.2) _
          _ = (GaussianLedgerStepTables.tableFactor k r+GaussianLedgerHead.tableFactor r+120)*(n+1)*(C.size+1)^2 := by ring⟩
    let next := GaussianLedgerStepTables.step C states hs letters hl A adj Y h.1
    have hn := GaussianLedgerStepTables.step_value_eq C states hs letters hl A adj Y h.1
    let child := runList C states hs letters hl A adj n next.observed.value.arithmetic.value
      (by simpa only [next,hn] using h.2.2.2)
    joinStep C states hs letters hl A adj n Y h next rfl child

theorem runList_spec {k r : ℕ} (C : ℕ)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (n : ℕ) (Y : GaussianRationalTable r)
    (h : CompactTailFixedLedger.runLedgerBound states hs letters hl A adj n Y C C) :
    Invariant k r C n (CompactTailFixedLedger.runList states hs letters hl A adj n Y)
      (runList C states hs letters hl A adj n Y h).val :=
  (runList C states hs letters hl A adj n Y h).property

theorem runList_fixedAdds {k r : ℕ} (C : ℕ)
    (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (n : ℕ) (Y : GaussianRationalTable r)
    (h : CompactTailFixedLedger.runLedgerBound states hs letters hl A adj n Y C C) :
    (runList C states hs letters hl A adj n Y h).val.fixedAdds = 8*n := by
  have he := congrArg FixedLedger.Observed.adds
    (runList C states hs letters hl A adj n Y h).property.1
  exact he.trans (CompactTailFixedLedger.runList_adds states hs letters hl A adj n Y)

end QuantumAlgorithmResearch.MultivarNorm.GaussianLedgerReturnRun
