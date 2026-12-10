import QuantumAlgorithmResearch.MultivarNorm.FixedLedgerObservedBounds
import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Tabulate
import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Traversal
open Qatlib.Concepts.SdpDuality.StrongDuality

namespace Tests.MultivarNormFixedLedger
open QuantumAlgorithmResearch.MultivarNorm
open GaussianTraversal GaussianIndexGeneration CompactTailFixedLedger

example (a b c : ℕ) :
    FixedLedger.merge3 a b c =
      let ab := FixedLedger.add a b
      let abc := FixedLedger.add ab.value c
      ⟨abc.value,ab.adds+abc.adds⟩ := rfl

example (a b c d : ℕ) :
    FixedLedger.merge4 a b c d =
      let ab := FixedLedger.add a b
      let abc := FixedLedger.add ab.value c
      let abcd := FixedLedger.add abc.value d
      ⟨abcd.value,ab.adds+abc.adds+abcd.adds⟩ := rfl

example : FixedLedger.add 0 0 = ⟨0,1⟩ := rfl
example : FixedLedger.add 7 7 = ⟨14,1⟩ ∧ (7 : ℕ).size = 3 ∧ (14 : ℕ).size = 4 :=
  ⟨rfl,rfl,rfl⟩

example : FixedLedger.merge3 2 7 11 = ⟨20,2⟩ ∧
    FixedLedger.merge3 13 3 5 = ⟨21,2⟩ ∧ (13+3 : ℕ).size = 5 :=
  ⟨rfl,rfl,rfl⟩

example : FixedLedger.merge4 2 7 11 13 = ⟨33,3⟩ ∧
    FixedLedger.merge4 13 3 5 1 = ⟨22,3⟩ := ⟨rfl,rfl⟩

/-- Artificial records intentionally need no cells ≤ work hypothesis. -/
private def nextFixture : FixedLedger.Observed (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed ℕ) :=
  ⟨⟨⟨99,2,13⟩,fun _ => 3⟩,3⟩

private def childFixture : FixedLedger.Observed (CompactTailObserved.SpineObserved ℕ 0) :=
  ⟨⟨⟨⟨⟨41,[],rfl⟩,7,3⟩,1,0⟩,fun _ => 5⟩,5⟩

private def headFixture : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed ℕ :=
  ⟨⟨17,11,5⟩,fun _ => 11⟩

/-- New fixed adds inherit 3+5, while old traversal fields inherit 3+5+11. -/
example : join nextFixture childFixture headFixture =
    ⟨⟨⟨⟨⟨17,[41],rfl⟩,20,21⟩,2,1⟩,fun _ => 19⟩,12⟩ := rfl

example {α : Type} {n : ℕ} (next : FixedLedger.Observed (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α))
    (child : FixedLedger.Observed (CompactTailObserved.SpineObserved α n))
    (head : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Observed α) :
    (join next child head).value.spine.arithmetic.work =
      next.value.arithmetic.work+child.value.spine.arithmetic.work+head.arithmetic.work ∧
    (join next child head).value.spine.arithmetic.cells =
      next.value.arithmetic.cells+child.value.spine.arithmetic.cells+head.arithmetic.cells ∧
    (join next child head).adds = next.adds+child.adds+4 := by
  exact ⟨rfl,rfl,join_adds next child head⟩

example {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    indexedListDriver v A D =
      let states := generate r
      let letters := generate k
      let core := listDriverUsing states.value (generate_value r)
        letters.value (generate_value k) v A D
      ⟨⟨core.value,states.checks+letters.checks,states.cons+letters.cons,
        states.tailCalls+letters.tailCalls⟩,core.adds⟩ := rfl

example {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    (indexedListDriver v A D).value = CompactTailObserved.indexedListDriver v A D ∧
    (indexedListDriver v A D).adds = 8*D+6 :=
  ⟨indexedListDriver_value_eq v A D,indexedListDriver_adds v A D⟩

example (C a b c d : ℕ) (h : a+b+c+d ≤ C) :
    let ab := FixedLedger.add a b
    let abc := FixedLedger.add ab.value c
    let abcd := FixedLedger.add abc.value d
    (a ≤ C ∧ a.size ≤ C.size) ∧ (b ≤ C ∧ b.size ≤ C.size) ∧
    (c ≤ C ∧ c.size ≤ C.size) ∧ (d ≤ C ∧ d.size ≤ C.size) ∧
    (ab.value ≤ C ∧ ab.value.size ≤ C.size) ∧
    (abc.value ≤ C ∧ abc.value.size ≤ C.size) ∧
    (abcd.value ≤ C ∧ abcd.value.size ≤ C.size) :=
  CompactTailObserved.merge4Bound_of_total h

example {k r : ℕ} (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (n : ℕ) (Y : GaussianRationalTable r)
    (BW BC : ℕ) :
    runLedgerBound states hs letters hl A adj (n+1) Y BW BC =
      (let next := step states hs letters hl A adj Y
       let child := runList states hs letters hl A adj n next.value.arithmetic.value
       let head := CompactTailObserved.tailAdd states hs Y child.value.spine.arithmetic.value.head
       stepLedgerBound states hs letters hl A adj Y BW BC ∧
         FixedLedger.Merge3Bound BW next.value.arithmetic.work
           child.value.spine.arithmetic.work head.arithmetic.work ∧
         FixedLedger.Merge3Bound BC next.value.arithmetic.cells
           child.value.spine.arithmetic.cells head.arithmetic.cells ∧
         runLedgerBound states hs letters hl A adj n next.value.arithmetic.value BW BC) := rfl

example (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    let w := (3*(D+1)*(4*(r+k*r^2)+k+2*r+6)+1)*
      (86400*(k+1)*(r+1)^2)*B.size+1
    let G := 100000000000*(w+1)^4
    let C := (r+k*r^2+r^2)*G+
      D*(2*k*r^2*(r*(2*G+3)+1)+r^2*(k*(G+3)+1)+r^2*G)
    let out := indexedListDriver v A D
    out.value = CompactTailObserved.indexedListDriver v A D ∧
    out.value.observed.assembled.arithmetic.value = compactTailTables v A D ∧
    out.value.observed.assembled.arithmetic.cells ≤ out.value.observed.assembled.arithmetic.work ∧
    out.value.observed.assembled.arithmetic.work ≤ C ∧ out.adds = 8*D+6 ∧
    driverLedgerBound (generate r).value (generate_value r)
      (generate k).value (generate_value k) v A D C C := by
  simpa only [compactTailRunTraceExponent,compactTailHeightExponent,
    compactTailStepTraceExponent,CompactTailShared.workCap,CompactTailShared.stepWorkCap,
    GaussianStructural.workCap,GaussianStructural.dotWorkCap,GaussianStructural.sumWorkCap]
    using indexedListDriver_spec k r D v A B hB hv hA

example (k D : ℕ) (v : Vector GaussianRational 0)
    (A : Vector (GaussianRationalTable 0) k) :
    (indexedListDriver v A D).value.observed.assembled.arithmetic.work = 0 ∧
    (indexedListDriver v A D).value.observed.assembled.arithmetic.cells = 0 ∧
    (indexedListDriver v A D).adds = 8*D+6 := by
  rw [indexedListDriver_value_eq,CompactTailObserved.indexedListDriver_observed_eq,
    CompactTailObserved.listDriver_arithmetic_eq,CompactTailShared.indexedDriver_eq]
  exact ⟨(CompactTailShared.driver_zero_dimension k D v A).1,
    (CompactTailShared.driver_zero_dimension k D v A).2,indexedListDriver_adds v A D⟩

example (D : ℕ) (v : Vector GaussianRational 0)
    (A : Vector (GaussianRationalTable 0) 0) :
    let out := indexedListDriver v A D
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.eventTotal out.value.observed.counts+out.value.observed.assembled.assembly.events+
      out.value.indexEvents+out.adds = 36*D+32 := by
  dsimp only
  rw [indexedListDriver_selected_events]
  ring

private def emptyV : Vector GaussianRational 0 := #v[]
private def emptyA : Vector (GaussianRationalTable 0) 0 := #v[]

example : (indexedListDriver emptyV emptyA 0).adds = 6 ∧
    (indexedListDriver emptyV emptyA 2).adds = 22 := by
  exact ⟨indexedListDriver_adds _ _ _,indexedListDriver_adds _ _ _⟩

example : (indexedListDriver emptyV emptyA 2).value.observed.assembled.arithmetic.value =
    #v[(#v[] : GaussianRationalTable 0),#v[],#v[]] := by
  rw [indexedListDriver_value_eq,CompactTailObserved.indexedListDriver_observed_eq,
    CompactTailObserved.listDriver_arithmetic_eq,CompactTailShared.indexedDriver_eq,
    CompactTailShared.driver_value]
  decide +kernel

example : (indexedListDriver emptyV emptyA 2).value.observed.counts Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Event.ledgerAdd = 0 ∧
    (indexedListDriver emptyV emptyA 2).value.indexChecks = 2 := by
  rw [indexedListDriver_value_eq,CompactTailObserved.indexedListDriver_counts]
  exact ⟨rfl,(CompactTailObserved.indexedListDriver_indexCounts _ _ _).1⟩

#print axioms FixedLedger.merge3_spec
#print axioms indexedListDriver_value_eq
#print axioms indexedListDriver_adds
#print axioms runLedgerBound_iff
#print axioms indexedListDriver_spec

end Tests.MultivarNormFixedLedger
