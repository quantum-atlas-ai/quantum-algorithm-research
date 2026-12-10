import QuantumAlgorithmResearch.MultivarNorm.CompactTailLedgerBounds
import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data
import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Tabulate
import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Traversal
open Qatlib.Concepts.SdpDuality.StrongDuality

namespace Tests.MultivarNormIndexLedger
open QuantumAlgorithmResearch.MultivarNorm
open GaussianTraversal GaussianIndexGeneration CompactTailObserved

example (n : ℕ) (h : 0 ≤ n) (acc : List (Fin n)) (c s t : ℕ) :
    loop n 0 h acc c s t = ⟨acc,c+1,s,t⟩ := rfl

example (n i : ℕ) (h : i+1 ≤ n) (acc : List (Fin n)) (c s t : ℕ) :
    loop n (i+1) h acc c s t =
      loop n i (Nat.le_of_lt h) (⟨i,h⟩::acc) (c+1) (s+1) (t+1) := rfl

example : ∀ n : ℕ, (generate n).value = List.finRange n ∧
    (generate n).checks = n+1 ∧ (generate n).cons = n ∧
    (generate n).tailCalls = n := by
  intro n
  rw [generate_spec]
  exact ⟨rfl,rfl,rfl,rfl⟩

example : generate 0 = (⟨[],1,0,0⟩ : IndexRun 0) := rfl

example : generate 7 = (⟨[0,1,2,3,4,5,6],8,7,7⟩ : IndexRun 7) ∧
    (generate 7).checks.size = 4 ∧ (7 : ℕ).size = 3 := by
  exact ⟨rfl,rfl,rfl⟩

example : loop 4 2 (by omega) [3,2] 5 7 11 =
    (⟨[0,1,3,2],8,9,13⟩ : IndexRun 4) := rfl

/-- Bind the generated lists before applying any canonical-list theorem. -/
example {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    indexedListDriver v A D =
      let states := generate r
      let letters := generate k
      let core := listDriverUsing states.value (generate_value r)
        letters.value (generate_value k) v A D
      ⟨core,states.checks+letters.checks,states.cons+letters.cons,
        states.tailCalls+letters.tailCalls⟩ := rfl

example {k r : ℕ} (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    listDriverUsing states hs letters hl v A D =
      let cv := conjugates states hs v
      let adj := adjoints states hs letters hl A
      let initial := outer states hs v cv.arithmetic.value
      let tails := runList states hs letters hl A adj.arithmetic.value D initial.arithmetic.value
      let out := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.finish tails.spine.arithmetic.value
      ⟨⟨⟨out.value,cv.arithmetic.work+adj.arithmetic.work+initial.arithmetic.work+
          tails.spine.arithmetic.work,
        cv.arithmetic.cells+adj.arithmetic.cells+initial.arithmetic.cells+
          tails.spine.arithmetic.cells⟩,
        ⟨tails.spine.packets,tails.spine.cons+1,out.calls,out.pushes,1,D+1⟩⟩,
        cv.counts+adj.counts+initial.counts+tails.counts⟩ := rfl

example {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    (indexedListDriver v A D).observed.assembled = CompactTailShared.listDriver v A D :=
  indexedListDriver_assembled_eq v A D

example (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    let w := (3*(D+1)*(4*(r+k*r^2)+k+2*r+6)+1)*
      (86400*(k+1)*(r+1)^2)*B.size+1
    let G := 100000000000*(w+1)^4
    let C := (r+k*r^2+r^2)*G+
      D*(2*k*r^2*(r*(2*G+3)+1)+r^2*(k*(G+3)+1)+r^2*G)
    driverLedgerBound (generate r).value (generate_value r)
      (generate k).value (generate_value k) v A D C C := by
  simpa only [compactTailRunTraceExponent,compactTailHeightExponent,
    compactTailStepTraceExponent,CompactTailShared.workCap,CompactTailShared.stepWorkCap,
    GaussianStructural.workCap,GaussianStructural.dotWorkCap,GaussianStructural.sumWorkCap]
    using indexedListDriver_ledgerBound k r D v A B hB hv hA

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
    out.observed.assembled.arithmetic.value = compactTailTables v A D ∧
    out.observed.assembled.arithmetic.cells ≤ out.observed.assembled.arithmetic.work ∧
    out.observed.assembled.arithmetic.work ≤ C ∧
    out.observed.assembled.assembly = ⟨D+1,D+1,D+2,D+1,1,D+1⟩ ∧
    (∀ e : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Event, out.observed.counts e = (2*D+1)*Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost k e+
      (1+(2*D+1)*(k+1)*(r+1))*Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.localCost r e) ∧
    out.indexChecks = r+k+2 ∧ out.indexCons = r+k ∧ out.indexTailCalls = r+k := by
  simpa only [compactTailRunTraceExponent,compactTailHeightExponent,
    compactTailStepTraceExponent,CompactTailShared.workCap,CompactTailShared.stepWorkCap,
    GaussianStructural.workCap,GaussianStructural.dotWorkCap,GaussianStructural.sumWorkCap]
    using indexedListDriver_spec k r D v A B hB hv hA

example (B a b c d : ℕ) (h : a+b+c+d ≤ B) :
    (a ≤ B ∧ a.size ≤ B.size) ∧ (b ≤ B ∧ b.size ≤ B.size) ∧
    (c ≤ B ∧ c.size ≤ B.size) ∧ (d ≤ B ∧ d.size ≤ B.size) ∧
    (a+b ≤ B ∧ (a+b).size ≤ B.size) ∧
    (a+b+c ≤ B ∧ (a+b+c).size ≤ B.size) ∧
    (a+b+c+d ≤ B ∧ (a+b+c+d).size ≤ B.size) :=
  merge4Bound_of_total h

example {k r : ℕ} (states : List (Fin r)) (hs : states = List.finRange r)
    (letters : List (Fin k)) (hl : letters = List.finRange k)
    (A adj : Vector (GaussianRationalTable r) k) (n : ℕ) (Y : GaussianRationalTable r)
    (BW BC : ℕ) :
    runLedgerBound states hs letters hl A adj (n+1) Y BW BC =
      (let next := step states hs letters hl A adj Y
       let child := runList states hs letters hl A adj n next.arithmetic.value
       let head := tailAdd states hs Y child.spine.arithmetic.value.head
       stepLedgerBound states hs letters hl A adj Y BW BC ∧
         Merge3Bound BW next.arithmetic.work child.spine.arithmetic.work head.arithmetic.work ∧
         Merge3Bound BC next.arithmetic.cells child.spine.arithmetic.cells head.arithmetic.cells ∧
         runLedgerBound states hs letters hl A adj n next.arithmetic.value BW BC) := rfl

example (k D : ℕ) (v : Vector GaussianRational 0)
    (A : Vector (GaussianRationalTable 0) k) :
    (indexedListDriver v A D).observed.assembled.arithmetic.work = 0 ∧
    (indexedListDriver v A D).observed.assembled.arithmetic.cells = 0 ∧
    (indexedListDriver v A D).indexChecks = k+2 ∧
    (indexedListDriver v A D).indexCons = k ∧
    (indexedListDriver v A D).indexTailCalls = k := by
  rw [indexedListDriver_observed_eq,listDriver_arithmetic_eq,CompactTailShared.indexedDriver_eq]
  refine ⟨(CompactTailShared.driver_zero_dimension k D v A).1,
    (CompactTailShared.driver_zero_dimension k D v A).2,?_⟩
  simpa only [Nat.zero_add] using indexedListDriver_indexCounts v A D

example (D : ℕ) (v : Vector GaussianRational 0)
    (A : Vector (GaussianRationalTable 0) 0) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.eventTotal (indexedListDriver v A D).observed.counts+
      (indexedListDriver v A D).observed.assembled.assembly.events+
      (indexedListDriver v A D).indexEvents = 28*D+26 := by
  rw [indexedListDriver_selected_events]
  ring

example (v : Vector GaussianRational 7) (A : Vector (GaussianRationalTable 7) 7) (D : ℕ) :
    (indexedListDriver v A D).indexChecks = 16 ∧
    (indexedListDriver v A D).indexChecks.size = 5 := by
  have h := (indexedListDriver_indexCounts v A D).1
  exact ⟨h,by rw [h]; rfl⟩

private def vComplex : Vector GaussianRational 2 := #v[1,⟨0,1⟩]
private def aComplex : Vector (GaussianRationalTable 2) 3 :=
  #v[gaussianRationalTable !![(1/2 : GaussianRational),0;0,0],
    gaussianRationalTable !![0,(⟨0,1⟩ : GaussianRational);0,0],
    gaussianRationalTable 0]

example :
    (indexedListDriver vComplex aComplex 0).indexChecks = 7 ∧
    (indexedListDriver vComplex aComplex 2).indexChecks = 7 ∧
    (indexedListDriver vComplex aComplex 2).indexCons = 5 ∧
    (indexedListDriver vComplex aComplex 2).indexTailCalls = 5 := by
  exact ⟨(indexedListDriver_indexCounts _ _ _).1,
    (indexedListDriver_indexCounts _ _ _).1,
    (indexedListDriver_indexCounts _ _ _).2.1,
    (indexedListDriver_indexCounts _ _ _).2.2⟩

example : (indexedListDriver vComplex aComplex 2).observed.assembled.arithmetic.value =
    #v[gaussianRationalTable !![(9/4 : GaussianRational),(⟨0,-1⟩ : GaussianRational);⟨0,1⟩,1],
      gaussianRationalTable !![(5/4 : GaussianRational),0;0,0],
      gaussianRationalTable 0] := by
  rw [indexedListDriver_observed_eq,listDriver_arithmetic_eq,
    CompactTailShared.indexedDriver_eq,CompactTailShared.driver_value]
  decide +kernel

#print axioms loop_spec
#print axioms generate_spec
#print axioms indexedListDriver_spec
#print axioms indexedListDriver_selected_events
#print axioms runLedgerBound_of_le
#print axioms indexedListDriver_ledgerBound

end Tests.MultivarNormIndexLedger
