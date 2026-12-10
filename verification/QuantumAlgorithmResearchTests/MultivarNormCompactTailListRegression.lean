import QuantumAlgorithmResearch.MultivarNorm.CompactTailList
import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data
open Qatlib.Concepts.SdpDuality.StrongDuality

/-! Strict consumers bind actual children, order, old arithmetic and new events. -/
namespace Tests.MultivarNormCompactTailList
open Matrix QuantumAlgorithmResearch.MultivarNorm
open QuantumAlgorithmResearch.MultivarNorm.CompactTailShared

example {α : Type} (xs : List α) (acc : Array α) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.collect xs acc).value.toList = acc.toList ++ xs ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.collect xs acc).calls = xs.length+1 ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.collect xs acc).pushes = xs.length := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.collect_spec xs acc

example {α : Type} (x : α) (xs : List α) (acc : Array α) :
    let child := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.collect xs (acc.push x)
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.collect (x::xs) acc = ⟨child.value,child.calls+1,child.pushes+1⟩ := rfl

example {k r : ℕ} (A adj : Vector (GaussianRationalTable r) k)
    (states : List (Fin r)) (letters : List (Fin k))
    (n : ℕ) (Y : GaussianRationalTable r) :
    let next := stepWithIndices A adj states letters Y
    let child := runList A adj states letters n next.value
    let head := tailAdd Y child.arithmetic.value.head
    let q := runList A adj states letters (n+1) Y
    q.arithmetic.value.head = head.value ∧
    q.arithmetic.value.rest = child.arithmetic.value.head :: child.arithmetic.value.rest ∧
    q.arithmetic.work = next.work+child.arithmetic.work+head.work ∧
    q.arithmetic.cells = next.cells+child.arithmetic.cells+head.cells ∧
    q.packets = child.packets+1 ∧ q.cons = child.cons+1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

example {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    let states := List.finRange r
    let letters := List.finRange k
    let cv := conjugates v
    let adj := adjoints A
    let initial := outer v cv.value
    let tails := runList A adj.value states letters D initial.value
    let out := Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.finish tails.arithmetic.value
    (listDriver v A D).arithmetic.value = out.value ∧
    (listDriver v A D).arithmetic.work =
      cv.work+adj.work+initial.work+tails.arithmetic.work ∧
    (listDriver v A D).arithmetic.cells =
      cv.cells+adj.cells+initial.cells+tails.arithmetic.cells ∧
    (listDriver v A D).assembly =
      ⟨tails.packets,tails.cons+1,out.calls,out.pushes,1,D+1⟩ :=
  ⟨rfl,rfl,rfl,rfl⟩

example {α : Type} {n : ℕ} (p : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.TailPacket α n) :
    (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.finish p).value.toArray =
      (Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.collect (p.head::p.rest) (Array.emptyWithCapacity (n+1))).value := rfl

example {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    (listDriver v A D).arithmetic = indexedDriver v A D :=
  listDriver_arithmetic_eq v A D

/-- Original inputs simultaneously bound scalar work and fix assembly counts. -/
example :
    ∀ (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ),
    2 ≤ B →
    (∀ i : Fin r, compactGaussianHeight v[i] ≤ B) →
    (∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) →
    let w := (3*(D+1)*(4*(r+k*r^2)+k+2*r+6)+1)*
      (86400*(k+1)*(r+1)^2)*B.size+1
    let G := 100000000000*(w+1)^4
    (listDriver v A D).arithmetic.value = compactTailTables v A D ∧
    (listDriver v A D).arithmetic.cells ≤ (listDriver v A D).arithmetic.work ∧
    (listDriver v A D).arithmetic.work ≤ (r+k*r^2+r^2)*G+
      D*(2*k*r^2*(r*(2*G+3)+1)+r^2*(k*(G+3)+1)+r^2*G) ∧
    (listDriver v A D).assembly = ⟨D+1,D+1,D+2,D+1,1,D+1⟩ := by
  simpa only [compactTailRunTraceExponent,compactTailHeightExponent,
    compactTailStepTraceExponent,workCap,stepWorkCap,
    GaussianStructural.workCap,GaussianStructural.dotWorkCap,
    GaussianStructural.sumWorkCap] using listDriver_spec

example {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D p c t u a : ℕ) :
    (listDriver v A D).assembly.charge p c t u a =
      (D+1)*(p+c+u)+(D+2)*t+a := listDriver_charge v A D p c t u a

private def vOne : Vector GaussianRational 1 := #v[1]
private def aLarge : Vector (GaussianRationalTable 1) 1 :=
  #v[gaussianRationalTable !![1000]]
private def aTwo : Vector (GaussianRationalTable 1) 1 :=
  #v[gaussianRationalTable !![2]]
private def noTerms : Vector (GaussianRationalTable 1) 0 := #v[]

example : (listDriver vOne aLarge 0).arithmetic.value = #v[gaussianRationalTable 0] ∧
    0 < (listDriver vOne aLarge 0).arithmetic.work ∧
    (listDriver vOne aLarge 0).assembly.events = 6 := by
  rw [listDriver_arithmetic_eq,indexedDriver_eq,listDriver_events]
  constructor
  · rw [driver_value]
    decide +kernel
  · exact ⟨by decide +kernel,rfl⟩

example (k D : ℕ) (v : Vector GaussianRational 0)
    (A : Vector (GaussianRationalTable 0) k) :
    (listDriver v A D).arithmetic.work = 0 ∧
    (listDriver v A D).arithmetic.cells = 0 ∧
    (listDriver v A D).assembly.events = 4*D+6 ∧
    (listDriver v A D).assembly.pushes = D+1 := by
  rw [listDriver_arithmetic_eq,indexedDriver_eq,listDriver_events,listDriver_counts]
  exact ⟨(driver_zero_dimension k D v A).1,
    (driver_zero_dimension k D v A).2,rfl,rfl⟩

example : (listDriver vOne noTerms 2).arithmetic.value =
    #v[gaussianRationalTable !![1],gaussianRationalTable 0,gaussianRationalTable 0] ∧
    (letters noTerms).work = 1 := by
  rw [listDriver_arithmetic_eq,indexedDriver_eq,driver_value]
  decide +kernel

/-- Four distinct positions expose reversal, omissions and cutoff shifts. -/
example : (listDriver vOne aTwo 3).arithmetic.value =
    #v[gaussianRationalTable !![21],gaussianRationalTable !![20],
      gaussianRationalTable !![16],gaussianRationalTable 0] := by
  rw [listDriver_arithmetic_eq,indexedDriver_eq,driver_value]
  decide +kernel

private def qi : GaussianRational := ⟨0,1⟩
private def vComplex : Vector GaussianRational 2 := #v[1,qi]
private def aShear : Vector (GaussianRationalTable 2) 1 :=
  #v[gaussianRationalTable !![1,qi;0,1]]

example : (listDriver vComplex aShear 2).arithmetic.value =
    #v[gaussianRationalTable !![1,-qi;qi,2],
      gaussianRationalTable !![0,0;0,1],gaussianRationalTable 0] := by
  rw [listDriver_arithmetic_eq,indexedDriver_eq,driver_value]
  decide +kernel

#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.collect_spec
#print axioms Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.finish_spec
#print axioms runList_toVectorRun
#print axioms listDriver_arithmetic_eq
#print axioms listDriver_counts
#print axioms listDriver_spec

end Tests.MultivarNormCompactTailList
