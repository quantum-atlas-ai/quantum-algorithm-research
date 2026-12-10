import QuantumAlgorithmResearch.MultivarNorm.CompactTailSharedIndices
open Qatlib.Concepts.SdpDuality.StrongDuality

/-! Independent value, complete-child-ledger and original-input cost consumers. -/
namespace Tests.MultivarNormCompactTailShared
open Matrix QuantumAlgorithmResearch.MultivarNorm
open QuantumAlgorithmResearch.MultivarNorm.CompactTailShared

example : ∀ (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k),
    (driver v A D).value=compactTailTables v A D := by
  intro k r D v A
  exact driver_value v A D

example {k r : ℕ} (A adj : Vector (GaussianRationalTable r) k)
    (Y : GaussianRationalTable r) :
    let left := lefts A Y
    let terms := products left.value adj
    let next := letters terms.value
    (step A adj Y).value=next.value ∧
    (step A adj Y).work=left.work+terms.work+next.work ∧
    (step A adj Y).cells=left.cells+terms.cells+next.cells := ⟨rfl,rfl,rfl⟩

example {k r : ℕ} (A adj : Vector (GaussianRationalTable r) k)
    (n : ℕ) (Y : GaussianRationalTable r) :
    let next := step A adj Y
    let tails := run A adj n next.value
    let head := tailAdd Y tails.value[0]
    (run A adj (n+1) Y).value=tails.value.insertIdx 0 head.value ∧
    (run A adj (n+1) Y).work=next.work+tails.work+head.work ∧
    (run A adj (n+1) Y).cells=next.cells+tails.cells+head.cells := ⟨rfl,rfl,rfl⟩

example {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    let cv := conjugates v
    let adj := adjoints A
    let initial := outer v cv.value
    let tails := run A adj.value D initial.value
    (driver v A D).value=tails.value ∧
    (driver v A D).work=cv.work+adj.work+initial.work+tails.work ∧
    (driver v A D).cells=cv.cells+adj.cells+initial.cells+tails.cells := ⟨rfl,rfl,rfl⟩

/-- Literal expansion of both the original width exponent and all call counts. -/
example :
    ∀ (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ),
    2 ≤ B →
    (∀ i : Fin r, compactGaussianHeight v[i] ≤ B) →
    (∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) →
    let w := (3*(D+1)*(4*(r+k*r^2)+k+2*r+6)+1)*
      (86400*(k+1)*(r+1)^2)*B.size+1
    let G := 100000000000*(w+1)^4
    (indexedDriver v A D).value=compactTailTables v A D ∧
    (indexedDriver v A D).cells ≤ (indexedDriver v A D).work ∧
    (indexedDriver v A D).work ≤ (r+k*r^2+r^2)*G+
      D*(2*k*r^2*(r*(2*G+3)+1)+r^2*(k*(G+3)+1)+r^2*G) := by
  simpa only [compactTailRunTraceExponent,compactTailHeightExponent,
    compactTailStepTraceExponent,workCap,stepWorkCap,
    GaussianStructural.workCap,GaussianStructural.dotWorkCap,
    GaussianStructural.sumWorkCap] using indexedDriver_spec

example (k r D w : ℕ) :
    workCap k r D w=
      (r+(k+1)*r^2+D*r^2*(4*k*r+k+1))*(100000000000*(w+1)^4)+
        D*r^2*(6*k*r+5*k+1) :=
  workCap_expanded k r D w

private def vOne : Vector GaussianRational 1 := #v[1]
private def aLarge : Vector (GaussianRationalTable 1) 1 :=
  #v[gaussianRationalTable !![1000]]
private def yOne : GaussianRationalTable 1 :=
  (outer vOne (conjugates vOne).value).value

/-- Zero depth still pays all initialization stages. -/
example : (driver vOne aLarge 0).value=#v[gaussianRationalTable 0] ∧
    0 < (driver vOne aLarge 0).work := by
  constructor
  · rw [driver_value]
    decide +kernel
  · decide +kernel

example : 0 < (conjugates vOne).work ∧ 0 < (adjoints aLarge).work ∧
    0 < (outer vOne (conjugates vOne).value).work := by decide +kernel

/-- The last generated level is absent from the returned tails. -/
example : (driver vOne aLarge 1).value=
    #v[gaussianRationalTable !![1],gaussianRationalTable 0] := by
  rw [driver_value]
  decide +kernel

example : (lefts aLarge yOne).value[0][0][0]=1000 ∧
    (step aLarge (adjoints aLarge).value yOne).value[0][0]=1000000 ∧
    0 < (step aLarge (adjoints aLarge).value yOne).work := by decide +kernel

private def noTerms : Vector (GaussianRationalTable 1) 0 := #v[]

example : (letters noTerms).value=gaussianRationalTable 0 ∧
    (letters noTerms).work=1 ∧ (letters noTerms).cells=0 := by decide +kernel

example : (driver vOne noTerms 1).value=
    #v[gaussianRationalTable !![1],gaussianRationalTable 0] := by
  rw [driver_value]
  decide +kernel

/-- This zero refers to the arithmetic ledger, including arbitrary empty inputs. -/
example (k D : ℕ) (v : Vector GaussianRational 0)
    (A : Vector (GaussianRationalTable 0) k) :
    (driver v A D).work=0 ∧ (driver v A D).cells=0 :=
  driver_zero_dimension k D v A

private def qi : GaussianRational := ⟨0,1⟩
private def vComplex : Vector GaussianRational 2 := #v[1,qi]
private def aShear : Vector (GaussianRationalTable 2) 1 :=
  #v[gaussianRationalTable !![1,qi;0,1]]
private def yComplex : GaussianRationalTable 2 := compactTailOuterTable vComplex

/-- Distinct cancellations occur in both executed products, with a true adjoint. -/
example : (conjugates vComplex).value[1] = -qi ∧
    (adjoints aShear).value[0][1][0] = -qi ∧
    (lefts aShear yComplex).value[0][0][0]=0 ∧
    (products (lefts aShear yComplex).value (adjoints aShear).value).value[0][1][0]=0 := by
  decide +kernel

example : (driver vComplex aShear 2).value=
    #v[gaussianRationalTable !![1,-qi;qi,2],
       gaussianRationalTable !![0,0;0,1],gaussianRationalTable 0] := by
  rw [driver_value]
  decide +kernel

#print axioms GaussianStructural.tabulate_bound
#print axioms compact_tail_run_level_head
#print axioms driver_value
#print axioms driver_bound
#print axioms driver_spec

/-- Hoisting preserves the entire arithmetic record, without height assumptions. -/
example {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    indexedDriver v A D=driver v A D := indexedDriver_eq v A D

example {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    let states := List.finRange r
    let letters := List.finRange k
    let cv := conjugates v
    let adj := adjoints A
    let initial := outer v cv.value
    let tails := runWithIndices A adj.value states letters D initial.value
    (indexedDriver v A D).value=tails.value ∧
    (indexedDriver v A D).work=cv.work+adj.work+initial.work+tails.work ∧
    (indexedDriver v A D).cells=cv.cells+adj.cells+initial.cells+tails.cells :=
  ⟨rfl,rfl,rfl⟩

example (k D : ℕ) (v : Vector GaussianRational 0)
    (A : Vector (GaussianRationalTable 0) k) :
    (indexedDriver v A D).work=0 ∧ (indexedDriver v A D).cells=0 := by
  simpa only [indexedDriver_eq] using driver_zero_dimension k D v A

#print axioms runWithIndices_finRange_eq
#print axioms indexedDriver_eq
#print axioms indexedDriver_spec

end Tests.MultivarNormCompactTailShared
