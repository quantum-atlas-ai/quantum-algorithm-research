import QuantumAlgorithmResearch.MultivarNorm.GaussianValueBridge

/-! # Strict numerical-projection consumers -/
namespace Tests.MultivarNormGaussianValue
open Qatlib.Concepts.SdpDuality.StrongDuality QuantumAlgorithmResearch.MultivarNorm

/-- The numerical entry needs neither height promises nor observer arguments. -/
example {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    GaussianValueProgram.driver v A D = compactTailTables v A D := GaussianValueProgram.driver_value v A D

example (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    (ReturnedLedgerDriver.indexedListDriver k r D v A B hB hv hA).observed.value.observed.assembled.arithmetic.value =
      GaussianValueProgram.driver v A D := GaussianValueProgram.paid_value_eq k r D v A B hB hv hA

/-- The exact folds retain repeated positions and require no Nodup premise. -/
example {ι : Type} (x y : ι → GaussianRational) (is : List ι) :
    (GaussianStructural.dot x y is).value = GaussianValueProgram.dot x y is := GaussianValueProgram.dot_source x y is

example {ι : Type} (x : ι → GaussianRational) (is : List ι) :
    (GaussianStructural.sum x is).value = GaussianValueProgram.sum x is := GaussianValueProgram.sum_source x is

example : GaussianValueProgram.dot (fun _ : ℕ => (1 : GaussianRational)) (fun _ => 2) [0,0] = 4 := by
  decide +kernel

example : GaussianValueProgram.sum (fun _ : ℕ => (3 : GaussianRational)) [1,1,1] = 9 := by
  decide +kernel

example : GaussianValueProgram.collect [7,7,9] (#[5] : Array ℕ) = #[5,7,7,9] := by decide +kernel

private def v : Vector GaussianRational 1 := #v[1]
private def a : Vector (GaussianRationalTable 1) 1 := #v[#v[#v[2]]]

/-- Direct evaluation of the numerical implementation, not rewriting to a reference. -/
example : GaussianValueProgram.driver v a 2 =
    #v[(#v[#v[5]] : GaussianRationalTable 1),#v[#v[4]],#v[#v[0]]] := by
  decide +kernel

example : GaussianValueProgram.driver v a 0 = #v[(#v[#v[0]] : GaussianRationalTable 1)] := by
  decide +kernel

example : GaussianValueProgram.driver (#v[] : Vector GaussianRational 0)
    (#v[#v[],#v[]] : Vector (GaussianRationalTable 0) 2) 2 =
    #v[(#v[] : GaussianRationalTable 0),#v[],#v[]] := by decide +kernel

example : GaussianValueProgram.driver v (#v[] : Vector (GaussianRationalTable 1) 0) 2 =
    #v[(#v[#v[1]] : GaussianRationalTable 1),#v[#v[0]],#v[#v[0]]] := by decide +kernel

private def x : GaussianRational := ⟨1/2,1/3⟩
private def y : GaussianRational := ⟨-2/5,1/7⟩
example : GaussianValueProgram.mul x y = (⟨-26/105,-13/210⟩ : GaussianRational) ∧
    GaussianValueProgram.add x y = (⟨1/10,10/21⟩ : GaussianRational) ∧
    GaussianValueProgram.conj x = (⟨1/2,-1/3⟩ : GaussianRational) := by decide +kernel

private def im : GaussianRational := ⟨0,1⟩
private def complexV : Vector GaussianRational 2 := #v[1,im]
private def complexA : Vector (GaussianRationalTable 2) 1 := #v[#v[#v[1,im],#v[0,0]]]
example : GaussianValueProgram.driver complexV complexA 2 =
    #v[(#v[#v[1,-im],#v[im,1]] : GaussianRationalTable 2),#v[#v[0,0],#v[0,0]],
      #v[#v[0,0],#v[0,0]]] := by decide +kernel

example (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B₁ B₂ : ℕ) (h₁ : 2 ≤ B₁) (h₂ : 2 ≤ B₂)
    (hv₁ : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B₁)
    (hv₂ : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B₂)
    (hA₁ : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B₁)
    (hA₂ : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B₂) :
    (ReturnedLedgerDriver.indexedListDriver k r D v A B₁ h₁ hv₁ hA₁).observed.value.observed.assembled.arithmetic.value =
    (ReturnedLedgerDriver.indexedListDriver k r D v A B₂ h₂ hv₂ hA₂).observed.value.observed.assembled.arithmetic.value :=
  GaussianValueProgram.paid_budget_independent k r D v A B₁ B₂ h₁ h₂ hv₁ hv₂ hA₁ hA₂

/-- The concrete input meets both compared admissible budgets. -/
private theorem budgetHeight : ∀ i : Fin 1, compactGaussianHeight v[i] ≤ 2 := by
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  decide
private def budgetSmall := ReturnedLedgerDriver.indexedListDriver 0 1 1 v #v[] 2
  (by decide) budgetHeight (fun j => Fin.elim0 j)
private def budgetLarge := ReturnedLedgerDriver.indexedListDriver 0 1 1 v #v[] 4
  (by decide) (fun i => (budgetHeight i).trans (by decide)) (fun j => Fin.elim0 j)

/-- Valid budgets preserve values, not paid fees or physical resource-word lengths. -/
example : budgetSmall.work = 101757 ∧ budgetSmall.cells = 6877 ∧
    budgetLarge.work = 103565 ∧ budgetLarge.cells = 6989 ∧
    budgetSmall.words.workBits.length = 141 ∧ budgetLarge.words.workBits.length = 143 := by
  decide +kernel

example : budgetSmall.observed.value.observed.assembled.arithmetic.value =
    budgetLarge.observed.value.observed.assembled.arithmetic.value :=
  GaussianValueProgram.paid_budget_independent 0 1 1 v #v[] 2 4
    (by decide) (by decide) budgetHeight
    (fun i => (budgetHeight i).trans (by decide)) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)

#print axioms GaussianValueProgram.dot_source
#print axioms GaussianValueProgram.run_source
#print axioms GaussianValueProgram.driver_value
#print axioms GaussianValueProgram.paid_value_eq
#print axioms GaussianValueProgram.paid_budget_independent

end Tests.MultivarNormGaussianValue
