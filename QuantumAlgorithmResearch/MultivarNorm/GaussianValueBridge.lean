module

public import QuantumAlgorithmResearch.MultivarNorm.GaussianValueRefinement
public import QuantumAlgorithmResearch.MultivarNorm.ReturnedLedgerDriver

/-! # Numerical projection of the paid indexed entry

Only output values are related. This is not equality of cost observations,
trace lengths, allocation or native running times.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.GaussianValueProgram
open Qatlib.Concepts.SdpDuality.StrongDuality

/-- The paid entry agrees with the numerical driver under its original height bounds. -/
theorem paid_value_eq (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    (ReturnedLedgerDriver.indexedListDriver k r D v A B hB hv hA).observed.value.observed.assembled.arithmetic.value =
      driver v A D := by
  exact (ReturnedLedgerDriver.indexedListDriver_spec k r D v A B hB hv hA).2.1.trans
    (driver_value v A D).symm

/-- Changing a valid cost budget cannot change the paid execution's numerical output. -/
theorem paid_budget_independent (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B₁ B₂ : ℕ) (h₁ : 2 ≤ B₁) (h₂ : 2 ≤ B₂)
    (hv₁ : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B₁)
    (hv₂ : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B₂)
    (hA₁ : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B₁)
    (hA₂ : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B₂) :
    (ReturnedLedgerDriver.indexedListDriver k r D v A B₁ h₁ hv₁ hA₁).observed.value.observed.assembled.arithmetic.value =
    (ReturnedLedgerDriver.indexedListDriver k r D v A B₂ h₂ hv₂ hA₂).observed.value.observed.assembled.arithmetic.value := by
  rw [paid_value_eq,paid_value_eq]

end QuantumAlgorithmResearch.MultivarNorm.GaussianValueProgram
