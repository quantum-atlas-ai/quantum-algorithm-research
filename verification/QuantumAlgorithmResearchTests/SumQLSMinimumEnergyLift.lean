module

import QuantumAlgorithmResearch.SumQLSMinimumEnergyLift.SumQLSPrecision
import QuantumAlgorithmResearch.SumQLSMinimumEnergyLift.SumQLSRowSpace
import QuantumAlgorithmResearch.SumQLSMinimumEnergyLift.SumQLSSat
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Matrix
open SumQLSRound2

/-- With two data coordinates and four lift coordinates, projecting a feasible
lift gives another feasible lift for the same right-hand side. -/
example (L : Matrix (Fin 2) (Fin 4) ℂ) (R : Matrix (Fin 2) (Fin 2) ℂ)
    (b : Matrix (Fin 2) (Fin 1) ℂ) (y : Matrix (Fin 4) (Fin 1) ℂ)
    (hR : (L * Lᴴ) * R = 1) (hy : L * y = b) :
    L * (rowProjection L R * y) = b := by
  rw [feasible_projects_to_exact L R b y hy]
  exact exact_lift L R b hR

/-- Setting the sole positive literal to false charges a full violation. -/
example (δ : ℝ) : δ + 1 ≤ satEigenvalue [[⟨0, true⟩]] (fun _ : Fin 1 => false) δ := by
  have hgap := satEigenvalue_nonwitness_gap [[⟨0, true⟩]] (fun _ : Fin 1 => false) δ
    ⟨[⟨0, true⟩], by simp, by decide⟩
  simpa using hgap

/-- With regularization parameter four, the discarded energy is at most the total mass. -/
example (eigenvalue mass : Fin 2 → ℝ) (he : ∀ i, 0 ≤ eigenvalue i)
    (hm : ∀ i, 0 ≤ mass i) :
    (∑ i, (eigenvalue i * (4 / (eigenvalue i + 4)) ^ 2) * mass i) ≤ ∑ i, mass i := by
  simpa only [show (4 : ℝ) / 4 = 1 by norm_num, one_mul] using
    regularized_tail_energy eigenvalue mass 4 he hm (by norm_num)

/-- The measured event uses the squared norm of the full lift and the same row projection. -/
theorem witnessReadoutContract {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (L : Matrix ι α ℂ) (R Q : Matrix ι ι ℂ) (M : Matrix α α ℂ)
    (y : Matrix α (Fin 1) ℂ) (p prepErr decodeErr : ℝ)
    (hR : Rᴴ = R) (hInv : R * (L * Lᴴ) = 1)
    (hleft : M * Lᴴ = Lᴴ * Q) (hright : Q * L = L * M) (hcomm : Q * R = R * Q)
    (hM : Mᴴ = M) (hMM : M * M = M)
    (unitMass : ∑ i, Complex.normSq (y i 0) = 1)
    (hprep : prepErr ≤ 1 / 64) (hdecode : decodeErr ≤ 1 / 64)
    (hactual : (∑ i, Complex.normSq ((M * y) i 0)) /
      (∑ i, Complex.normSq (y i 0)) - prepErr - decodeErr ≤ p) (hp : p ≤ 1) :
    let row := (Lᴴ * R * L) * y
    1 / 4 ≤ (∑ i, Complex.normSq (row i 0)) →
    (∑ i, Complex.normSq ((row - M * row) i 0)) ≤ (9 / 961) * ∑ i, Complex.normSq (row i 0) →
    2 / 3 < 1 - (1 - p) ^ 5 :=
  fun rowMass rejected =>
    witness_five_trials L R Q M y p prepErr decodeErr hR hInv hleft hright hcomm
      hM hMM unitMass rowMass rejected hprep hdecode hactual hp
