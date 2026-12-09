module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPopulationFiberGap
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliCoordinates
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry
public import QuantumAlgorithmResearch.GibbsParentForm.FormAlgebra.PauliCommutantFin

@[expose] public section

/-! # Actual single-site population fibers in the fixed Pauli coordinates

The zero-bit fiber at a physical site, together with the actual site flip,
gives a bijection from two copies of that fiber to all computational states.
The population-fiber lower bound is then instantiated with this proved
bijection. No coordinate-equivalence or compression identity is supplied by
the consumer, and the original computational enumeration is retained.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

/-- The actual zero-bit coordinate fiber of a chosen physical site. -/
abbrev FullPauliZeroFiber (n : ℕ) (j : Fin n) :=
  {x : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) // Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n j x = 0}

noncomputable instance fullPauliZeroFiberFintype (n : ℕ) (j : Fin n) :
    Fintype (FullPauliZeroFiber n j) := Fintype.ofFinite _

theorem fullPauliBit_eq_one_of_ne_zero (n : ℕ) (j : Fin n)
    (x : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hx : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n j x ≠ 0) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n j x = 1 := by
  rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n j x) with h | h
  · exact (hx h).elim
  · exact h

noncomputable def fullPauliSiteFiberIndex (n : ℕ) (j : Fin n)
    (x : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) : Fin 2 :=
  if Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n j x = 0 then 0 else 1

noncomputable def fullPauliSiteFiberBase (n : ℕ) (j : Fin n)
    (x : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) : FullPauliZeroFiber n j := by
  by_cases hx : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n j x = 0
  · exact ⟨x, hx⟩
  · refine ⟨Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x, ?_⟩
    rw [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit_flip_self, fullPauliBit_eq_one_of_ne_zero n j x hx]
    decide

noncomputable def fullPauliSiteFiberCoord (n : ℕ) (j : Fin n)
    (p : Fin 2 × FullPauliZeroFiber n j) : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
  if p.1 = 0 then p.2.val else Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j p.2.val

/-- The concrete two-fiber equivalence is constructed from the actual bit
and site flip; no ordering of the other n-1 sites is chosen. -/
noncomputable def fullPauliSiteFiberEquiv (n : ℕ) (j : Fin n) :
    (Fin 2 × FullPauliZeroFiber n j) ≃ Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) where
  toFun := fullPauliSiteFiberCoord n j
  invFun := fun x => (fullPauliSiteFiberIndex n j x, fullPauliSiteFiberBase n j x)
  left_inv := by
    rintro ⟨a, x⟩
    fin_cases a
    · apply Prod.ext
      · simp [fullPauliSiteFiberCoord, fullPauliSiteFiberIndex, x.property]
      · apply Subtype.ext
        simp [fullPauliSiteFiberCoord, fullPauliSiteFiberBase, x.property]
    · apply Prod.ext
      · simp [fullPauliSiteFiberCoord, fullPauliSiteFiberIndex, x.property]
      · apply Subtype.ext
        simp [fullPauliSiteFiberCoord, fullPauliSiteFiberBase, x.property]
  right_inv := by
    intro x
    by_cases hx : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n j x = 0
    · simp [fullPauliSiteFiberCoord, fullPauliSiteFiberIndex, fullPauliSiteFiberBase, hx]
    · simp [fullPauliSiteFiberCoord, fullPauliSiteFiberIndex, fullPauliSiteFiberBase, hx]

@[simp] theorem fullPauliSiteFiberEquiv_zero (n : ℕ) (j : Fin n)
    (x : FullPauliZeroFiber n j) :
    fullPauliSiteFiberEquiv n j (0, x) = x.val := by
  simp [fullPauliSiteFiberEquiv, fullPauliSiteFiberCoord]

@[simp] theorem fullPauliSiteFiberEquiv_one (n : ℕ) (j : Fin n)
    (x : FullPauliZeroFiber n j) :
    fullPauliSiteFiberEquiv n j (1, x) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val := by
  simp [fullPauliSiteFiberEquiv, fullPauliSiteFiberCoord]

theorem fullPauliSiteFiberEquiv_bit (n : ℕ) (j : Fin n)
    (a : Fin 2) (x : FullPauliZeroFiber n j) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n j (fullPauliSiteFiberEquiv n j (a, x)) = (a.val : ZMod 2) := by
  fin_cases a <;> simp [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit_flip_self, x.property]

theorem fullPauliSiteFiberEquiv_bit_of_ne (n : ℕ) (j i : Fin n) (hij : i ≠ j)
    (a : Fin 2) (x : FullPauliZeroFiber n j) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i (fullPauliSiteFiberEquiv n j (a, x)) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i x.val := by
  fin_cases a <;> simp [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit_flip_of_ne n j i hij]

/-- The two actual principal population matrices retain the original
diagonals, including rates of escape across the selected site's fibers. -/
noncomputable def fullPauliPopulationFiberAverage (n : ℕ) (j : Fin n)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ) :
    Matrix (FullPauliZeroFiber n j) (FullPauliZeroFiber n j) ℂ :=
  ((1 / 2 : ℝ) : ℂ) •
    ((fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).submatrix
        (fun x : FullPauliZeroFiber n j => x.val) (fun x => x.val) +
      (fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).submatrix
        (fun x : FullPauliZeroFiber n j => Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val)
        (fun x => Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val))

theorem fullPauliPopulationFiberAverage_eq (n : ℕ) (j : Fin n)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ) :
    fullPauliPopulationFiberAverage n j lam β =
      fullPairFiberAverage ((fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).submatrix
        (fullPauliSiteFiberEquiv n j) (fullPauliSiteFiberEquiv n j)) := by
  ext x y
  simp [fullPauliPopulationFiberAverage, fullPairFiberAverage, Matrix.submatrix]

/-- The averaged principal matrices of the two actual bit fibers have
the proved lower bound delta_pop/2, for every physical site and energy table. -/
theorem fullPauliPopulationFiberAverage_gap_lowerBound (n : ℕ) (j : Fin n)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β) :
    (fullPauliPopulationFiberAverage n j lam β -
      ((fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) / 2 : ℝ) : ℂ) •
        (1 : Matrix (FullPauliZeroFiber n j) (FullPauliZeroFiber n j) ℂ)).PosSemidef := by
  rw [fullPauliPopulationFiberAverage_eq]
  exact fullPopulationFiberAverage_gap_lowerBound lam hβ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
    (fullPauliSiteFiberEquiv n j)

theorem fullPauliPopulationFiberAverage_gap_quadratic (n : ℕ) (j : Fin n)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β)
    (z : FullPauliZeroFiber n j → ℂ) :
    (fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) / 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z ≤
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullPauliPopulationFiberAverage n j lam β) z := by
  rw [fullPauliPopulationFiberAverage_eq]
  exact fullPopulationFiberAverage_gap_quadratic lam hβ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
    (fullPauliSiteFiberEquiv n j) z

end QuantumAlgorithmResearch.GibbsParentHamiltonian
