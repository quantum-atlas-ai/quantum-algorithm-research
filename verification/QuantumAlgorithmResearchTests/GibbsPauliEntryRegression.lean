import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPauliSingleMismatchCoordinates
import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPauliEntryCoefficients
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliCoordinates
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly


/-! Strict source consumers for the one-mismatch entry and coordinate bridges.

The identities retain the original source normalization, real energy table,
physical site flips, and complete population diagonals. In particular, the
diagonal test retains escape terms in both principal population blocks.
-/

open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

namespace GibbsPauliEntryRegression

/-- The actual coordinate image covers the complete oriented fine sector. -/
example (n : ℕ) (j : Fin n) (a : Fin 2)
    (p : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    fullPauliSector n p =
        (fun i => if i = j then some (a.val : ZMod 2) else none) ↔
      ∃ x : FullPauliZeroFiber n j,
        (if a = 0 then (x.val, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val)
          else (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val, x.val)) = p :=
  fullPauliSingleMismatchCoord_range_iff n j a p

/-- The actual population compression has both X/Y contributions; the
formula does not assume a separate adjacency matrix or distinct energies. -/
example (n : ℕ) (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (x y : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hxy : x ≠ y) :
    (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))
        (x, x) (y, y) =
      (-(Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam y - lam x) (lam y - lam x) *
        (∑ i : Fin n, if x = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i y then 2 else 0)) : ℝ) :=
  fullDiagonalPauli_population_offdiag n lam β x y hxy

/-- The physical half in the source is preserved: one mismatch supplies
exactly `2 C`, while the population diagonals keep every escape term. -/
example (n : ℕ) (j : Fin n) (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (x : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))
        (x, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x) (x, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x) =
      ((Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) (x, x) (x, x) +
        (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x)) / 2 +
        (2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℝ) :=
  fullDiagonalPauli_siteFlip_diag n j lam β x

/-- Opposite orientations never couple in the actual full matrix, even
with an arbitrary multiplier kernel. The sector distinction is proved
from the physical zero-bit coordinates rather than supplied by the caller. -/
example (n : ℕ) (j : Fin n) (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ)
    (β : ℝ) (kern : ℝ → ℝ) (x y : FullPauliZeroFiber n j) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
      (x.val, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y.val, y.val) = 0 := by
  have hp : fullPauliSector n (x.val, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val) =
      fullPauliSingleMismatchSector n j 0 :=
    fullPauliSector_singleMismatchCoord n j 0 x
  have hq : fullPauliSector n (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y.val, y.val) =
      fullPauliSingleMismatchSector n j 1 :=
    fullPauliSector_singleMismatchCoord n j 1 y
  apply fullDiagonalPauli_off_sector n lam β kern
  rw [hp, hq]
  intro he
  have hbit := congrFun he j
  simp [fullPauliSingleMismatchSector] at hbit

end GibbsPauliEntryRegression
