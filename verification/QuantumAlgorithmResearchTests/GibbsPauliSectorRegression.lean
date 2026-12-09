import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPauliSectors
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.PauliCommutantFin
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliCoordinates
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly


/-! Strict consumers for the actual Pauli coordinates and fine sectors.
These statements retain the original complex Y phase, the literal complete
source sum and arbitrary complex input vectors. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

namespace GibbsPauliSectorRegression

private noncomputable def zeroWord (n : ℕ) : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
  Qatlib.Concepts.GibbsSource.FormAlgebra.regIndexEquiv (Fin n) (fun _ => 0)

/-- The actual register enumeration fixes the signs: Y sends the zero bit
to +i times the flipped bit, and its reverse entry is -i. -/
example (n : ℕ) (i : Fin n) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX n i (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i (zeroWord n)) (zeroWord n) = 1 ∧
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY n i (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i (zeroWord n)) (zeroWord n) = Complex.I ∧
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY n i (zeroWord n) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i (zeroWord n)) = -Complex.I ∧
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i (zeroWord n) (zeroWord n) = 1 ∧
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i (zeroWord n))
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i (zeroWord n)) = -1 := by
  have hx : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i (zeroWord n) = 0 := by
    simp [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit, zeroWord]
  simp [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX_apply, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY_apply, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_apply,
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit_flip_self, hx, phaseOfBit]

/-- Literal W/2 assembly, summed over every transition pair and the actual
3n proposals, has zero entries between different fine sectors. -/
example (n : ℕ) (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (kern : ℝ → ℝ) (p q : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hpq : fullPauliSector n p ≠ fullPauliSector n q) :
    (∑ P : Qatlib.Concepts.GibbsSource.SourceForms.FullPauliLabel n,
      ∑ a : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      ∑ b : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      (((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam a.1 - lam a.2) (lam b.1 - lam b.2) *
          kern ((lam a.1 - lam a.2) - (lam b.1 - lam b.2))) / 2 : ℝ) : ℂ) •
        ((Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P) a)ᴴ *
          Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P) b)) p q = 0 := by
  change Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) p q = 0
  exact fullDiagonalPauli_off_sector n lam β kern p q hpq

/-- Every complex vector supported in a fine sector stays there under an
arbitrary real multiplier kernel; no symmetry of that kernel is assumed. -/
example (n : ℕ) (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (kern : ℝ → ℝ) (s : Fin n → Option (ZMod 2))
    (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ)
    (hz : ∀ q, fullPauliSector n q ≠ s → z q = 0) :
    ∀ p, fullPauliSector n p ≠ s →
      (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) *ᵥ z) p = 0 :=
  fullDiagonalPauli_sector_mulVec n lam β kern s z hz

/-- Support on the all-matched label is exactly support on the true
diagonal matrix-unit coordinates, rather than only an abstract sector name. -/
example (n : ℕ) (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ) :
    (∀ p, fullPauliSector n p ≠ (fun _ => none) → z p = 0) ↔
      ∀ i j, i ≠ j → z (i, j) = 0 := by
  constructor
  · intro h i j hij
    apply h (i, j)
    intro hs
    exact hij ((fullPauliSector_population_iff n (i, j)).mp hs)
  · intro h p hp
    apply h p.1 p.2
    intro he
    exact hp ((fullPauliSector_population_iff n p).mpr he)

/-- Opposite orientations of one mismatch are different fine sectors.
Their direct matrix entry vanishes because the actual X/Y phases cancel. -/
example (n : ℕ) (i : Fin n) (x : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ) (kern : ℝ → ℝ) :
    fullPauliSector n (x, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x) ≠
      fullPauliSector n (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x, x) ∧
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
      (x, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x, x) = 0 := by
  have hs : fullPauliSector n (x, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x) ≠
      fullPauliSector n (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x, x) := by
    intro he
    have hi := congrFun he i
    rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i x) with h0 | h1
    · simp [fullPauliSector, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit_flip_self, h0] at hi
    · simp [fullPauliSector, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit_flip_self, h1] at hi
  exact ⟨hs, fullDiagonalPauli_off_sector n lam β kern _ _ hs⟩

/-- The empty register has a single population coordinate and no Pauli
proposal. Its full source matrix is zero; no positive gap is asserted. -/
example (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0) → ℝ) (β : ℝ) (kern : ℝ → ℝ)
    (p : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0)) :
    p.1 = p.2 ∧ fullPauliSector 0 p = (fun _ => none) ∧
      Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 0) = 0 := by
  have hs : fullPauliSector 0 p = (fun _ => none) := by
    funext i
    exact Fin.elim0 i
  refine ⟨(fullPauliSector_population_iff 0 p).mp hs, hs, ?_⟩
  simp [Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix, Fintype.sum_prod_type]

end GibbsPauliSectorRegression
