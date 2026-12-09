module

import QuantumAlgorithmResearch.GibbsParentHamiltonian.DimerKroneckerSpectrum
import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullDiagonalPauliSource
import QuantumAlgorithmResearch.GibbsParentHamiltonian.HarmonicClockStrictness

/-! Exercises exported definitions, theorems, and the transitive Pauli algebra interface. -/

open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Qatlib.Concepts.CodingDecoding.CssTesters
open QuantumAlgorithmResearch.GibbsParentForm.FormAlgebra
open scoped Kronecker

example {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    dimerKronSum A B = A ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ B :=
  rfl

example {n : ℕ} (energies : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) :
    fullDiagonalPauliHamiltonian energies = Matrix.diagonal (fun i => (energies i : ℂ)) :=
  rfl

example (b : ZMod 2) : phaseOfBit b ≠ 0 :=
  phaseOfBit_ne_zero b

example (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Fintype.card (ι → ZMod 2) = 2 ^ Fintype.card ι :=
  card_regIndexEquiv ι

example {β d : ℝ} (hb : β ≠ 0) (hd : d ≠ 0) :
    fullClockSymbol β d < 1 :=
  fullClockSymbol_lt_one_of_ne hb hd
