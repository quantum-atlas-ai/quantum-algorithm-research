module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialGradeData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialNumericalData

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA

/-! # Auxiliary-only feedback gates with explicit coordinate projectors -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- The basis-independent swap polynomial in the grade projector. -/
noncomputable def binomialMaskSwap {Aux : Type} [_unusedFintypeAux : Fintype Aux] [DecidableEq Aux]
    (Jst Jsave : Matrix Aux (Fin 3) ℂ) (Q : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix Aux Aux ℂ :=
  1 - Jst*Q*Jstᴴ - Jsave*Q*Jsaveᴴ + Jst*Q*Jsaveᴴ + Jsave*Q*Jstᴴ

/-- These matrices have no signal dimension or unknown oracle argument. -/
noncomputable def binomialGradeGate (t : ℝ) (u : ℂ) (s : Fin 2) :
    Matrix QuadraticWorkspace QuadraticWorkspace ℂ :=
  binomialMaskSwap (oneQueryClean (packingStateFrame binomialWorkFrame))
    (oneQueryClean binomialSavedFrame) (binomialGradeProjector t u s)

/-- One grade step, with the same numerical gate tensored with signal identity. -/
noncomputable def binomialCoordinateStep {S : Type} [_unusedFintypeS : Fintype S] [DecidableEq S]
    (t : ℝ) (u : ℂ) (s : Fin 2) : List (AdjointStep (QuadraticWorkspace × S)) :=
  let G := Matrix.kronecker (binomialGradeGate t u s) (1 : Matrix S S ℂ)
  [.gate G, .forward, .gate G, .backward, .gate G]

/-- The complete emitted word uses no orthonormal-basis or grade-rank choice.
Zero grades keep their identity instructions, preserving the original ledger. -/
noncomputable def binomialCoordinateWord {S : Type} [Fintype S] [DecidableEq S]
    (t : ℝ) (u : ℂ) (D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ) :
    List (AdjointStep (QuadraticWorkspace × S)) :=
  feedbackExpandWord (oneQuerySignalWord D P)
    (binomialCoordinateStep t u 1 ++ binomialCoordinateStep t u 0 ++ [.forward])

end QuantumAlgorithmResearch.MultivarNorm
