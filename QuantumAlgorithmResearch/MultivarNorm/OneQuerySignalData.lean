module

public import QuantumAlgorithmResearch.MultivarNorm.OneQueryData
public import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
public import Mathlib.Logic.Equiv.Prod
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Foundations.PureStateMath.BornBridge

/-! # Auxiliary-only gates and arbitrary operator-valued raw queries

The numerical gates are tensored with the signal identity. The raw query on
X × S is arbitrary; it is not restricted to a scalar matrix tensor identity.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Kronecker

variable {X S R : Type} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]

/-- Put a signal-space raw query on both memory copies, without controlling it. -/
noncomputable def oneQuerySignalRaw (U : Matrix (X × S) (X × S) ℂ) :
    Matrix ((X ⊕ X) × S) ((X ⊕ X) × S) ℂ :=
  relabelGate (Equiv.sumProdDistrib X X S).symm (oneQueryCopy U)

/-- A known numerical frame, with the full signal register left untouched. -/
noncomputable def oneQuerySignalFrame (J : Matrix X R ℂ) :
    Matrix ((X ⊕ X) × S) (R × S) ℂ :=
  oneQueryClean J ⊗ₖ (1 : Matrix S S ℂ)

/-- Every fixed instruction is explicitly auxiliary tensor signal identity. -/
noncomputable def oneQuerySignalWord (D P : Matrix (X ⊕ X) (X ⊕ X) ℂ) :
    List (AdjointStep ((X ⊕ X) × S)) :=
  [.gate (D ⊗ₖ (1 : Matrix S S ℂ)), .forward, .gate (P ⊗ₖ (1 : Matrix S S ℂ))]

end QuantumAlgorithmResearch.MultivarNorm
