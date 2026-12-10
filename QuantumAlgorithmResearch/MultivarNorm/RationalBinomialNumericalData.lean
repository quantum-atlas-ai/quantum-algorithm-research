module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialDilationData

@[expose] public section

open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Fixed permutations and auxiliary-only numerical gate assembly -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

abbrev BinomialDilationBlocks := Fin 2 ⊕ (Fin 4 ⊕ Fin 2)

def binomialDilationIndex : QuadraticPort ⊕ QuadraticPort → BinomialDilationBlocks
  | .inl (.inl i) => if i=0 then .inl 0 else if i=1 then .inr (.inl 0) else .inr (.inr 0)
  | .inl (.inr _) => .inr (.inl 1)
  | .inr (.inl i) => if i=0 then .inl 1 else if i=1 then .inr (.inl 2) else .inr (.inr 1)
  | .inr (.inr _) => .inr (.inl 3)

def binomialDilationIndexInv : BinomialDilationBlocks → QuadraticPort ⊕ QuadraticPort
  | .inl i => if i=0 then .inl (.inl 0) else .inr (.inl 0)
  | .inr (.inl i) => if i=0 then .inl (.inl 1) else if i=1 then .inl (.inr ())
      else if i=2 then .inr (.inl 1) else .inr (.inr ())
  | .inr (.inr i) => if i=0 then .inl (.inl 2) else .inr (.inl 2)

def binomialDilationEquiv : (QuadraticPort ⊕ QuadraticPort) ≃ BinomialDilationBlocks where
  toFun := binomialDilationIndex
  invFun := binomialDilationIndexInv
  left_inv := by decide
  right_inv := by decide

noncomputable def binomialSmallDilation (t : ℝ) (d u : ℂ) :
    Matrix (QuadraticPort ⊕ QuadraticPort) (QuadraticPort ⊕ QuadraticPort) ℂ :=
  Qatlib.Foundations.PureStateMath.BornBridge.relabelGate binomialDilationEquiv.symm
    (Matrix.fromBlocks (binomialScalarDilation u) 0 0
      (Matrix.fromBlocks (binomialPairDilation t d) 0 0 (binomialScalarDilation 0)))

/-- Extend a small unitary as the identity on the orthogonal complement. -/
noncomputable def binomialFrameExtension {A B : Type} [_unusedFintypeA : Fintype A] [DecidableEq A]
    [Fintype B] (E : Matrix A B ℂ) (V : Matrix B B ℂ) : Matrix A A ℂ :=
  E * V * Eᴴ + (1-E*Eᴴ)

noncomputable def binomialWorkFrame : Matrix (PackingMemoryAux QuadraticAux (Fin 3)) QuadraticPort ℂ :=
  packingMemoryWork (Fin 3) quadraticFrame

noncomputable def binomialSavedFrame : Matrix (PackingMemoryAux QuadraticAux (Fin 3)) (Fin 3) ℂ :=
  packingMemorySaved (Fin 3) quadraticFrame

noncomputable def binomialDoubleFrame :
    Matrix QuadraticWorkspace (QuadraticPort ⊕ QuadraticPort) ℂ :=
  Matrix.fromBlocks binomialWorkFrame 0 0 binomialWorkFrame

/-- A fixed 64-dimensional gate; its formula never refers to the signal space. -/
noncomputable def binomialNumericalGate (t : ℝ) (d u : ℂ) :
    Matrix QuadraticWorkspace QuadraticWorkspace ℂ :=
  binomialFrameExtension binomialDoubleFrame (binomialSmallDilation t d u)

end QuantumAlgorithmResearch.MultivarNorm
