module

public import QuantumAlgorithmResearch.MultivarNorm.TailGradeData
public import Qatlib.Papers.PolyTransform26.ResidualCert.TransferExtractionData
/-! # Fixed-size semantic Grams of a residual response

These matrix functions specify the exact values. The stored rational program
is defined separately; semantic recursion alone is not a runtime bound.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
variable {J R : Type} [Fintype J] [Fintype R]

noncomputable def compactLevelGram (a0 : R → ℂ) (Ares : J → Matrix R R ℂ) : ℕ → Matrix R R ℂ
  | 0 => fun s t => a0 s*star (a0 t)
  | n+1 =>
    let Y := compactLevelGram a0 Ares n
    ∑ j, Ares j*Y*(Ares j)ᴴ

noncomputable def compactTailGram (a0 : R → ℂ) (Ares : J → Matrix R R ℂ) (D s : ℕ) : Matrix R R ℂ :=
  ∑ t ∈ Finset.Ico s D, compactLevelGram a0 Ares t

end QuantumAlgorithmResearch.MultivarNorm
