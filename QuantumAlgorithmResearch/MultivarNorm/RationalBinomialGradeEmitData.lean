module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialGradeCircuitData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialComplexData
/-! # Executable rational emission of every binomial grade gate -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

/-- Original active and saved coordinate addresses in the 64-dimensional workspace. -/
def binomialActiveAddress (i : Fin 3) : QuadraticWorkspace :=
  .inl (.inl (), .inl (.inl i))
def binomialSavedAddress (i : Fin 3) : QuadraticWorkspace :=
  .inl (.inr i, .inl (.inr ()))

def binomialGradeEnabled (t : ℚ) (u : ℚ × ℚ) (s : Fin 2) : Bool :=
  decide (if s = 0 then t ≠ 0 else t ≠ 0 ∧ (u.1 ≠ 0 ∨ u.2 ≠ 0))

/-- A single transposition or identity, with no computed orthonormal basis. -/
def binomialGradePermutation (t : ℚ) (u : ℚ × ℚ) (s : Fin 2) :
    Equiv.Perm QuadraticWorkspace :=
  if binomialGradeEnabled t u s then
    let i : Fin 3 := if s = 0 then 1 else 0
    Equiv.swap (binomialActiveAddress i) (binomialSavedAddress i)
  else Equiv.refl _

/-- Entries are computed directly from rational zero tests and finite addresses. -/
def binomialGradeGateRat (t : ℚ) (u : ℚ × ℚ) (s : Fin 2) :
    Matrix QuadraticWorkspace QuadraticWorkspace ℚ :=
  fun r c => if r = binomialGradePermutation t u s c then 1 else 0

end QuantumAlgorithmResearch.MultivarNorm
