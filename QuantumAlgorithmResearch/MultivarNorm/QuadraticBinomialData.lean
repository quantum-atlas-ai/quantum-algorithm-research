module

public import QuantumAlgorithmResearch.MultivarNorm.ReenteredQuadraticData
public import QuantumAlgorithmResearch.MultivarNorm.QuadraticNormData
/-! # Target-to-certificate data for a constant plus ordered xy

Square roots and complex phases are ideal numerical data. These definitions
do not claim a finite-bit gate compiler or executable rational coefficients.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

noncomputable def quadraticBinomialScale (d z : ℂ) : ℝ := ‖d‖ + ‖z‖/2

noncomputable def quadraticBinomialAmplitude (d z : ℂ) : ℝ :=
  Real.sqrt (‖z‖ / (2 * quadraticBinomialScale d z))

/-- Zero has phase zero for the numerical transfer; no division exception is hidden. -/
noncomputable def quadraticBinomialPhase (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

noncomputable def quadraticBinomialWord {S : Type} [Fintype S] [DecidableEq S]
    (d z : ℂ) (D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ) :=
  reenteredQuadraticWord (S := S) (quadraticBinomialAmplitude d z)
    (quadraticBinomialPhase z) D P

/-- A unit phase also at zero, used only to choose a physical norm attainer. -/
noncomputable def quadraticUnitPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

/-- Align the two terms while retaining the same original joint domain. -/
noncomputable def quadraticBinomialTuple (d z : ℂ) : Bool → Matrix (Fin 2) (Fin 2) ℂ
  | false => (quadraticUnitPhase d * star (quadraticUnitPhase z)) • quadraticSharpTuple false
  | true => quadraticSharpTuple true

end QuantumAlgorithmResearch.MultivarNorm
