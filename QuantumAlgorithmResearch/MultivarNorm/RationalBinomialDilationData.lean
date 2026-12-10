module

public import QuantumAlgorithmResearch.MultivarNorm.ReenteredQuadraticData
/-! # Scalar formulas for the actual binomial transfer completion

These are finite algebraic expressions, not a finite-precision gate compiler.
No matrix square root, eigensolver or choice of an orthonormal basis occurs.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

noncomputable def binomialResidual (t : ℝ) : ℝ := Real.sqrt (1-t^2)
noncomputable def binomialCoupling (t : ℝ) (d : ℂ) : ℂ := d / (1-t^2 : ℝ)
noncomputable def binomialScalarResidual (a : ℂ) : ℝ := Real.sqrt (1-‖a‖^2)

noncomputable def binomialScalarDilation (a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a, (binomialScalarResidual a : ℂ); (binomialScalarResidual a : ℂ), -star a]

noncomputable def binomialPairLeft (t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let s : ℂ := binomialResidual t
  !![1,0,0,0; 0,s,t,0; 0,t,-s,0; 0,0,0,1]

noncomputable def binomialPairRight (t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let s : ℂ := binomialResidual t
  !![1,0,0,0; 0,s,0,t; 0,0,1,0; 0,t,0,-s]

noncomputable def binomialPairMiddle (t : ℝ) (d : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let a := binomialCoupling t d
  let r : ℂ := binomialScalarResidual a
  !![0,0,0,1; 0,a,r,0; 1,0,0,0; 0,r,-star a,0]

noncomputable def binomialPairDilation (t : ℝ) (d : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  binomialPairLeft t * binomialPairMiddle t d * binomialPairRight t

end QuantumAlgorithmResearch.MultivarNorm
