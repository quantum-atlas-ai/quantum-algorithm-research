module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2ProposalContractions
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2CoherenceModel
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight

@[expose] public section

/-! # Shared explicit Theta model

The entry bridge identifies this matrix with `fullPlainTheta` from the
actual full six-proposal parent. This definitions module does not assume
that identity. Population and coherence consumers share these exact
diagonal and `03/30` coefficients.
-/

open Qatlib.Foundations.PureStateMath

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators

def tfim2ThermalLam (x y : ℝ) : Fin 4 → ℝ := ![-x, -y, y, x]

noncomputable def tfim2ThetaD0 (x y u t : ℝ) : ℝ :=
  tfim2CohQa x y * Real.exp (-tfim2CohHalfA x y) +
    tfim2CohQb x y * Real.exp (-tfim2CohHalfB x y) +
    u ^ 2 + t ^ 2 * Real.exp (-(x ^ 2) - x)

noncomputable def tfim2ThetaD1 (x y : ℝ) : ℝ :=
  tfim2CohQa x y * Real.exp (tfim2CohHalfA x y) +
    tfim2CohQb x y * Real.exp (-tfim2CohHalfB x y) + Real.exp (-(y ^ 2) - y)

noncomputable def tfim2ThetaD2 (x y : ℝ) : ℝ :=
  tfim2CohQa x y * Real.exp (-tfim2CohHalfA x y) +
    tfim2CohQb x y * Real.exp (tfim2CohHalfB x y) + Real.exp (-(y ^ 2) + y)

noncomputable def tfim2ThetaD3 (x y u t : ℝ) : ℝ :=
  tfim2CohQa x y * Real.exp (tfim2CohHalfA x y) +
    tfim2CohQb x y * Real.exp (tfim2CohHalfB x y) +
    u ^ 2 + t ^ 2 * Real.exp (-(x ^ 2) + x)

noncomputable def tfim2ThetaOff (x u t : ℝ) : ℝ :=
  -2 * u * t * Real.exp (-3 * x ^ 2 / 4) * Real.sinh (x / 2)

/-- All four indexed paths, including possible equal-frequency paths, are
encoded in these shared closed coefficients. -/
noncomputable def tfim2PlainThetaModel (x y u t : ℝ) : Operator 4 :=
  (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) •
    !![(tfim2ThetaD0 x y u t : ℂ), 0, 0, (tfim2ThetaOff x u t : ℂ);
      0, (tfim2ThetaD1 x y : ℂ), 0, 0;
      0, 0, (tfim2ThetaD2 x y : ℂ), 0;
      (tfim2ThetaOff x u t : ℂ), 0, 0, (tfim2ThetaD3 x y u t : ℂ)]

/-- A single thermal path coefficient after cancelling the physical half
against the exact factor two in the proposal contraction. -/
noncomputable def tfim2ThetaWeight (x y : ℝ) (r i k : Fin 4) : ℝ :=
  Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight 1 (tfim2ThermalLam x y r - tfim2ThermalLam x y i)
      (tfim2ThermalLam x y r - tfim2ThermalLam x y k) *
    Real.exp (-(2 * tfim2ThermalLam x y r - tfim2ThermalLam x y i -
      tfim2ThermalLam x y k) / 4)

/-- The retained four-path thermal sum, before the elementary exponential simplifications. -/
noncomputable def tfim2ThermalTheta (x y u t : ℝ) : Operator 4 :=
  fun i k => ∑ r : Fin 4, (tfim2ThetaWeight x y r i k : ℂ) *
    tfim2CovarianceTable u t r i k

end QuantumAlgorithmResearch.GibbsParentHamiltonian
