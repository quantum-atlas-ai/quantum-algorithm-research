import Qatlib.Concepts.QuantumGibbs.CkgBounds.CKGWeight
import QuantumAlgorithmResearch.GibbsParentHamiltonian.DampedGap
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ProductStateDomination
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SplitPairDomination
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SiteFlipDomination
import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianPhysicalCovariance
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm
import Qatlib.Concepts.GibbsSource.SourceForms.MatrixUnitFactors
import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra
import Qatlib.Concepts.GibbsSource.SpectralGeom.ApproximateEnergyBandLeakage

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

/-! Strict consumers for the absorbed D08 CKG source-weight/spectral-gap deliverable
(R42–R64): the family-level operator identity, source
weight PSD, and the qubit-ladder explicit gap are restated with their full literal
types against the pinned library checkout. -/

open Matrix
open QuantumAlgorithm
open scoped MatrixOrder ComplexOrder

section OperatorIdentity

/-- R62: the flat weighted form is the Rayleigh form of the explicit family Gram
operator `H_w = Σ (w_ab/2)·ℬ_a*∘ℬ_b`. -/
example {ι : Type*} [Fintype ι] {ρ : Operator 2} (hRsa : (fourthRoot ρ)ᴴ = fourthRoot ρ)
    (w : ι → ι → ℝ) (A : ι → Operator 2) (X : Operator 2) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm w ρ A X).re = (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp w ρ A X)).re :=
  Qatlib.Concepts.GibbsSource.CkgBounds.wplainForm_eq_parentGramFamOp hRsa w A X

end OperatorIdentity

section SourceWeightPSD

/-- R63: the two-level source weight matrix is PSD via the diagonal congruence
`S = Dᴴ·α·D` on the CKG weight matrix. -/
example {β : ℝ} (hβ : 0 < β) {m : ℕ} (ν : Fin m → ℝ) (hν : Function.Injective ν) :
    (Matrix.of fun a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (ν a) (ν b)).PosSemidef :=
  Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeightMatrix_posSemidef hβ ν hν

/-- R63: nonnegativity of the source flat form under the same hypotheses. -/
example {β : ℝ} (hβ : 0 < β) {m : ℕ} (ν : Fin m → ℝ) (hν : Function.Injective ν)
    (ρ : Operator 2) (A : Fin m → Operator 2) (X : Operator 2) :
    0 ≤ (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ ν A X).re :=
  Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm_nonneg hβ ν hν ρ A X

end SourceWeightPSD

section QubitLadderGap

/-- R64: the explicit gap constant is positive for β, g > 0. -/
example {β g : ℝ} (hβ : 0 < β) (hg : 0 < g) : 0 < Qatlib.Concepts.GibbsSource.CkgBounds.ckgQubitGap β g :=
  Qatlib.Concepts.GibbsSource.CkgBounds.ckgQubitGap_pos hβ hg

/-- R64 main theorem: the explicit gap bounds the √ρ-variance by the source flat
form on the qubit ladder family, for every X. -/
example {β g : ℝ} (hβ : 0 < β) (hg : 0 < g) (X : Operator 2) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgQubitGap β g * Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (gibbsDiag ![g, 0] β)) X
      ≤ (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag ![g, 0] β) ![g, -g]
          ![Qatlib.Concepts.GibbsSource.CkgBounds.qubitRaise, Qatlib.Concepts.GibbsSource.CkgBounds.qubitLower] X).re :=
  Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceFormGap_qubitLadder hβ hg X

/-- R64: the diagonalized plain form on the ladder coordinates
`(|x₀₁|², |x₁₀|², |u|²)`, `u := c₁X₁₁ − c₂X₀₀`. -/
example (β g : ℝ) (X : Operator 2) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag ![g, 0] β) ![g, -g] ![Qatlib.Concepts.GibbsSource.CkgBounds.qubitRaise, Qatlib.Concepts.GibbsSource.CkgBounds.qubitLower] X).re
      = Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g / 2
          * ((Real.exp (β * g / 2) + Real.exp (-(β * g / 2)))
              * (Complex.normSq (X 0 1) + Complex.normSq (X 1 0)
                - 2 * Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2)) * (star (X 1 0) * X 0 1).re)
            + 2 * Complex.normSq (Qatlib.Concepts.GibbsSource.CkgBounds.ckgLadderU β g X)) :=
  Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm_qubitLadder_re β g X

/-- R64: the √ρ variance diagonalizes in the same coordinates. -/
example (β g : ℝ) (X : Operator 2) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (gibbsDiag ![g, 0] β)) X
      = Complex.normSq (X 0 1) + Complex.normSq (X 1 0)
        + (Real.exp (β * g / 2) / (1 + Real.exp (β * g)))
          * Complex.normSq (Qatlib.Concepts.GibbsSource.CkgBounds.ckgLadderU β g X) :=
  Qatlib.Concepts.GibbsSource.CkgBounds.hsVar_sqrt_gibbsDiag_two β g X

/-- R64 operator-level corollary: the Rayleigh quotient of the explicit source
Gram operator `H_S` has the explicit gap lower bound. -/
example {β g : ℝ} (hβ : 0 < β) (hg : 0 < g) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast
      (fun X => (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp
        (fun a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (![g, -g] a) (![g, -g] b))
        (gibbsDiag ![g, 0] β) ![Qatlib.Concepts.GibbsSource.CkgBounds.qubitRaise, Qatlib.Concepts.GibbsSource.CkgBounds.qubitLower] X)).re)
      (CFC.sqrt (gibbsDiag ![g, 0] β)) (Qatlib.Concepts.GibbsSource.CkgBounds.ckgQubitGap β g) :=
  Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceFormGap_op_qubitLadder hβ hg

end QubitLadderGap

section DampedGap

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R65: effective cross parameter `σ·κ ≤ 1` and strict `< 1` for β, g > 0. -/
example (β g : ℝ) :
    Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2)) * ckgLadderKappa β g ≤ 1 :=
  ckgLadderSigmaKappa_le_one β g

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
example {β g : ℝ} (hβ : 0 < β) (hg : 0 < g) :
    Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2)) * ckgLadderKappa β g < 1 :=
  ckgLadderSigmaKappa_lt_one hβ hg

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R65 main theorem 1: the damped source form diagonalizes in the same ladder
coordinates with cross parameter `σ·κ`. -/
example (β g : ℝ) (X : Operator 2) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (gibbsDiag ![g, 0] β) ![g, -g] ![Qatlib.Concepts.GibbsSource.CkgBounds.qubitRaise, Qatlib.Concepts.GibbsSource.CkgBounds.qubitLower] X).re
      = Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g / 2
          * ((Real.exp (β * g / 2) + Real.exp (-(β * g / 2)))
              * (Complex.normSq (X 0 1) + Complex.normSq (X 1 0)
                - 2 * (Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2))
                    * ckgLadderKappa β g) * (star (X 1 0) * X 0 1).re)
            + 2 * Complex.normSq (Qatlib.Concepts.GibbsSource.CkgBounds.ckgLadderU β g X)) :=
  ckgSourceDampedForm_qubitLadder_re β g X

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R65 main theorem 2: explicit damped gap `r_g > 0` bounds the √ρ variance. -/
example {β g : ℝ} (hβ : 0 < β) (hg : 0 < g) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast
      (fun X => (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (gibbsDiag ![g, 0] β) ![g, -g]
        ![Qatlib.Concepts.GibbsSource.CkgBounds.qubitRaise, Qatlib.Concepts.GibbsSource.CkgBounds.qubitLower] X).re)
      (CFC.sqrt (gibbsDiag ![g, 0] β)) (ckgQubitDampedGap β g) :=
  ckgDampedFormGap_qubitLadder hβ hg

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R65 endpoint: `δ₀ ≥ (2/3)δ_g` closed on the qubit ladder instance. -/
example {β g : ℝ} (hβ : 0 < β) (hg : 0 < g) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast
      (fun X => (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag ![g, 0] β) ![g, -g]
        ![Qatlib.Concepts.GibbsSource.CkgBounds.qubitRaise, Qatlib.Concepts.GibbsSource.CkgBounds.qubitLower] X).re)
      (CFC.sqrt (gibbsDiag ![g, 0] β))
      (2 * ckgQubitDampedGap β g / 3) :=
  ckgTwoThirdsFormGap_qubitLadder hβ hg

end DampedGap

section R67GapComparison

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R67: `tanh t ≤ t` for t ≥ 0 (self-built; missing from Mathlib). -/
example {t : ℝ} (ht : 0 ≤ t) : Real.tanh t ≤ t :=
  tanh_le_self ht

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R67 core univariate inequality: `e^{-τ²}(3 − 2sech τ) ≤ 1` — the m=2
N-PSD criterion in its original form (equality at τ = 0). -/
example {τ : ℝ} (hτ : 0 ≤ τ) :
    Real.exp (-(τ ^ 2)) * (3 - 2 / Real.cosh τ) ≤ 1 :=
  sigma_three_two_sech_le_one hτ

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R67 main theorem: the direct diagonalized gap is never weaker than the
transfer chain — algebraically equivalent to the m=2 N-PSD criterion. -/
example (β g : ℝ) :
    2 * ckgQubitDampedGap β g / 3 ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgQubitGap β g :=
  ckgLadderGap_ge_twoThirds β g

end R67GapComparison

section R68MinFree

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R68: the min branch is never active — explicit min-free gap formulas. -/
example (β g : ℝ) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgQubitGap β g
      = Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g * (1 - Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2)))
          * Real.cosh (β * g / 2) :=
  ckgQubitGap_eq β g

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
example (β g : ℝ) :
    ckgQubitDampedGap β g
      = Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β g g
          * (1 - Real.exp (-(β ^ 2 / 16) * (4 * g ^ 2)) * ckgLadderKappa β g)
          * Real.cosh (β * g / 2) :=
  ckgQubitDampedGap_eq β g

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
example (β g : ℝ) :
    2 * (1 + Real.exp (β * g)) / Real.exp (β * g / 2)
      = 4 * Real.cosh (β * g / 2) :=
  ckgLadderPBranch_eq β g

end R68MinFree

section R69Scale

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R69: the flat gap depends only on the product βg. -/
example (β g : ℝ) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgQubitGap β g = Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-((β * g) ^ 2 / 4))
        * (1 - Real.exp (-((β * g) ^ 2 / 4))) * Real.cosh (β * g / 2) :=
  ckgQubitGap_scale_eq β g

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R69: at gap spacing g = 1/β the flat gap is a β-independent explicit
positive constant — the instance-level uniform c in δ₀ ≥ c(β)Δ. -/
example (β : ℝ) (hβ : 0 < β) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgQubitGap β (1 / β)
      = Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-(1 / 4 : ℝ)) * (1 - Real.exp (-(1 / 4 : ℝ)))
          * Real.cosh (1 / 2 : ℝ) :=
  ckgQubitGap_at_inv_eq β hβ

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
example (β : ℝ) (hβ : 0 < β) : 0 < Qatlib.Concepts.GibbsSource.CkgBounds.ckgQubitGap β (1 / β) :=
  ckgQubitGap_at_inv_pos β hβ

end R69Scale

section R70Attainment

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R70: Pauli X attains both gaps — equality in the gap bounds. -/
example (β g : ℝ) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag ![g, 0] β) ![g, -g] ![Qatlib.Concepts.GibbsSource.CkgBounds.qubitRaise, Qatlib.Concepts.GibbsSource.CkgBounds.qubitLower] qubitX).re
      = Qatlib.Concepts.GibbsSource.CkgBounds.ckgQubitGap β g * Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (gibbsDiag ![g, 0] β)) qubitX :=
  ckgQubitGap_attained β g

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
example (β g : ℝ) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (gibbsDiag ![g, 0] β) ![g, -g] ![Qatlib.Concepts.GibbsSource.CkgBounds.qubitRaise, Qatlib.Concepts.GibbsSource.CkgBounds.qubitLower] qubitX).re
      = ckgQubitDampedGap β g * Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (gibbsDiag ![g, 0] β)) qubitX :=
  ckgQubitDampedGap_attained β g

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
example (β g : ℝ) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (gibbsDiag ![g, 0] β)) qubitX = 2 :=
  hsVar_qubitX β g

end R70Attainment

section R71Reachability

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R71: full single-qubit Pauli proposals (grouped DLL/CKG assembly) under
CKG source weights satisfy domination with constant 1 (identity) — the
unrestricted three-frequency negative direction lives in the
all-crossing component regime, not this one. -/
example (β δ : ℝ) (ρ O : Operator 2) :
    ((Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (w := fun a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (![δ, -δ] a) (![δ, -δ] b))
        (β := β) (ρ := ρ) (ν := ![δ, -δ]) (A := ![pauli2M, pauli2N]) (X := O)
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (w := fun a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (![δ, -δ] a) (![δ, -δ] b))
          (β := β) (ρ := ρ) (ν := ![δ, -δ])
          (A := ![Complex.I • pauli2M, -Complex.I • pauli2N]) (X := O))
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (w := fun a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (![0] a) (![0] b))
          (β := β) (ρ := ρ) (ν := ![0]) (A := ![pauli2Z]) (X := O)).re
    ≤ 1 * ((Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (w := fun a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (![δ, -δ] a) (![δ, -δ] b))
        (ρ := ρ) (A := ![pauli2M, pauli2N]) (X := O)
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (w := fun a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (![δ, -δ] a) (![δ, -δ] b))
          (ρ := ρ) (A := ![Complex.I • pauli2M, -Complex.I • pauli2N]) (X := O))
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (w := fun a b => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (![0] a) (![0] b))
          (ρ := ρ) (A := ![pauli2Z]) (X := O)).re :=
  ckgPauli2Full_domination β δ ρ O

end R71Reachability

section R74TwoQubitIdentity

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R74: the pauli2 identity lifts to the uncoupled two-qubit complete
single-site Pauli family (grouped DLL/CKG assembly) — for ANY state ρ and
ANY weights W, by pure pairing algebra. -/
example (β g : ℝ) (W : ℝ → ℝ → ℝ) (ρ O : Operator 4) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![g, -g] a) (![g, -g] b)) β ρ ![g, -g] ![tqN1, tqM1] O
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![g, -g] a) (![g, -g] b)) β ρ ![g, -g]
          ![-Complex.I • tqN1, Complex.I • tqM1] O
      + (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![g, -g] a) (![g, -g] b)) β ρ ![g, -g]
            ![tqN2, tqM2] O
        + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![g, -g] a) (![g, -g] b)) β ρ ![g, -g]
            ![-Complex.I • tqN2, Complex.I • tqM2] O)
      + (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![0] a) (![0] b)) β ρ ![0] ![tqZ1] O
        + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![0] a) (![0] b)) β ρ ![0] ![tqZ2] O))
    = (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![g, -g] a) (![g, -g] b)) ρ ![tqN1, tqM1] O
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![g, -g] a) (![g, -g] b)) ρ
          ![-Complex.I • tqN1, Complex.I • tqM1] O
      + (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![g, -g] a) (![g, -g] b)) ρ ![tqN2, tqM2] O
        + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![g, -g] a) (![g, -g] b)) ρ
            ![-Complex.I • tqN2, Complex.I • tqM2] O)
      + (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![0] a) (![0] b)) ρ ![tqZ1] O
        + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![0] a) (![0] b)) ρ ![tqZ2] O)) :=
  twoQubitUncoupled_pauliIdentity β g W ρ O

end R74TwoQubitIdentity

section R75PairedAssembly

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R75: the fully general pairing-assembly identity — any finite collection
of (M_j, N_j) @ ±δ_j pairs with their ±i-rotated twins plus any single
components satisfies E_g = E₀ for ANY state, ANY weights. The uncoupled
n-qubit complete-Pauli family is an instance (Bohr pairing is the only
physical input). -/
example {D n k : ℕ} (δ : Fin n → ℝ)
    (MN : Fin n → Operator D) (NN : Fin n → Operator D) (P : Fin k → Operator D)
    (W : ℝ → ℝ → ℝ) (β : ℝ) (ρ : Operator D) (O : Operator D) :
    ((∑ j, Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![δ j, -δ j] a) (![δ j, -δ j] b)) β ρ ![δ j, -δ j]
        ![MN j, NN j] O)
      + ∑ j, Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![δ j, -δ j] a) (![δ j, -δ j] b)) β ρ ![δ j, -δ j]
          ![Complex.I • MN j, -Complex.I • NN j] O
      + ∑ i, Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![0] a) (![0] b)) β ρ ![0] ![P i] O)
    = ((∑ j, Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![δ j, -δ j] a) (![δ j, -δ j] b)) ρ
          ![MN j, NN j] O)
      + ∑ j, Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![δ j, -δ j] a) (![δ j, -δ j] b)) ρ
          ![Complex.I • MN j, -Complex.I • NN j] O
      + ∑ i, Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![0] a) (![0] b)) ρ ![P i] O) :=
  pairedAssembly_identity δ MN NN P W β ρ O

end R75PairedAssembly

section R76BohrPairing

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R76: tqN1/tqM1 are sharp eigenvectors at the uncoupled two-qubit Gibbs
state — the Bohr pairing verification connecting pairedAssembly_identity
to the physical model. -/
example (β g : ℝ) :
    sharp (gibbsDiag ![g, 0, 0, -g] β) tqN1
      = ((Real.exp (-(β * g / 4)) : ℝ) : ℂ) • tqN1 :=
  sharp_tqN1 β g

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
example (β g : ℝ) :
    sharp (gibbsDiag ![g, 0, 0, -g] β) tqM1
      = ((Real.exp (β * g / 4) : ℝ) : ℂ) • tqM1 :=
  sharp_tqM1 β g

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
example (β g : ℝ) :
    sharp (gibbsDiag ![g, 0, 0, -g] β) tqN2
      = ((Real.exp (-(β * g / 4)) : ℝ) : ℂ) • tqN2 :=
  sharp_tqN2 β g

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
example (β g : ℝ) :
    sharp (gibbsDiag ![g, 0, 0, -g] β) tqM2
      = ((Real.exp (β * g / 4) : ℝ) : ℂ) • tqM2 :=
  sharp_tqM2 β g

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R76: the matUnit decomposition of the Bohr components. -/
example : tqN1 = matUnit 0 2 1 + matUnit 1 3 1 := tqN1_eq

end R76BohrPairing

section R83Site

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R83.2：站内核恒等——任意权重 S、任意 ρ、任意 β δ，Pauli 旋转系数满足
(H1)(H2)(H2') 时完整单站点 Pauli 站族的逐组件 α-耦合装配 `E_g = E₀` 精确成立。 -/
example (β δ : ℝ) (S : ℝ → ℝ → ℝ) (pc : Fin 3 → ℂ) (pd : Fin 3 → ℝ)
    (M N Z : Operator 2)
    (h1 : ∑ P, pc P * pc P = 0)
    (h2 : ∑ P, (pd P : ℂ) * star (pc P) = 0)
    (h2' : ∑ P, (pd P : ℂ) * pc P = 0)
    (ρ O : Operator 2) :
    siteDampedForm β S δ pc pd M N Z ρ O = sitePlainForm S δ pc pd M N Z ρ O :=
  site_identity β δ S pc pd M N Z h1 h2 h2' ρ O

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R83.3：一般化主定理（任意维 D + 参数化单位算符）+ Y-旋转系数恒等式 + 多站包装。
Y-旋转（h=(g/2)Z+εX 型轴）下 (H1)(H2)(H2') 成立，故站族装配 `E_g = E₀`。 -/
example (β δ φ : ℝ) (S : ℝ → ℝ → ℝ) (M N Z : Operator 4) (ρ O : Operator 4) :
    siteDampedForm β S δ (rotYpc φ) (rotYpd φ) M N Z ρ O
      = sitePlainForm S δ (rotYpc φ) (rotYpd φ) M N Z ρ O :=
  site_identity β δ S (rotYpc φ) (rotYpd φ) M N Z (rotY_h1 φ) (rotY_h2 φ)
    (rotY_h2' φ) ρ O

end R83Site

section R83Transport

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R83.7：乘积类物理闭合——任意 n、任意站轴（列参数化 genU）、任意权重 S、任意 ρ：
完整单站点 Pauli 提案族的逐组件 α-耦合装配（站表 × 嵌入单元）`E_g = E₀` 精确恒等。
频率认证 comm_embN/M/Z（一般 n 交换子），内容认证 embUnit_content（线性提升）。 -/
example {n : ℕ} (β : ℝ) (S : ℝ → ℝ → ℝ) (r : Fin n → ℝ) (as cs mus : Fin n → ℂ)
    (ρ O : Operator (2 ^ n)) :
    (∑ i, siteDampedForm β S (2 * r i) (genU_pc (as i) (cs i) (mus i))
        (genU_pd (as i) (cs i))
        (embUnit n pauli2M i) (embUnit n pauli2N i) (embUnit n pauli2Z i) ρ O)
      = ∑ i, sitePlainForm S (2 * r i) (genU_pc (as i) (cs i) (mus i))
        (genU_pd (as i) (cs i))
        (embUnit n pauli2M i) (embUnit n pauli2N i) (embUnit n pauli2Z i) ρ O :=
  productClass_identity β S r as cs mus ρ O

end R83Transport

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R83.8：2×2 内容恒等式 X——一般 U 列参数化下 `genU†·X·genU = pc₀•N + star(pc₀)•M + ↑pd₀•Z`
（|μ|=1 保证 Hermiticity/迹零）。乘积类 Lean 完全闭合的最后一块。 -/
example (a c μ : ℂ) (hμ : star μ * μ = 1) :
    Matrix.conjTranspose (genU a c μ) * (pauli2N + pauli2M) * genU a c μ
      = (genU_pc a c μ 0) • pauli2N + (star (genU_pc a c μ 0)) • pauli2M
        + ((genU_pd a c 0 : ℝ) : ℂ) • pauli2Z :=
  genU_content_X a c μ hμ
section R78SplitPairDomination

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R78: the split-pair group domination — for ANY two pairs (M₁,N₁)@±δ₁ and
(M₂,N₂)@±δ₂ with their ±i-rotated twins, under CKG source weights the group+twin
satisfies E_g ≤ (3/2)·E₀ unconditionally (any β, any δ including negative δ₂,
any dimension, any state, any operators). -/
example {D : ℕ} (β δ₁ δ₂ : ℝ) (ρ : Operator D)
    (M₁ N₁ M₂ N₂ O : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (splitPairW β δ₁ δ₂) β ρ (splitPairNu δ₁ δ₂)
        (splitPairFam M₁ N₁ M₂ N₂) O
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (splitPairW β δ₁ δ₂) β ρ (splitPairNu δ₁ δ₂)
          (splitPairTwinFam (splitPairFam M₁ N₁ M₂ N₂)) O).re
    ≤ 3 / 2 * (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (splitPairW β δ₁ δ₂) ρ (splitPairFam M₁ N₁ M₂ N₂) O
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (splitPairW β δ₁ δ₂) ρ (splitPairTwinFam (splitPairFam M₁ N₁ M₂ N₂)) O).re :=
  splitPairGroup_domination β δ₁ δ₂ ρ M₁ N₁ M₂ N₂ O

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R78: the exact group+twin identities E₀ = D + 2X and E_g = D + 4h·X. -/
example {D : ℕ} (β δ₁ δ₂ : ℝ) (ρ : Operator D)
    (M₁ N₁ M₂ N₂ O : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (splitPairW β δ₁ δ₂) ρ (splitPairFam M₁ N₁ M₂ N₂) O
        + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (splitPairW β δ₁ δ₂) ρ (splitPairTwinFam (splitPairFam M₁ N₁ M₂ N₂)) O)
    = (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (-δ₁) (-δ₁) * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ M₁ O) (parentFactor ρ M₁ O)
        + Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β δ₁ δ₁ * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ N₁ O) (parentFactor ρ N₁ O)
        + Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (-δ₂) (-δ₂) * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ M₂ O) (parentFactor ρ M₂ O)
        + Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β δ₂ δ₂ * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ N₂ O) (parentFactor ρ N₂ O))
      + (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β δ₁ δ₂
          * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ N₁ O) (parentFactor ρ N₂ O)
            + star (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ N₁ O) (parentFactor ρ N₂ O)))
        + Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (-δ₁) (-δ₂)
          * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ M₁ O) (parentFactor ρ M₂ O)
            + star (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ M₁ O) (parentFactor ρ M₂ O)))) :=
  splitPair_plain_sum β δ₁ δ₂ ρ M₁ N₁ M₂ N₂ O

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R78: the square-root Cauchy–Schwarz lower bound for HS inner products. -/
example {D : ℕ} (U V : Operator D) :
    -Real.sqrt ((Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner U U).re * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner V V).re) ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner U V).re :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.hsInner_re_ge_neg_sqrt U V

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R78: the source-weight square ratio identity. -/
example (β x y : ℝ) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β x y * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β x y
        * Real.exp ((β ^ 2 / 8) * (x - y) ^ 2)
      = Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β x x * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β y y :=
  ckgSourceWeight_sq_ratio β x y

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R78: the coupled two-qubit physical instance — full single-site Pauli grouped
assembly at H = (g/2)(Z₁+Z₂) + J·Z₁Z₂ (Bohr split δ± = g∓2J) satisfies
E_g ≤ (3/2)·E₀ unconditionally, for any state (the first physical family with
more than two distinct Bohr frequencies). -/
example (β g J : ℝ) (ρ O : Operator 4) :
    (∑ i, (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (splitPairW β (g + 2 * J) (g - 2 * J)) β ρ
            (splitPairNu (g + 2 * J) (g - 2 * J)) (coupledSites i) O
          + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (splitPairW β (g + 2 * J) (g - 2 * J)) β ρ
              (splitPairNu (g + 2 * J) (g - 2 * J))
              (splitPairTwinFam (coupledSites i)) O).re
      + ((Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun _ _ => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β 0 0) β ρ ![0] ![tqZ1] O).re
        + (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun _ _ => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β 0 0) β ρ ![0] ![tqZ2] O).re))
    ≤ 3 / 2 * (∑ i, (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (splitPairW β (g + 2 * J) (g - 2 * J)) ρ
            (coupledSites i) O
          + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (splitPairW β (g + 2 * J) (g - 2 * J)) ρ
              (splitPairTwinFam (coupledSites i)) O).re
      + ((Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun _ _ => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β 0 0) ρ ![tqZ1] O).re
        + (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun _ _ => Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β 0 0) ρ ![tqZ2] O).re)) :=
  coupledTwoQubit_domination β g J ρ O

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R78: sharp-eigenvector bridge — E₀₂ is a sharp eigenvector at the coupled
Gibbs state with frequency λ₀−λ₂ = g+2J = δ₁. -/
example (β g J : ℝ) :
    sharp (gibbsDiag (coupledLam g J) β) (matUnit 0 2 (1 : ℂ))
      = ((Real.exp (-(β * ((g + J) - (-J))) / 4) : ℝ) : ℂ) • matUnit 0 2 (1 : ℂ) :=
  sharp_coupled02 β g J

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R78: physical proposal bridge — X₁ = X⊗I is the sum of its four Bohr units. -/
example :
    (coupledSites 0 1 + coupledSites 0 0) + (coupledSites 0 3 + coupledSites 0 2)
      = matUnit 0 2 1 + matUnit 2 0 1 + matUnit 1 3 1 + matUnit 3 1 1 :=
  coupled_X1_eq

end R78SplitPairDomination

section R79SiteFlip

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R79.1: general-k twin merge — the combined group+twin weighted sum keeps only
same-part (M–M / N–N) terms via the coefficient (1 + conj c_x·c_y), for ANY kernel. -/
example {D : ℕ} {ι : Type*} [Fintype ι] (w k : ι ⊕ ι → ι ⊕ ι → ℝ) (ρ : Operator D)
    (A : ι ⊕ ι → Operator D) (O : Operator D) :
    (∑ x, ∑ y, ((w x y * k x y : ℝ) : ℂ)
          * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (A x) O) (parentFactor ρ (A y) O)
      + ∑ x, ∑ y, ((w x y * k x y : ℝ) : ℂ)
          * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (siteFlipCoef x • A x) O)
              (parentFactor ρ (siteFlipCoef y • A y) O))
    = ∑ x, ∑ y, ((w x y * k x y : ℝ) : ℂ) * (1 + star (siteFlipCoef x) * siteFlipCoef y)
        * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor ρ (A x) O) (parentFactor ρ (A y) O) :=
  twin_combined w k ρ A O

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R79.1: same-part coefficient values (2) and cross-part (0). -/
example (a b : Fin 3) :
    (1 : ℂ) + star (siteFlipCoef (Sum.inl a)) * siteFlipCoef (Sum.inl b) = 2 :=
  one_add_coef_inl a b

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R79.1: unit entry formula — ℬ_{E_ij}O has row-i/col-j structure with the
sharp/flat Bohr scalings. -/
example {D : ℕ} (lam : Fin D → ℝ) (β : ℝ) (i j : Fin D)
    (O : Operator D) (m n : Fin D) :
    (parentFactor (gibbsDiag lam β) (matUnit i j (1 : ℂ)) O) m n
      = (if m = i then ((Real.exp (-(β * (lam i - lam j)) / 4) : ℝ) : ℂ) * O j n else 0)
        - (if n = j then ((Real.exp (β * (lam i - lam j) / 4) : ℝ) : ℂ) * O m i else 0) :=
  Qatlib.Concepts.GibbsSource.SourceForms.parentFactor_matUnit_entry lam β i j O m n

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R79.1: the unit-unit cross Gram (i≠k, j≠l) — the coordinate bilinear
(terms at positions (i,l) and (k,j)), the analytic core of the general-k
block decomposition (matches R73's numerically locked structure). -/
example {D : ℕ} (lam : Fin D → ℝ) (β : ℝ) (i j k l : Fin D)
    (hik : i ≠ k) (hjl : j ≠ l) (O : Operator D) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit i j (1 : ℂ)) O)
        (parentFactor (gibbsDiag lam β) (matUnit k l (1 : ℂ)) O)
      = -(((Real.exp (-(β * (lam i - lam j)) / 4) : ℝ) : ℂ)
            * ((Real.exp (β * (lam k - lam l) / 4) : ℝ) : ℂ)) * star (O j l) * O i k
        - (((Real.exp (β * (lam i - lam j) / 4) : ℝ) : ℂ)
            * ((Real.exp (-(β * (lam k - lam l)) / 4) : ℝ) : ℂ)) * star (O k i) * O l j :=
  hsInner_unitUnit lam β i j k l hik hjl O

end R79SiteFlip

section R792Assembly

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R79.2: scalar Cauchy–Schwarz — re(conj x·y) ≤ √(‖x‖²·‖y‖²). -/
example (x y : ℂ) :
    (star x * y).re ≤ Real.sqrt (Complex.normSq x * Complex.normSq y) :=
  re_conj_mul_le_sqrt x y

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R79.2: 2×2 block Young — K ≤ √(X·Y) ⟹ 2K·re ≤ X‖x‖² + Y‖y‖². -/
example {K X Y : ℝ} (x y : ℂ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hK0 : 0 ≤ K)
    (hK : K ≤ Real.sqrt (X * Y)) :
    2 * K * (star x * y).re ≤ X * Complex.normSq x + Y * Complex.normSq y :=
  two_mul_K_re_le x y hX hY hK0 hK

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R79.2: unit diagonal lower bound — the row/col coordinate sum bound. -/
example {D : ℕ} (lam : Fin D → ℝ) (β : ℝ) (i j : Fin D) (O : Operator D) :
    (Real.exp (-(β * (lam i - lam j)) / 4)) ^ 2
        * ∑ n ∈ Finset.univ.erase j, Complex.normSq (O j n)
      + (Real.exp (β * (lam i - lam j) / 4)) ^ 2
        * ∑ m ∈ Finset.univ.erase i, Complex.normSq (O m i)
    ≤ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit i j (1 : ℂ)) O)
        (parentFactor (gibbsDiag lam β) (matUnit i j (1 : ℂ)) O)).re :=
  unit_diag_lower lam β i j O

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R79.2: the re-linkage — same-type cross-frequency Grams touch exclusive
coordinate pairs: reG^N + reG^M = −(pq' + qp')·(u + v). -/
example {D : ℕ} (lam : Fin D → ℝ) (β : ℝ) (i j k l : Fin D)
    (hik : i ≠ k) (hjl : j ≠ l) (O : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit i j (1 : ℂ)) O)
        (parentFactor (gibbsDiag lam β) (matUnit k l (1 : ℂ)) O)).re
      + (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β) (matUnit j i (1 : ℂ)) O)
          (parentFactor (gibbsDiag lam β) (matUnit l k (1 : ℂ)) O)).re
    = -(((Real.exp (-(β * (lam i - lam j)) / 4) : ℝ)
            * (Real.exp (β * (lam k - lam l) / 4) : ℝ)
          + (Real.exp (β * (lam i - lam j) / 4) : ℝ)
            * (Real.exp (-(β * (lam k - lam l)) / 4) : ℝ)))
        * ((star (O j l) * O i k).re + (star (O k i) * O l j).re) :=
  hsInner_unitUnit_pair_re lam β i j k l hik hjl O

end R792Assembly

section R793KBound

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R79.3: K-bound — the cross-frequency coefficient satisfies K² ≤ X·Y, reducing
to (S_aa−S_bb)² ≥ 0 plus the R67 sech inequality. -/
example (β νa νb : ℝ) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β νa νb * (3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (νa - νb))
        * ((Real.exp (-(β * νa / 4)) * Real.exp (β * νb / 4)
            + Real.exp (β * νa / 4) * Real.exp (-(β * νb / 4))))) ^ 2
    ≤ (Real.exp (-(β * νa / 4)) ^ 2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β νa νa
        + Real.exp (-(β * νb / 4)) ^ 2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β νb νb)
      * (Real.exp (β * νa / 4) ^ 2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β νa νa
        + Real.exp (β * νb / 4) ^ 2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β νb νb) :=
  siteFlip_K_sq_le β νa νb

end R793KBound

section R794Diff

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R79.4: source weight evenness — S(−x,−y) = S(x,y). -/
example (β x y : ℝ) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (-x) (-y) = Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β x y :=
  ckgSourceWeight_neg_neg β x y

end R794Diff

section R794Merge

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R79.4: four-sum merge — distributes (3/2)·[Σf+Σg] − [Σh+Σi] into
a single per-term sum. -/
example {α β : Type*} [Fintype α] [Fintype β] (f g h i : α → β → ℂ) :
    ((3 / 2 : ℂ) * (∑ x, ∑ y, f x y + ∑ x, ∑ y, g x y)
      - (∑ x, ∑ y, h x y + ∑ x, ∑ y, i x y))
    = ∑ x, ∑ y, ((3 / 2 : ℂ) * (f x y + g x y) - (h x y + i x y)) :=
  four_sum_merge f g h i

end R794Merge

section R794Merge2

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R79.4: two-level scalar-sub merge — distributes (3/2)·ΣΣ F − ΣΣ H
into a single per-term sum. -/
example {ι : Type*} [Fintype ι] (F H : ι ⊕ ι → ι ⊕ ι → ℂ) :
    ((3 / 2 : ℂ) * ∑ x, ∑ y, F x y - ∑ x, ∑ y, H x y)
    = ∑ x, ∑ y, ((3 / 2 : ℂ) * F x y - H x y) :=
  two_level_merge F H

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R79.4: inner sum split — ∑_a ∑_{y : α⊕β} g a y decomposes into
inl/inr quadrants per outer index. -/
example {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (g : α → (α ⊕ β) → ℂ) :
    ∑ a, ∑ y : (α ⊕ β), g a y
      = ∑ a, (∑ b, g a (Sum.inl b) + ∑ b, g a (Sum.inr b)) :=
  inner_sum_split g

end R794Merge2

section R795Merge

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R79.5: pair merge — (3/2)·ΣΣ F − ΣΣ H = ΣΣ ((3/2)F − H). -/
example {κ : Type*} [Fintype κ] (F H : κ → κ → ℂ) :
    (3 / 2 : ℂ) * ∑ a, ∑ b, F a b - ∑ a, ∑ b, H a b
    = ∑ a, ∑ b, ((3 / 2 : ℂ) * F a b - H a b) :=
  pair_merge F H

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R79.5: four-term merge — M/N plain−damped pairs to single per-term coeff. -/
example {κ : Type*} [Fintype κ] {W PK : κ → κ → ℝ} (GM GN : κ → κ → ℂ) :
    ((3 / 2 : ℂ) * ∑ a, ∑ b, ((W a b * (1 / 2 : ℝ) : ℝ) : ℂ) * 2 * GM a b
       - ∑ a, ∑ b, ((W a b * PK a b : ℝ) : ℂ) * 2 * GM a b)
    + ((3 / 2 : ℂ) * ∑ a, ∑ b, ((W a b * (1 / 2 : ℝ) : ℝ) : ℂ) * 2 * GN a b
       - ∑ a, ∑ b, ((W a b * PK a b : ℝ) : ℂ) * 2 * GN a b)
    = ∑ a, ∑ b, ((W a b * (3 - 4 * PK a b) / 2 : ℝ) : ℂ) * (GM a b + GN a b) :=
  four_term_merge GM GN

end R795Merge

section R794Diff

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R81: step4 pair merge — abstract-level double-sum merge (clean-context typeclass
bypass for the nested-coercion elaboration limitation). -/
example {κ : Type*} [Fintype κ] (FM FN FR : κ → κ → ℂ)
    (h : ∀ a b, FM a b + FN a b = FR a b) :
    ∑ a, ∑ b, FM a b + ∑ a, ∑ b, FN a b = ∑ a, ∑ b, FR a b :=
  step4_pair_merge FM FN FR h

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R81: site-flip difference decomposition — the group+twin (3/2)E₀ − E_g equals the
per-config-pair double sum with coefficient S·(3−4h)/2 on (G^M + G^N). -/
example {D : ℕ} {ι : Type*} [Fintype ι] (β : ℝ) (lam : Fin D → ℝ)
    (sT tT : ι → Fin D) (O : Operator D) :
    ((3 / 2 : ℂ) * (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (siteFlipW β (fun a => lam (tT a) - lam (sT a)))
          (gibbsDiag lam β) (siteFlipFam sT tT) O
        + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (siteFlipW β (fun a => lam (tT a) - lam (sT a)))
            (gibbsDiag lam β) (siteFlipTwinFam sT tT) O)
      - (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (siteFlipW β (fun a => lam (tT a) - lam (sT a))) β
          (gibbsDiag lam β)
          (siteFlipNu (fun a => lam (tT a) - lam (sT a)))
          (siteFlipFam sT tT) O
        + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (siteFlipW β (fun a => lam (tT a) - lam (sT a))) β
            (gibbsDiag lam β)
            (siteFlipNu (fun a => lam (tT a) - lam (sT a)))
            (siteFlipTwinFam sT tT) O))
    = ∑ a, ∑ b, ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam (tT a) - lam (sT a))
          (lam (tT b) - lam (sT b))
          * (3 - 4 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β
              ((lam (tT a) - lam (sT a)) - (lam (tT b) - lam (sT b)))) / 2 : ℝ) : ℂ)
      * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β)
            (matUnit (sT a) (tT a) (1 : ℂ)) O)
           (parentFactor (gibbsDiag lam β) (matUnit (sT b) (tT b) (1 : ℂ)) O)
        + Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (parentFactor (gibbsDiag lam β)
              (matUnit (tT a) (sT a) (1 : ℂ)) O)
            (parentFactor (gibbsDiag lam β) (matUnit (tT b) (sT b) (1 : ℂ)) O)) :=
  siteFlip_diff_eq β lam sT tT O

end R794Diff

section R82Dom

private def sT' : Fin 2 → Fin 4 := ![0, 2]

private def tT' : Fin 2 → Fin 4 := ![1, 3]

private theorem hdisj' : ∀ a b : Fin 2, a ≠ b → sT' a ≠ sT' b ∧ tT' a ≠ tT' b := by
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    simp_all [sT', tT', Matrix.cons_val_zero, Matrix.cons_val_one]

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R82: 一般 k 的站点翻转分组支配主定理——坐标对两两离散（s、t 各自单射）的单站点
翻转分组族在对角 Gibbs 态上 `E_g ≤ (3/2)·E₀`。 -/
example {D : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (β : ℝ) (lam : Fin D → ℝ)
    (sT tT : ι → Fin D) (hdisj : ∀ a b : ι, a ≠ b → sT a ≠ sT b ∧ tT a ≠ tT b)
    (O : Operator D) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (siteFlipW β (fun a => lam (tT a) - lam (sT a))) β (gibbsDiag lam β)
        (siteFlipNu (fun a => lam (tT a) - lam (sT a))) (siteFlipFam sT tT) O
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (siteFlipW β (fun a => lam (tT a) - lam (sT a))) β (gibbsDiag lam β)
          (siteFlipNu (fun a => lam (tT a) - lam (sT a))) (siteFlipTwinFam sT tT) O).re
    ≤ 3 / 2 * (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (siteFlipW β (fun a => lam (tT a) - lam (sT a)))
        (gibbsDiag lam β) (siteFlipFam sT tT) O
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (siteFlipW β (fun a => lam (tT a) - lam (sT a)))
          (gibbsDiag lam β) (siteFlipTwinFam sT tT) O).re :=
  siteFlipGroup_domination β lam sT tT hdisj O

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R82: 两比特物理实例（site 0 的 Bohr 对 (0,1)、(2,3)）满足坐标离散假设，
主定理可具体实例化。 -/
example (β : ℝ) (lam : Fin 4 → ℝ) (O : Operator 4) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (siteFlipW β (fun a => lam (tT' a) - lam (sT' a))) β
        (gibbsDiag lam β) (siteFlipNu (fun a => lam (tT' a) - lam (sT' a)))
        (siteFlipFam sT' tT') O
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (siteFlipW β (fun a => lam (tT' a) - lam (sT' a))) β
          (gibbsDiag lam β) (siteFlipNu (fun a => lam (tT' a) - lam (sT' a)))
          (siteFlipTwinFam sT' tT') O).re
    ≤ 3 / 2 * (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (siteFlipW β (fun a => lam (tT' a) - lam (sT' a)))
        (gibbsDiag lam β) (siteFlipFam sT' tT') O
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (siteFlipW β (fun a => lam (tT' a) - lam (sT' a)))
          (gibbsDiag lam β) (siteFlipTwinFam sT' tT') O).re :=
  siteFlipGroup_domination β lam sT' tT' hdisj' O

end R82Dom

section R83TwoLevelLimit

open QuantumAlgorithmResearch.GibbsParentHamiltonian Filter Topology in
/-- R83.12：理想两能级极限——`y → 0⁺` 时理想形比值
`(e^{-y²/4}·cosh(y/2) − e^{-y²/2}) / (cosh(y/2)·(e^{-y²/4} − e^{-y²/2}))` 趋于 `3/2`。
R83.9 峰高收敛与 R83.11 `C = 8` 公式中极限常数的解析根源。 -/
example :
    Filter.Tendsto (fun y : ℝ =>
      (Real.exp (-(y^2/4)) * Real.cosh (y/2) - Real.exp (-(y^2/2)))
        / (Real.cosh (y/2) * (Real.exp (-(y^2/4)) - Real.exp (-(y^2/2)))))
      (𝓝[>] 0) (𝓝 (3/2 : ℝ)) :=
  twoLevel_ideal_ratio_tendsto_three_halves

end R83TwoLevelLimit

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.twoLevel_ideal_ratio_tendsto_three_halves

section R83TwoLevelModel

open QuantumAlgorithmResearch.GibbsParentHamiltonian Filter Topology in
/-- R83.13 主定理（模型级 3/2 上界）：合法参数域（`y > 0`、`R > 0`、`D, I ≥ 0`）上
两能级模型广义特征值 `twoLevelRatio y D I R < 3/2`；配合理想形趋近（R83.12 桥接）
即「模型族 sup = 3/2，不可达」。 -/
example {y D I R : ℝ} (hy : 0 < y) (hR : 0 < R) (hD : 0 ≤ D) (hI : 0 ≤ I) :
    twoLevelRatio y D I R < 3/2 :=
  twoLevelRatio_lt_three_halves hy hR hD hI

open QuantumAlgorithmResearch.GibbsParentHamiltonian Filter Topology in
/-- R83.13 任务 1：理想值 `A(I,R) = (3R−5I)/(2(R−2I))` 在 `I/R → 0` 时趋于 `3/2`
（任意滤子版本，逐点 `R ≠ 0`）。 -/
example {α : Type*} {l : Filter α} {R I : α → ℝ} (hR : ∀ᶠ a in l, R a ≠ 0)
    (hr : Filter.Tendsto (fun a => I a / R a) l (𝓝 (0 : ℝ))) :
    Filter.Tendsto (fun a => (3 * R a - 5 * I a) / (2 * (R a - 2 * I a))) l (𝓝 (3 / 2 : ℝ)) :=
  twoLevelIdealValue_tendsto_of hR hr

end R83TwoLevelModel

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.twoLevelRatio_lt_three_halves
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.twoLevelIdealValue_tendsto_of

section R83TwoLevelWindow

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R83.14（止损交付）：理想 gap 显式率——`0 < y ≤ 1` ⟹
`3/2 − twoLevelRatio y 0 0 R ≤ (25/192)·e^{1/2}·y²`（C=8 窗口极限的
理想分量，二阶余项显式控制；扰动分量形式化待续，见 proof-plan）。 -/
example {y R : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (hR : 0 < R) :
    3/2 - twoLevelRatio y 0 0 R ≤ 25/192 * Real.exp (1/2) * y^2 :=
  twoLevelIdealGap_le hy hy1 hR


open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R83.16（窗口定理完整版）：扰动率——`0 < y ≤ 1`、`R ≥ 1` ⟹
`ρ_id − ρ(D,I) ≤ e·(D + 4e^{1/2}I)/(R·y²)`。 -/
example {y D I R : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (hR : 0 < R)
    (hD : 0 ≤ D) (hI : 0 ≤ I) :
    twoLevelRatio y 0 0 R - twoLevelRatio y D I R
      ≤ Real.exp 1 * (D + 4 * Real.exp (1/2) * I) / (R * y ^ 2) :=
  twoLevelPertGap_le hy hy1 hR hD hI

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R83.16：合并界——C=8 窗口极限的显式余项版
`3/2 − ρ ≤ (25/192)e^{1/2}y² + e(D + 4e^{1/2}I)/(Ry²)`。 -/
example {y D I R : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (hR : 0 < R)
    (hD : 0 ≤ D) (hI : 0 ≤ I) :
    3 / 2 - twoLevelRatio y D I R
      ≤ 25 / 192 * Real.exp (1/2) * y ^ 2
        + Real.exp 1 * (D + 4 * Real.exp (1/2) * I) / (R * y ^ 2) :=
  twoLevelGap_le hy hy1 hR hD hI

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R83.16：窗口一致趋近——`D + 4e^{1/2}I ≤ ΛRy²` ⟹
`3/2 − ρ ≤ (25/192)e^{1/2}y² + eΛ`（显式速率）。 -/
example {y D I R Λ : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (hR : 0 < R)
    (hD : 0 ≤ D) (hI : 0 ≤ I)
    (hΛ : D + 4 * Real.exp (1/2) * I ≤ Λ * R * y ^ 2) :
    3 / 2 - twoLevelRatio y D I R
      ≤ 25 / 192 * Real.exp (1/2) * y ^ 2 + Real.exp 1 * Λ :=
  twoLevelWindow_bound hy hy1 hR hD hI hΛ

end R83TwoLevelWindow

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.twoLevelPertGap_le
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.twoLevelGap_le
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.twoLevelWindow_bound

section R83AIdentity

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R83.18（A 块恒等式，模型层）：D-内容对两形式是纯平移。 -/
example (y D I R : ℝ) :
    twoLevelPlainEps y D I R = D + twoLevelPlainEps y 0 I R
      ∧ twoLevelDampedEps y D I R = D + twoLevelDampedEps y 0 I R :=
  ⟨twoLevelPlainEps_add_D y D I R, twoLevelDampedEps_add_D y D I R⟩

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R83.18：D-内容只把比值拉向 1（两边夹，A 块比值恒 1 的推论）。 -/
example {y D I R : ℝ} (hy : 0 < y) (hR : 0 < R) (hD : 0 ≤ D) (hI : 0 ≤ I) :
    min (twoLevelRatio y 0 I R) 1 ≤ twoLevelRatio y D I R
      ∧ twoLevelRatio y D I R ≤ max (twoLevelRatio y 0 I R) 1 :=
  twoLevelRatio_D_between hy hR hD hI

end R83AIdentity

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.twoLevelPlainEps_add_D
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.twoLevelDampedEps_add_D
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.twoLevelRatio_D_between

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R83.25：两能级 HF 种子（2×2 对角基线）——本征值分支在 t=0 的导数
等于摄动的对应对角元（Hellmann–Feynman 的显式微积分版本）。 -/
example (a d α δ β : ℝ) (h : a < d) :
    HasDerivAt (twoLevelLowerBranch a d α δ β) α (0 : ℝ)
      ∧ HasDerivAt (twoLevelUpperBranch a d α δ β) δ (0 : ℝ) :=
  ⟨hasDerivAt_twoLevelLowerBranch a d α δ β h,
    hasDerivAt_twoLevelUpperBranch a d α δ β h⟩

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.hasDerivAt_twoLevelLowerBranch
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.hasDerivAt_twoLevelUpperBranch

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R83.26：n=2 TFIM 精确 HF 恒等式——显式双能级向量上
`Σ d_{Z,i} = −4h/√(J²+4h²) = −δ'(h)`。 -/
example (J h : ℝ) (hJ : J ≠ 0) :
    (tfim2v0 J h ⬝ᵥ (tfim2SumZ *ᵥ tfim2v0 J h)) / (tfim2v0 J h ⬝ᵥ tfim2v0 J h)
      - tfim2v1 ⬝ᵥ (tfim2SumZ *ᵥ tfim2v1) / (tfim2v1 ⬝ᵥ tfim2v1)
      = -(4 * h / Real.sqrt (J ^ 2 + 4 * h ^ 2)) :=
  tfim2_hf_identity J h hJ

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.tfim2v0_eigen
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.tfim2v0_sumZ_rq
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.tfim2_splitting_hasDerivAt
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.tfim2_hf_identity

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R83.27/R83.28：n=2 谱的系统枚举——四特征方程与全部六对正交
（v0⊥w0 于 R83.28 经全 simp 规范化 + nlinarith 关闭）。 -/
example (J h : ℝ) :
    (tfim2H J h *ᵥ tfim2w1 = J • tfim2w1
      ∧ tfim2H J h *ᵥ tfim2w0 J h
        = (Real.sqrt (J ^ 2 + 4 * h ^ 2)) • tfim2w0 J h)
      ∧ tfim2v0 J h ⬝ᵥ tfim2v1 = 0 ∧ tfim2v0 J h ⬝ᵥ tfim2w1 = 0
      ∧ tfim2v0 J h ⬝ᵥ tfim2w0 J h = 0 ∧ tfim2v1 ⬝ᵥ tfim2w1 = 0
      ∧ tfim2v1 ⬝ᵥ tfim2w0 J h = 0 ∧ tfim2w1 ⬝ᵥ tfim2w0 J h = 0 :=
  ⟨⟨tfim2w1_eigen J h, tfim2w0_eigen J h⟩,
    (tfim2_eigs_pairwise_orth J h).1, (tfim2_eigs_pairwise_orth J h).2.1,
    (tfim2_eigs_pairwise_orth J h).2.2.1,
    (tfim2_eigs_pairwise_orth J h).2.2.2.1,
    (tfim2_eigs_pairwise_orth J h).2.2.2.2⟩

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.tfim2w1_eigen
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.tfim2w0_eigen
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.tfim2_eigs_pairwise_orth

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R83.31：n=2 谱完备——特征多项式因子分解与谱枚举收口。 -/
example (J h : ℝ) (hJ : J ≠ 0) (t : ℝ) :
    (t • (1 : Matrix (Fin 4) (Fin 4) ℝ) - tfim2H J h).det
      = (t ^ 2 - J ^ 2) * (t - Real.sqrt (J ^ 2 + 4 * h ^ 2))
        * (t + Real.sqrt (J ^ 2 + 4 * h ^ 2)) :=
  tfim2_charpoly_factorization J h hJ t

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R83.31：谱恰为 {−R, −J, +J, +R}（完备收口）。 -/
example (J h : ℝ) (hJ : J ≠ 0) (t : ℝ) :
    (t • (1 : Matrix (Fin 4) (Fin 4) ℝ) - tfim2H J h).det = 0 ↔
      t = Real.sqrt (J ^ 2 + 4 * h ^ 2)
        ∨ t = -Real.sqrt (J ^ 2 + 4 * h ^ 2) ∨ t = J ∨ t = -J :=
  tfim2_spectrum_complete J h hJ t

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.tfim2H_mul_V
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.tfim2V_transpose_mul_V
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.tfim2V_nonsing
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.tfim2_charpoly_factorization
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.tfim2_spectrum_complete

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R83.39 L1：恒等式 (i)——交换子 `[H, X_s] = −2h • (X_s Z_s)`
（复形式 `[H, X_s] = 2ih • Y_s` 的实载体），两 site。 -/
example (J h : ℝ) :
    tfim2H J h * tfim2pX0 - tfim2pX0 * tfim2H J h = (-2 * h) • (tfim2pX0 * tfim2pZ0)
      ∧ tfim2H J h * tfim2pX1 - tfim2pX1 * tfim2H J h
        = (-2 * h) • (tfim2pX1 * tfim2pZ1) :=
  ⟨tfim2_comm_X0 J h, tfim2_comm_X1 J h⟩

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R83.39 L1：恒等式 (ii)——双交换子 `[X_s, [H, X_s]] = −4h • Z_s`。 -/
example (J h : ℝ) :
    tfim2pX0 * (tfim2H J h * tfim2pX0 - tfim2pX0 * tfim2H J h)
      - (tfim2H J h * tfim2pX0 - tfim2pX0 * tfim2H J h) * tfim2pX0
      = (-4 * h) • tfim2pZ0 :=
  tfim2_doubleComm_X0 J h

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R83.39 L1：η 恒等式——`|⟨v₀|X₀Z₀|v₁⟩| = δ₀/|2h|·|⟨v₀|X₀|v₁⟩|`
（R83.38 的 `|η_s| = δ₀ a_s/(2h)`）。 -/
example (J h : ℝ) (hh : h ≠ 0) :
    |tfim2v0 J h ⬝ᵥ ((tfim2pX0 * tfim2pZ0) *ᵥ tfim2v1)|
      = (Real.sqrt (J ^ 2 + 4 * h ^ 2) - J) / |2 * h|
        * |tfim2v0 J h ⬝ᵥ (tfim2pX0 *ᵥ tfim2v1)|
      ∧ |tfim2v0 J h ⬝ᵥ ((tfim2pX1 * tfim2pZ1) *ᵥ tfim2v1)|
      = (Real.sqrt (J ^ 2 + 4 * h ^ 2) - J) / |2 * h|
        * |tfim2v0 J h ⬝ᵥ (tfim2pX1 *ᵥ tfim2v1)| :=
  ⟨tfim2_eta_abs_X0 J h hh, tfim2_eta_abs_X1 J h hh⟩

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.tfim2_comm_X0
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.tfim2_comm_X1
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.tfim2_doubleComm_X0
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.tfim2_doubleComm_X1
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.commutator_eigvec_dot
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.tfim2_eta_eq_X0
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.tfim2_eta_eq_X1
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.tfim2_eta_abs_X0
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.tfim2_eta_abs_X1

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R83.40 L1b：Z 期望推论 `2h·⟨Z_s⟩ = λ‖v‖² − ⟨X_s H X_s⟩`（两 site）。 -/
example (J h : ℝ) {v : Fin 4 → ℝ} {μ : ℝ}
    (e : tfim2H J h *ᵥ v = μ • v) :
    2 * h * (v ⬝ᵥ (tfim2pZ0 *ᵥ v))
      = μ * (v ⬝ᵥ v) - v ⬝ᵥ ((tfim2pX0 * tfim2H J h * tfim2pX0) *ᵥ v)
      ∧ 2 * h * (v ⬝ᵥ (tfim2pZ1 *ᵥ v))
      = μ * (v ⬝ᵥ v) - v ⬝ᵥ ((tfim2pX1 * tfim2H J h * tfim2pX1) *ᵥ v) :=
  ⟨tfim2_Z0_expectation_eq J h e, tfim2_Z1_expectation_eq J h e⟩

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R83.40 L1b：ΔZ 差分形式（两 site）——激发带求和规则的算符形式。 -/
example (J h : ℝ) :
    2 * h * (tfim2v1 ⬝ᵥ (tfim2pZ0 *ᵥ tfim2v1)
        - tfim2v0 J h ⬝ᵥ (tfim2pZ0 *ᵥ tfim2v0 J h))
      = ((-J) * (tfim2v1 ⬝ᵥ tfim2v1)
          - (-Real.sqrt (J ^ 2 + 4 * h ^ 2))
            * (tfim2v0 J h ⬝ᵥ tfim2v0 J h))
        - (tfim2v1 ⬝ᵥ ((tfim2pX0 * tfim2H J h * tfim2pX0) *ᵥ tfim2v1)
            - tfim2v0 J h
              ⬝ᵥ ((tfim2pX0 * tfim2H J h * tfim2pX0) *ᵥ tfim2v0 J h)) :=
  tfim2_DeltaZ0_eq J h

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.tfim2_Z0_expectation_eq
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.tfim2_Z1_expectation_eq
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.tfim2_DeltaZ0_eq
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.tfim2_DeltaZ1_eq

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R83.41 L2-①：2×2 块 pencil 广义特征值闭式（条件形式）。 -/
example (g m c c' : ℝ) (h1 : m + c ≠ 0) (h2 : m - c ≠ 0) (t : ℝ) :
    (blockPencilG g c' - t • blockPencilM m c).det = 0
      ↔ t = (g + c') / (m + c) ∨ t = (g - c') / (m - c) :=
  blockPencil_eigs_iff g m c c' h1 h2 t

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R83.41 L2-①：主形式锚点（R83.38 主恒等式的载体）。 -/
example (g m c c' : ℝ) (h2 : m - c ≠ 0) :
    (3 / 2 - (g - c') / (m - c)) * (m - c)
      = (3 / 2) * (m - c) - (g - c') :=
  blockPencil_dev_eq g m c c' h2

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.blockPencil_det_factor
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.blockPencil_eigs_iff
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.blockPencil_dev_eq

/-- R83.42 L2-② 组件：sech 四阶界。 -/
example (t : ℝ) (ht : |t| ≤ 1) :
    1 / Real.cosh t ≤ 1 - t ^ 2 / 2 + 7 * t ^ 4 / 24 :=
  QuantumAlgorithmResearch.GibbsParentHamiltonian.sech_le_one_sub_half_add_fourth ht

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
example (u : ℝ) (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ 1 - Real.exp (-u) :=
  QuantumAlgorithmResearch.GibbsParentHamiltonian.one_sub_exp_neg_ge_half hu

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.sech_le_one_sub_half_add_fourth
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.one_sub_exp_neg_ge_half

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R83.43 L2-②b 组件：sech 下界 `sech t ≥ 1 − t²/2`（对一切 t）。 -/
example (t : ℝ) : 1 - t ^ 2 / 2 ≤ 1 / Real.cosh t :=
  QuantumAlgorithmResearch.GibbsParentHamiltonian.sech_ge_one_sub_half t

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.sech_ge_one_sub_half

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R83.44 L2-②b：X-括号显式四阶界。 -/
example (t : ℝ) (ht : |t| ≤ 1) :
    |Real.exp (-t ^ 2) * (1 - Real.exp (-t ^ 2))
      - 2 * Real.exp (-2 * t ^ 2) * (1 - 1 / Real.cosh t)|
      ≤ 19 / 12 * t ^ 4 :=
  QuantumAlgorithmResearch.GibbsParentHamiltonian.exp_bracket_abs_le ht

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.exp_bracket_abs_le

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R83.45 L2-②b：dev 条件展开定理（条件形式）。 -/
example {t S D E m c c' : ℝ} (ht : |t| ≤ 1) (hS : 0 < S)
    (hmc : m - c = 2 * S * Real.cosh t
      * (Real.exp (-t ^ 2) - Real.exp (-2 * t ^ 2)))
    (hmaster : 3 / 2 * (m - c) - (m - c')
      = D / 2 + 2 * E + S * Real.cosh t
        * (Real.exp (-t ^ 2) * (1 - Real.exp (-t ^ 2))
          - 2 * Real.exp (-2 * t ^ 2) * (1 - 1 / Real.cosh t)))
    (hmc0 : m - c ≠ 0) :
    |3 / 2 - (m - c') / (m - c) - (D / 2 + 2 * E) / (m - c)|
      ≤ 19 / 24 * Real.exp 2 * t ^ 2 :=
  QuantumAlgorithmResearch.GibbsParentHamiltonian.dev_bracket_error_le
    ht hS hmc hmaster hmc0

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.dev_bracket_error_le

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
/-- R83.62：c₀ 闭式的端-内算术（机制链最后一环的有限陈述）。 -/
example (n : ℕ) (hn : 2 ≤ n) (σ : ℝ) :
    (2 / (n : ℝ)) * ((1 / 4 + 1 / 4) * (σ * 2)
        + ((n : ℝ) - 2) * ((-σ * 2) / 16))
      = σ * ((10 : ℝ) - (n : ℝ)) / (4 * (n : ℝ)) :=
  QuantumAlgorithmResearch.GibbsParentHamiltonian.c0_ends_interiors n hn σ

open QuantumAlgorithmResearch.GibbsParentHamiltonian in
example (n : ℕ) (hn : 2 ≤ n) (hσ : (1:ℝ) ≠ 0) :
    (2 / (n : ℝ)) * ((1 / 4 + 1 / 4) * ((1:ℝ) * 2)
        + ((n : ℝ) - 2) * ((-(1:ℝ) * 2) / 16)) = 0 ↔ n = 10 :=
  QuantumAlgorithmResearch.GibbsParentHamiltonian.c0_zero_iff hn hσ

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.c0_ends_interiors
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.c0_zero_iff

/- Strict consumers of the Gaussian source bridge and physical covariance API.
The containing regression file must import GaussianPhysicalCovariance. -/
section GaussianPhysicalCovarianceConsumers

open MeasureTheory
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open scoped BigOperators

-- Arbitrary complex amplitude; the input time is -t and the output time is t.
example (D : ℕ) (lam : Fin D → ℝ) (β t : ℝ) (i j : Fin D)
    (z : ℂ) (X : Operator D) :
    parentFactor (gibbsDiag lam β)
        (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (lam i - lam j) t • (z • matUnit i j (1 : ℂ))) X =
      bohrEvolution lam t
        (parentFactor (gibbsDiag lam β) (z • matUnit i j (1 : ℂ))
          (bohrEvolution lam (-t) X)) := by
  exact parentFactor_bohrPhase_smul_matUnit lam β t i j z X

-- Three proposals with different component counts; no injectivity or reality
-- assumption is imposed on their frequencies, matrix units, or coefficients.
example (D : ℕ) (lam : Fin D → ℝ) (β : ℝ)
    (row col : (p : Fin 3) → Fin (p.val + 2) → Fin D)
    (coeff : (p : Fin 3) → Fin (p.val + 2) → ℂ) (X : Operator D) :
    ((∑ p : Fin 3, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag lam β)
        (matrixUnitBohrFrequencies lam (row p) (col p))
        (matrixUnitBohrFamily (row p) (col p) (coeff p)) X).re) =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * ∫ t : ℝ, ∑ p : Fin 3,
        (dllGaussianPlainForm β (gibbsDiag lam β)
          (matrixUnitBohrFrequencies lam (row p) (col p))
          (matrixUnitBohrFamily (row p) (col p) (coeff p))
          (bohrEvolution lam (-t) X)).re ∂ckgPhaseMeasure β) ∧
    ((∑ p : Fin 3, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (gibbsDiag lam β)
        (matrixUnitBohrFrequencies lam (row p) (col p))
        (matrixUnitBohrFamily (row p) (col p) (coeff p)) X).re) =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * ∫ t : ℝ, ∑ p : Fin 3,
        (dllGaussianDampedForm β (gibbsDiag lam β)
          (matrixUnitBohrFrequencies lam (row p) (col p))
          (matrixUnitBohrFamily (row p) (col p) (coeff p))
          (bohrEvolution lam (-t) X)).re ∂ckgPhaseMeasure β) := by
  constructor
  · exact sum_ckgSourcePlainForm_matrixUnits_re_eq_evolvedGaussianAverage
      (P := Fin 3) (J := fun p : Fin 3 => Fin (p.val + 2)) lam β row col coeff X
  · exact sum_ckgSourceDampedForm_matrixUnits_re_eq_evolvedGaussianAverage
      (P := Fin 3) (J := fun p : Fin 3 => Fin (p.val + 2)) lam β row col coeff X

-- The only comparison premise concerns the complete proposal sum for every Y.
-- This consumer does not assert or manufacture that premise for any model.
example (D : ℕ) (P : Type*) [Fintype P] (J : P → Type*) [∀ p, Fintype (J p)]
    (lam : Fin D → ℝ) (β c : ℝ) (row col : (p : P) → J p → Fin D)
    (coeff : (p : P) → J p → ℂ)
    (hcmp : ∀ Y : Operator D,
      (∑ p : P, (dllGaussianDampedForm β (gibbsDiag lam β)
        (matrixUnitBohrFrequencies lam (row p) (col p))
        (matrixUnitBohrFamily (row p) (col p) (coeff p)) Y).re) ≤
      c * ∑ p : P, (dllGaussianPlainForm β (gibbsDiag lam β)
        (matrixUnitBohrFrequencies lam (row p) (col p))
        (matrixUnitBohrFamily (row p) (col p) (coeff p)) Y).re)
    (X : Operator D) :
    (∑ p : P, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (gibbsDiag lam β)
      (matrixUnitBohrFrequencies lam (row p) (col p))
      (matrixUnitBohrFamily (row p) (col p) (coeff p)) X).re) ≤
    c * ∑ p : P, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag lam β)
      (matrixUnitBohrFrequencies lam (row p) (col p))
      (matrixUnitBohrFamily (row p) (col p) (coeff p)) X).re := by
  exact ckgSource_comparison_of_dllGaussian_complete_proposal_comparison
    (P := P) (J := J) lam β c row col coeff hcmp X

end GaussianPhysicalCovarianceConsumers

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.sum_ckgSourceDampedForm_matrixUnits_re_eq_evolvedGaussianAverage
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.ckgSource_comparison_of_dllGaussian_complete_proposal_comparison
