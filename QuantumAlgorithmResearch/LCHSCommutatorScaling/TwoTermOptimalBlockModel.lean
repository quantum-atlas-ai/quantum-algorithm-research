import QuantumAlgorithmResearch.LCHSCommutatorScaling.PointwiseWindow
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGramDefs
set_option backward.isDefEq.respectTransparency false
/-!
# Two-Term Optimal Success Block, Perturbation Stability, and Conditional Coherent-Read Model

This module defines the scalar parameters, preparation amplitudes, and four-branch
conditional coherent-read weights from Sections 3, 4, and 5 of
`mathematical-notes.tex`
(`\section{Direct filtering, coarse Trotter steps, and error transport}`,
`\section{The alternative two-term optimal success block}`, and
`\section{Conditional coherent-read extension versus a paid explicit list}`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-- Unitary-branch radius `r = √(1 + d²) = √(c² + h²)` on the unit hyperboloid
(`mathematical-notes.tex`, line 200). -/
def twoTermUnitRadius (d : ℝ) : ℝ :=
  Real.sqrt (1 + d ^ 2)

/-- Optimal two-term block normalization `R = r + |d| = sharpGramRadius d`
(`mathematical-notes.tex`, line 201). -/
def twoTermBlockRadius (d : ℝ) : ℝ :=
  Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d

/-- Preparation amplitude `√(r / R)` for the unitary branch `U = (c I + i h P) / r`
in the two-term optimal block (`mathematical-notes.tex`, line 209). -/
def twoTermPrepWeightU (d : ℝ) : ℝ :=
  Real.sqrt (twoTermUnitRadius d / twoTermBlockRadius d)

/-- Preparation amplitude `√(|d| / R)` for the Hermitian involution branch `s Q`
in the two-term optimal block (`mathematical-notes.tex`, line 209). -/
def twoTermPrepWeightQ (d : ℝ) : ℝ :=
  Real.sqrt (|d| / twoTermBlockRadius d)

/-- Four nonnegative branch weights `(r, |d|, (α - (r + |d|)) / 2, (α - (r + |d|)) / 2)`
for the conditional coherent-read extension (`mathematical-notes.tex`, line 270). -/
def conditionalReadWeights (r d α : ℝ) : Fin 4 → ℝ :=
  ![r, |d|, (α - (r + |d|)) / 2, (α - (r + |d|)) / 2]

/-- SELECT branch signs `(+1, +1, +1, -1)` for `(U_j, sgn(d_j) Z, +I, -I)`
(`mathematical-notes.tex`, line 272). -/
def conditionalReadSigns : Fin 4 → ℝ :=
  ![1, 1, 1, -1]

/-- Sector condition bound `κ_* = √((w_min + a) / (w_min - a))` for `w_min > a > 0`
in the conditional coherent-read extension (`mathematical-notes.tex`, line 266). -/
def oscillatoryKappaStar (a w_min : ℝ) : ℝ :=
  Real.sqrt ((w_min + a) / (w_min - a))

end QuantumAlgorithmResearch.LCHSCommutatorScaling
