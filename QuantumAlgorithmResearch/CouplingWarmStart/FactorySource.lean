import QuantumAlgorithmResearch.CouplingWarmStart.FactoryInstrument
import QuantumAlgorithmResearch.CouplingWarmStart.MixedAverage
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs

/-! The unconditional finite-retry density is explicitly relabeled from Bool
to the source environment Fin 2. This connects its density error to actual
full-register repeated calls. FactoryNativeAttempt connects the literal full
native word and all measured retries to this environment. Full execution and
reset/host resource correspondence remain separate obligations. -/
namespace QuantumAlgorithmResearch.CouplingWarmStart

open Matrix
open scoped BigOperators ComplexOrder
set_option autoImplicit false

/-- A basis relabeling of the factory output, not a physical preparation oracle. -/
noncomputable def factoryEnvironment (h : ℕ) (A : Bool → ℕ) (L : ℕ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (factoryRetryDensity h A L).submatrix boolEquivFin2.symm boolEquivFin2.symm

/-- The environment consumed by the source is the actual fresh/reset program
output, with only its basis relabeled. -/
theorem factoryEnvironment_eq_program (h : ℕ) (A : Bool → ℕ) (L : ℕ) :
    factoryEnvironment h A L =
      (factoryRetryProgram h A L (outerProduct (Qatlib.Foundations.PureStateMath.Ket (factoryZero h)))).submatrix
        boolEquivFin2.symm boolEquivFin2.symm := by
  rw [factoryRetryProgram_output]
  rfl

theorem factoryEnvironment_pos (h : ℕ) (A : Bool → ℕ) (L : ℕ) :
    (factoryEnvironment h A L).PosSemidef :=
  (factoryRetryDensity_pos h A L).submatrix _

theorem factoryEnvironment_trace (h : ℕ) (A : Bool → ℕ) (L : ℕ) :
    Matrix.trace (factoryEnvironment h A L) = 1 := by
  calc
    _ = Matrix.trace (factoryRetryDensity h A L) :=
      boolEquivFin2.symm.sum_comp (fun b => factoryRetryDensity h A L b b)
    _ = 1 := factoryRetryDensity_trace h A L

/-- No attempts means the actual ordinary zero fallback. -/
theorem factoryEnvironment_zero (h : ℕ) (A : Bool → ℕ) :
    factoryEnvironment h A 0 = outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [factoryEnvironment, factoryRetryDensity, Matrix.submatrix_apply,
      outerProduct, Qatlib.Foundations.PureStateMath.Ket, boolEquivFin2]

/-- The source-level factory output is a valid physical environment for every
threshold and retry count, including zero mass and zero attempts. -/
noncomputable def hcFactoryChannel {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 0 < n) (h : ℕ) (A : Bool → ℕ) (L : ℕ) :
    CPTPMap (Reg n) (Reg n) :=
  hcMixedAverageChannel G (factoryEnvironment h A L)
    (factoryEnvironment_pos h A L) (factoryEnvironment_trace h A L) hn

/-- A literal consumer for the matrix produced above. Only the remaining
quantitative environment error is an input; positivity and trace are proved. -/
theorem hcFactoryRun_error {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (h : ℕ) (A : Bool → ℕ) (L : ℕ)
    (q : Fin 2 → ℂ) (hq : Qatlib.Foundations.PureStateMath.Normalized q) (δ : ℝ) (m : ℕ)
    (henv : Matrix.traceNorm (factoryEnvironment h A L - outerProduct q) / 2 ≤ δ)
    (ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : ρ.PosSemidef) (htρ : Matrix.trace ρ = 1) :
    Matrix.traceNorm
      ((hcFullRun (fun _ => hcFactoryChannel G hn h A L) m).map ρ -
        (hcFullRun (fun _ => hcFullAverageChannel G q hq hn) m).map ρ) / 2 ≤
      (m : ℝ) * δ :=
  hcMixedAverageRun_error G hn (fun _ => factoryEnvironment h A L)
    (fun _ => factoryEnvironment_pos h A L) (fun _ => factoryEnvironment_trace h A L)
    q hq δ m (fun _ _ => henv) ρ hρ htρ

end QuantumAlgorithmResearch.CouplingWarmStart
