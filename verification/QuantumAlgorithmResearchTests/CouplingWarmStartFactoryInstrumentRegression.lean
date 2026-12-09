import QuantumAlgorithmResearch.CouplingWarmStart.FactorySource
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.InstrumentCore.PovmBridge
open Qatlib.Concepts.CopyEvolution.Discriminate

open scoped BigOperators Kronecker ComplexOrder
set_option autoImplicit false

/-! Independent source-level instrument consumers. No native reset executor, append/trace
width, or initialization ledger is certified. -/
namespace IndependentResetAudit
open QuantumAlgorithmResearch.CouplingWarmStart Matrix

private theorem discard_append {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (X : Matrix I I ℂ) (ρ : Matrix J J ℂ) :
    Matrix.traceLeft (X ⊗ₖ ρ) = Matrix.trace X • ρ := by
  ext i j
  simp [Matrix.traceLeft, Matrix.kroneckerMap_apply, Matrix.trace, Finset.sum_mul]

set_option maxHeartbeats 300000

/-- In particular an off-diagonal or otherwise trace-zero input must give
zero, rather than a normalized zero state. -/
theorem no_attempts_trace_weighted (h : ℕ) (A : Bool → ℕ)
    (X : Matrix (FactoryBasis h) (FactoryBasis h) ℂ) :
    factoryRetryProgram h A 0 X = Matrix.trace X • outerProduct (Qatlib.Foundations.PureStateMath.Ket false) := by
  change Matrix.traceLeft (X ⊗ₖ outerProduct (Qatlib.Foundations.PureStateMath.Ket false)) = _
  exact discard_append X _

private def thresholds : Bool → ℕ := fun b => if b then 1 else 0

private theorem unprepare_zero : factoryUnprepareGate 0 = 1 := by
  ext ⟨⟨b,x⟩,f⟩ ⟨⟨c,y⟩,g⟩
  have hxy : x = y := Subsingleton.elim _ _
  subst y
  cases b <;> cases c <;> cases f <;> cases g <;>
    simp [factoryUnprepareGate, HadamardN, Matrix.kroneckerMap_apply]

private theorem prepare_changed_flag (z : FactoryBasis 0) :
    ApplyGate (factoryPrepareGate 0)
      (Qatlib.Foundations.PureStateMath.Ket ((false, ZeroStr 0), true)) z =
      if z.2 = true then (Real.sqrt 2 : ℂ)⁻¹ else 0 := by
  simp only [ApplyGate, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [factoryPrepareGate, Matrix.kroneckerMap_apply, HadamardN,
    Hadamard, Matrix.one_apply]

private theorem attempt_changed_flag (z : FactoryBasis 0) :
    ApplyGate (factoryAttemptGate 0 thresholds)
      (Qatlib.Foundations.PureStateMath.Ket ((false, ZeroStr 0), true)) z =
      if z.2 = !z.1.1 then (Real.sqrt 2 : ℂ)⁻¹ else 0 := by
  simp only [factoryAttemptGate, unprepare_zero, Matrix.one_mul,
    ApplyGate]
  rw [← Matrix.mulVec_mulVec]
  change ApplyGate (permMatrix (factoryComparator 0 thresholds))
    (ApplyGate (factoryPrepareGate 0)
      (Qatlib.Foundations.PureStateMath.Ket ((false, ZeroStr 0), true))) z = _
  rw [applyGate_permMatrix (factoryComparator_involutive 0 thresholds), prepare_changed_flag]
  rcases z with ⟨⟨b,x⟩,f⟩
  cases b <;> cases f <;> simp [factoryComparator, thresholds, bitVecEquiv]

/-- Changing the initial flag changes the actual branch outcome: unlike the
ordinary zero-bank run, this input produces the pure zero output. -/
theorem changed_initial_flag_returns_zero :
    factoryRetryProgram 0 thresholds 1
      (outerProduct (Qatlib.Foundations.PureStateMath.Ket ((false, ZeroStr 0), true))) =
        outerProduct (Qatlib.Foundations.PureStateMath.Ket false) := by
  let input := outerProduct (Qatlib.Foundations.PureStateMath.Ket ((false, ZeroStr 0), true))
  let ψ := ApplyGate (factoryAttemptGate 0 thresholds)
    (Qatlib.Foundations.PureStateMath.Ket ((false, ZeroStr 0), true))
  let output := factoryRetryProgram 0 thresholds 1 input
  have hp : factoryAttemptGate 0 thresholds * input * (factoryAttemptGate 0 thresholds)ᴴ =
      outerProduct ψ := Qatlib.Concepts.InstrumentCore.PovmBridge.conjugate_outerProduct _ _
  have hv (b : Bool) : ((factorySuccessSelection 0) *ᵥ ψ) b =
      if b = false then (Real.sqrt 2 : ℂ)⁻¹ else 0 := by
    rw [factorySuccessSelection_apply]
    dsimp only [ψ]
    rw [attempt_changed_flag]
    cases b <;> simp
  have hoff (b c : Bool) (hbc : b = true ∨ c = true) : output b c = 0 := by
    dsimp only [output]
    rw [factoryRetryProgram]
    simp only [LinearMap.comp_apply, LinearMap.add_apply, MatrixMap.conj,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [hp]
    change (factorySuccessSelection 0 * outerProduct ψ * (factorySuccessSelection 0)ᴴ +
      Matrix.traceLeft
        (Matrix.traceLeft ((factoryFailureProjector 0 * outerProduct ψ * (factoryFailureProjector 0)ᴴ) ⊗ₖ
          outerProduct (Qatlib.Foundations.PureStateMath.Ket (factoryZero 0))) ⊗ₖ
          outerProduct (Qatlib.Foundations.PureStateMath.Ket false))) b c = 0
    rw [Qatlib.Concepts.InstrumentCore.PovmBridge.conjugate_outerProduct]
    rw [discard_append, discard_append]
    simp only [Matrix.add_apply, Matrix.smul_apply]
    change (((factorySuccessSelection 0) *ᵥ ψ) b *
      star (((factorySuccessSelection 0) *ᵥ ψ) c)) + _ = 0
    rw [hv, hv]
    rcases hbc with rfl | rfl <;> simp [outerProduct, Qatlib.Foundations.PureStateMath.Ket]
  have ht : Matrix.trace output = 1 :=
    (factoryRetryProgram_tp 0 thresholds 1 input).trans
      (outerProduct_density (normalized_ket _)).2
  have hzero : output false false = 1 := by
    simpa [Matrix.trace, Fintype.sum_bool, hoff true true (Or.inl rfl)] using ht
  change output = _
  ext b c
  cases b <;> cases c
  · simpa [outerProduct, Qatlib.Foundations.PureStateMath.Ket] using hzero
  · simpa [outerProduct, Qatlib.Foundations.PureStateMath.Ket] using hoff false true (Or.inr rfl)
  · simpa [outerProduct, Qatlib.Foundations.PureStateMath.Ket] using hoff true false (Or.inl rfl)
  · simpa [outerProduct, Qatlib.Foundations.PureStateMath.Ket] using hoff true true (Or.inl rfl)

/-- The ordinary fresh zero input has a different, maximally mixed output. -/
theorem ordinary_initial_flag_is_mixed :
    factoryRetryProgram 0 thresholds 1
      (outerProduct (Qatlib.Foundations.PureStateMath.Ket (factoryZero 0))) =
        (1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ) := by
  have hv (b : Bool) : factorySuccessVector 0 thresholds b =
      if b then (Real.sqrt 2 : ℂ)⁻¹ else 0 := by
    rw [factorySuccessVector_formula 0 thresholds (by intro b; cases b <;> norm_num [thresholds])]
    cases b <;> simp [thresholds]
  have hs : factorySuccessDensity 0 thresholds true true = (1 / 2 : ℂ) := by
    rw [factorySuccessDensity_eq_outer]
    change factorySuccessVector 0 thresholds true * star (factorySuccessVector 0 thresholds true) = _
    rw [hv]
    simpa using inv_sqrt2_mul_self
  have hz (b c : Bool) (hbc : b = false ∨ c = false) :
      factorySuccessDensity 0 thresholds b c = 0 := by
    rw [factorySuccessDensity_eq_outer]
    change factorySuccessVector 0 thresholds b * star (factorySuccessVector 0 thresholds c) = _
    rw [hv, hv]
    rcases hbc with rfl | rfl <;> simp
  have hmass : (factorySuccessMass 0 thresholds : ℂ) = 1 / 2 := by
    rw [← factorySuccessDensity_trace]
    simp [Matrix.trace, hs, hz false false (Or.inl rfl)]
  rw [factoryRetryProgram_output]
  ext b c
  simp only [factoryRetryDensity, Matrix.add_apply, Matrix.smul_apply]
  rw [Complex.ofReal_sub, Complex.ofReal_one, hmass]
  cases b <;> cases c <;>
    norm_num [hs, hz, outerProduct, Qatlib.Foundations.PureStateMath.Ket]

end IndependentResetAudit


open QuantumAlgorithmResearch.CouplingWarmStart Matrix

-- The remaining error refers to the actual fresh/reset program output.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (h : ℕ) (A : Bool → ℕ) (L : ℕ)
    (q : Fin 2 → ℂ) (hq : Qatlib.Foundations.PureStateMath.Normalized q) (δ : ℝ) (m : ℕ)
    (henv : Matrix.traceNorm
      ((factoryRetryProgram h A L (outerProduct (Qatlib.Foundations.PureStateMath.Ket (factoryZero h)))).submatrix
        boolEquivFin2.symm boolEquivFin2.symm - outerProduct q) / 2 ≤ δ)
    (ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : ρ.PosSemidef) (htρ : Matrix.trace ρ = 1) :
    Matrix.traceNorm
      ((hcFullRun (fun _ => hcFactoryChannel G hn h A L) m).map ρ -
        (hcFullRun (fun _ => hcFullAverageChannel G q hq hn) m).map ρ) / 2 ≤
      (m : ℝ) * δ := by
  apply hcFactoryRun_error G hn h A L q hq δ m _ ρ hρ htρ
  simpa only [factoryEnvironment_eq_program] using henv
