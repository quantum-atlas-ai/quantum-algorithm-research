import QuantumAlgorithmResearch.TrotterDissipation.StructuredLCHSConsumer
import QuantumAlgorithmResearch.TrotterDissipation.DarkState
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGram
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGramDefs
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath

/-!
The imported structured target is identified with the original dissipative
evolution, rather than a replacement polynomial or a supplied decay certificate.
Its exact norm gives exponential stability and the original G41 obstruction
then rules out dark states. The same physical Pauli target consumes the new
total-output compatibility theorem to retain the original all-input success
semantics and the time-independent probability 1/16.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Tests.TrotterStructuredIntegration

open Matrix QuantumAlgorithmResearch.LCHSCommutatorScaling QuantumAlgorithmResearch.TrotterDissipation
open scoped Matrix.Norms.L2Operator

-- This representation bridge needs no Hermitian, positivity, anticommutation,
-- or nonempty-register hypothesis.
theorem physical_matches_dissipative {I : Type} [Fintype I] [DecidableEq I]
    (P Q : Matrix I I ℂ) (a ω t : ℝ) :
    (physicalEvolutionEquiv P Q a ω t).toContinuousLinearMap =
      dissipativeEvolution (ω • P) (a • (1 - Q)) t := by
  have hgen : -(a : ℂ) • (1 : Matrix I I ℂ) + Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator P Q a ω =
      Complex.I • (ω • P) - a • (1 - Q) := by
    ext i j
    simp only [Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  rw [physicalEvolutionEquiv_toCLM]
  simp only [physicalEvolution, dissipativeEvolution, hgen]

-- Independent public type for the representation bridge, including zero spaces.
example : ∀ {I : Type} [Fintype I] [DecidableEq I]
    (P Q : Matrix I I ℂ) (a ω t : ℝ),
    (physicalEvolutionEquiv P Q a ω t).toContinuousLinearMap =
      dissipativeEvolution (ω • P) (a • (1 - Q)) t :=
  @physical_matches_dissipative

theorem structured_decay_envelope {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (P Q : Matrix I I ℂ) (a ω ν : ℝ)
    (hPh : P.IsHermitian) (hQh : Q.IsHermitian)
    (hP : P * P = 1) (hQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (ha : 0 < a) (haω : a < ω) (hν : 0 < ν) (hsq : ν ^ 2 = ω ^ 2 - a ^ 2)
    (t : ℝ) :
    ‖dissipativeEvolution (ω • P) (a • (1 - Q)) t‖ ≤
      ((ω + a) / ν) * Real.exp (-a * t) := by
  have hg := structured_lchs_success I P Q a ω ν t
    hPh hQh hP hQ hPQ ha haω hν hsq
  rw [← physical_matches_dissipative P Q a ω t, hg.2.1]
  calc
    Real.exp (-a * t) * Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius (a * (Real.sin (ν * t) / ν)) ≤
        Real.exp (-a * t) * ((ω + a) / ν) :=
      mul_le_mul_of_nonneg_left (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharp_gram_physical_radius a ω ν t ha haω hν hsq)
        (Real.exp_pos _).le
    _ = ((ω + a) / ν) * Real.exp (-a * t) := mul_comm _ _

-- Explicit fixed-operator constants C=(omega+a)/nu and mu=a; no assumed
-- stability certificate is passed to the structured-exponential theorem.
theorem structured_stability_and_no_dark {I : Type} [Fintype I] [DecidableEq I]
    [Nonempty I] (P Q : Matrix I I ℂ) (a ω ν : ℝ)
    (hPh : P.IsHermitian) (hQh : Q.IsHermitian)
    (hP : P * P = 1) (hQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (ha : 0 < a) (haω : a < ω) (hν : 0 < ν) (hsq : ν ^ 2 = ω ^ 2 - a ^ 2) :
    ExponentiallyStable (ω • P) (a • (1 - Q)) ∧
      ¬ HasDarkState (ω • P) (a • (1 - Q)) := by
  have hω : 0 < ω := ha.trans haω
  have hνle : ν ≤ ω + a := by nlinarith [sq_pos_of_pos ha]
  have hC : 1 ≤ (ω + a) / ν := (le_div_iff₀ hν).mpr (by simpa using hνle)
  have hstable : ExponentiallyStable (ω • P) (a • (1 - Q)) := by
    refine ⟨(ω + a) / ν, a, hC, ha, ?_⟩
    intro t _
    exact structured_decay_envelope P Q a ω ν hPh hQh hP hQ hPQ ha haω hν hsq t
  exact ⟨hstable, exponentiallyStable_no_darkState _ _ hstable⟩

private theorem x_hermitian : PauliX.IsHermitian :=
  permMatrix_conjTranspose Bool.not_not

private theorem z_hermitian : PauliZ.IsHermitian := pauliZ_conjTranspose

private theorem x_square : PauliX * PauliX = 1 := by
  ext i j
  cases i <;> cases j <;>
    norm_num [PauliX, permMatrix, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]

private theorem xz_anticommute : PauliX * PauliZ = -(PauliZ * PauliX) := by
  ext i j
  cases i <;> cases j <;>
    norm_num [PauliX, permMatrix, PauliZ, Matrix.mul_apply, Fintype.sum_bool]

-- Both success predicates are consumed together: the imported G101 conclusion
-- uses TotalPureOutput, while this conclusion uses the original all-input model.
theorem pauli_canonical_original_success (t : ℝ) :
    let M := physicalEvolutionEquiv PauliX PauliZ 3 5 t
    let R := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius (3 * (Real.sin (4 * t) / 4))
    let K := fun _ : Unit => optimalBranch M
    M.toContinuousLinearMap = dissipativeEvolution ((5 : ℝ) • PauliX)
        ((3 : ℝ) • (1 - PauliZ)) t ∧
    HasPureSuccessOutput M K ∧ TraceContractive K ∧ UniformSuccess K (1 / 16) ∧
    optimalBranch M = (R⁻¹ : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep PauliX PauliZ 3 5 (Real.cos (4 * t)) (Real.sin (4 * t) / 4)) := by
  have hg := structured_lchs_success Bool PauliX PauliZ 3 5 4 t
    x_hermitian z_hermitian x_square pauliZ_mul_self xz_anticommute
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨physical_matches_dissipative _ _ _ _ _,
    (pureSuccessOutput_iff_totalPureOutput _ _).mpr hg.2.2.2.2.2.1,
    hg.2.2.2.2.2.2.1, ?_, hg.2.2.2.2.2.2.2.2.2⟩
  simpa only [show (((5 + 3 : ℝ) / 4)⁻¹) ^ 4 = 1 / 16 by norm_num] using
    hg.2.2.2.2.2.2.2.2.1

-- The same physical target, without changing its common attenuation, is stable
-- and therefore has no dark H eigenvector in the original loss kernel.
example : ExponentiallyStable ((5 : ℝ) • PauliX) ((3 : ℝ) • (1 - PauliZ)) ∧
    ¬ HasDarkState ((5 : ℝ) • PauliX) ((3 : ℝ) • (1 - PauliZ)) :=
  structured_stability_and_no_dark PauliX PauliZ 3 5 4
    x_hermitian z_hermitian x_square pauliZ_mul_self xz_anticommute
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example (t : ℝ) :
    ‖dissipativeEvolution ((5 : ℝ) • PauliX) ((3 : ℝ) • (1 - PauliZ)) t‖ ≤
      2 * Real.exp (-3 * t) := by
  simpa only [show (5 + 3 : ℝ) / 4 = 2 by norm_num] using
    structured_decay_envelope PauliX PauliZ 3 5 4
      x_hermitian z_hermitian x_square pauliZ_mul_self xz_anticommute
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) t

#print axioms physical_matches_dissipative
#print axioms structured_decay_envelope
#print axioms structured_stability_and_no_dark
#print axioms pauli_canonical_original_success

end Qatlib.Tests.TrotterStructuredIntegration
