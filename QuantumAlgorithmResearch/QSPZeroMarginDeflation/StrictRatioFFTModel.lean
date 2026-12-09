module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictGramFFTModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! Original-input zero-floor FOUR-transform ratio producer. The comparison
outer R is never a program argument. The first three actual transforms supply
u/profile/half, then u*exp(-conj half)/sqrt M supplies the actual fourth.
These exact real/complex objects are not a finite-bit or phase-factor claim. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

structure StrictRatioFFTExecution (k : ℕ) where
  inputValues : Fin (2 ^ k) → ℂ
  profileValues : Fin (2 ^ k) → ℂ
  halfValues : Fin (2 ^ k) → ℂ
  ratioValues : Fin (2 ^ k) → ℂ
  coefficients : Fin (2 ^ k) → ℂ

/-- No old fourth transform or supplied factor is run to obtain these values. -/
def strictRatioFFTExecutionRun {d : ℕ} (p : Fin (d + 1) → ℂ) (k : ℕ) : StrictRatioFFTExecution k :=
  let M := generalFloorScale p
  let first := Qatlib.Concepts.LaurentPolys.ProfileFftBound.radixTwoPositiveFourier k (generalFloorInputBins p k)
  let profile := fun j => (((1 - Complex.normSq (first.1 j)) / M : ℝ) : ℂ)
  let half := (sampleHalfProjectionRun k (fun j => ((Real.log (profile j).re : ℝ) : ℂ))).1
  let values := fun j => first.1 j * Complex.exp (-star (half j)) / ((Real.sqrt M : ℝ) : ℂ)
  let fourth := Qatlib.Concepts.LaurentPolys.ProfileFftBound.radixTwoNormalisedFourier k values
  ⟨first.1, profile, half, values, fourth.1⟩

def strictRatioFFTOmega (k : ℕ) : ℂ :=
  Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)

/-- Fully constrained analysis factor; not an actual producer input. -/
def strictRatioOuterSpec {d : ℕ} (p : Fin (d + 1) → ℂ) (R : Polynomial ℂ) : Prop :=
  R.natDegree ≤ d ∧ 0 < (R.eval 0).re ∧ (R.eval 0).im = 0 ∧
  (∀ z : ℂ, ‖z‖ ≤ 1 → R.eval z ≠ 0) ∧
  (∀ z : ℂ, ‖z‖ = 1 → gramCauchyAnnulusProfile p 0 z = ((‖R.eval z‖ ^ 2 : ℝ) : ℂ)) ∧
  (∀ z : ℂ, ‖z‖ ≤ 1 → Complex.exp (hermitianLogSeries (generalFloorProfile p 0) z) = R.eval z)

/-- Actual reflected outer denominator, analytic away from zero and its roots. -/
def strictRatioFFTFunction {d : ℕ} (p : Fin (d + 1) → ℂ) (R : Polynomial ℂ) (ζ : ℂ) : ℂ :=
  (generalFloorInput p).eval ζ /
    (((Real.sqrt (generalFloorScale p) : ℝ) : ℂ) * (R.map (starRingEnd ℂ)).eval ζ⁻¹)

def strictRatioFFTFourier {d : ℕ} (p : Fin (d + 1) → ℂ) (R : Polynomial ℂ) (n : ℤ) : ℂ :=
  fourierCoeff (T := 2 * Real.pi)
    (fun θ : AddCircle (2 * Real.pi) => strictRatioFFTFunction p R (θ.toCircle : ℂ)) n

def strictRatioFFTNormBound {d : ℕ} (p : Fin (d + 1) → ℂ) (δ : ℝ) : ℝ :=
  32 * generalFloorScale p / δ

/-- Log alias budget of the unchanged eta=0 profile, at the promised margin. -/
def strictRatioFFTErrorBound (d : ℕ) (M δ : ℝ) (k : ℕ) : ℝ :=
  gramCauchyFFTErrorBound d M δ k

def strictRatioFFTSampleBound (d : ℕ) (M δ ε : ℝ) : ℝ :=
  65536 * (d : ℝ) / Real.sqrt δ *
    (1 + Real.log (2048 * ((d + 1 : ℕ) : ℝ) * M / (δ ^ 2 * ε)))

/-- Literal Laurent coefficients beta_0..beta_(2d), with frequency j-d. -/
def strictRatioLaurentInput (d : ℕ) (β : Fin (2 * d + 1) → ℂ) (ζ : ℂ) : ℂ :=
  ζ ^ (-(d : ℤ)) * (generalFloorInput β).eval ζ

def strictRatioLaurentFunction (d : ℕ) (β : Fin (2 * d + 1) → ℂ)
    (R : Polynomial ℂ) (ζ : ℂ) : ℂ :=
  ζ ^ (-(d : ℤ)) * strictRatioFFTFunction β R ζ

def strictRatioLaurentFourier (d : ℕ) (β : Fin (2 * d + 1) → ℂ)
    (R : Polynomial ℂ) (n : ℤ) : ℂ :=
  fourierCoeff (T := 2 * Real.pi)
    (fun θ : AddCircle (2 * Real.pi) => strictRatioLaurentFunction d β R (θ.toCircle : ℂ)) n

/-- Select shifted coordinates from the SAME fourth-transform array. -/
def strictRatioLaurentOutput (d k : ℕ) (β : Fin (2 * d + 1) → ℂ) : Fin (d + 1) → ℂ :=
  let run := strictRatioFFTExecutionRun β k
  fun l => run.coefficients (Fin.ofNat (2 ^ k) (l.val + d))

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
