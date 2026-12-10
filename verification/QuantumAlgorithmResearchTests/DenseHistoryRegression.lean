import QuantumAlgorithmResearch.DenseHistory.ClockReadout
import QuantumAlgorithmResearch.DenseHistory.AugmentedZeroMode
import QuantumAlgorithmResearch.DenseHistory.ZeroFrequency
import QuantumAlgorithmResearch.DenseHistory.TargetResidual
import QuantumAlgorithmResearch.DenseHistory.DensityEvolution
import QuantumAlgorithmResearch.DenseHistory.SpectralIntegral
import QuantumAlgorithmResearch.DenseHistory.DiagonalReadout
import QuantumAlgorithmResearch.DenseHistory.IsingReadout
import QuantumAlgorithmResearch.DenseHistory.LocalPauliReadout
import QuantumAlgorithmResearch.DenseHistory.CertifiedPauliReadout
import QuantumAlgorithmResearch.DenseHistory.LocalIsingModel
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.PureStateMath

/-! Contract consumers and the guard separating diagonal-clock readout from
off-diagonal clock interference. The helpers do not solve the algorithmic goal. -/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.Elementwise Classical

namespace Qatlib.Tests.DenseHistoryRegression

open QuantumAlgorithmResearch.DenseHistory

/-- Mixed zero and nonzero frequencies keep the linear-duration mass exactly. -/
example (c₀ c₁ : ℂ) (T : ℝ) :
    (∫ t in (0 : ℝ)..T,
      modeSignal (fun j : Fin 2 => if j = 0 then c₀ else c₁)
        (fun j => if j = 0 then (0 : ℝ) else 1) t) =
      (T : ℂ) * c₀ + c₁ * phaseIntegral 1 T := by
  rw [mode_integral_zero_split]
  simp [Fin.sum_univ_two]

/-- The gap controls the oscillatory remainder, even alongside a nonzero zero mode. -/
example (c₀ c₁ : ℂ) (T : ℝ) :
    ‖(∫ t in (0 : ℝ)..T,
      modeSignal (fun j : Fin 2 => if j = 0 then c₀ else c₁)
        (fun j => if j = 0 then (0 : ℝ) else 1) t) - (T : ℂ) * c₀‖ ≤ 2 * ‖c₁‖ := by
  have hgap (j : Fin 2) (hj : (if j = 0 then (0 : ℝ) else 1) ≠ 0) :
      1 ≤ |if j = 0 then (0 : ℝ) else 1| := by
    by_cases hz : j = 0
    · simp [hz] at hj
    · simp [hz]
  have h := mode_integral_oscillatory_bound
    (fun j : Fin 2 => if j = 0 then c₀ else c₁)
    (fun j => if j = 0 then (0 : ℝ) else 1) T 1 (by norm_num) hgap
  simpa only [Fin.sum_univ_two, Fin.isValue, ite_true, ite_false,
    zero_ne_one, one_ne_zero, ↓reduceIte, zero_add, add_zero, div_one] using h

example {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (a z : Bool) (s : S) :
    (localPauliLaw ψ hψ).prob (a,(z,s)) =
      MarginalProbLeft (localMeasuredState a ψ) {(z,s)} / 2 :=
  local_pauli_probability_marginal ψ hψ a z s

example {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (a z : Bool) (s : S) :
    (∑ p : (Bool × S) × E,
      ‖Collapse (localMeasuredState a ψ) ({(z,s)} ×ˢ Finset.univ) p‖ ^ 2) =
        2 * (localPauliLaw ψ hψ).prob (a,(z,s)) :=
  local_pauli_projector_mass ψ hψ a z s

example {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    (z : Bool) (s : S) :
    Projector ({(z,s)} ×ˢ (Finset.univ : Finset E)) =
      TensorGate (Projector {(z,s)}) (1 : Matrix E E ℂ) :=
  local_pauli_projector_tensor z s

example {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (c d ct dt : S → ℝ)
    (τ : ℝ) (hτ : 0 ≤ τ) (hc : ∀ s, |ct s - c s| ≤ τ) (hd : ∀ s, |dt s - d s| ≤ τ) :
    |(localPauliLaw ψ hψ).expect (pauliScore ct dt) -
      (localPauliLaw ψ hψ).expect (pauliScore c d)| ≤ 2 * τ :=
  local_pauli_coefficient_bias ψ hψ c d ct dt τ hτ hc hd

example {S : Type*} [Fintype S] [DecidableEq S] (c d ct dt : S → ℝ) (A τ : ℝ)
    (hA : 0 ≤ A) (hτ : 0 ≤ τ) (hcd : ∀ s, c s ^ 2 + d s ^ 2 ≤ A ^ 2)
    (hc : ∀ s, |ct s - c s| ≤ τ) (hd : ∀ s, |dt s - d s| ≤ τ) (s : S) :
    ct s ^ 2 + dt s ^ 2 ≤ (A + 2 * τ) ^ 2 :=
  pauli_coefficient_radius c d ct dt A τ hA hτ hcd hc hd s

/-- A certified finite table changes only postprocessing. The true integral,
local record and independent product law remain the same. -/
example {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    (base : S × E → ℝ) (field : S → ℝ) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E)))
    (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (ct dt : S → ℝ) (T Δ ε τ : ℝ) (L M : ℕ)
    (hΔ : 0 < Δ) (hgap : ∀ s, Δ ≤ |field s|) (hL : 0 < L) (hM : 0 < M)
    (hε : 0 < ε) (hτ : 0 ≤ τ)
    (hc : ∀ s, |ct s - isingCosCoeff field T s| ≤ τ)
    (hd : ∀ s, |dt s - isingSinCoeff field T s| ≤ τ)
    (hsamples : 8 * (min |T| (1 / Δ) + 2 * τ) ^ 2 ≤ (L : ℝ) * ε ^ 2) :
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin M → Fin L → Bool × (Bool × S) =>
        ε + 2 * τ < |(localPauliLaw ψ hψ).medianOfMeans (pauliScore ct dt) ω -
          isingIntegral base (fun j => field j.1) ψ T|),
      ∏ m, (localPauliLaw ψ hψ).probOf (ω m)) ≤ 3 ^ (M / 2) / 2 ^ M :=
  local_pauli_certified_integral_median_error base field ψ hψ ct dt T Δ ε τ L M
    hΔ hgap hL hM hε hτ hc hd hsamples

example {E : Type*} [Fintype E] [DecidableEq E]
    (base : (Bool × Bool) × E → ℝ) (h l r : ℝ) :
    localZZHamiltonian base h l r =
      Matrix.diagonal (fun p =>
        (sectorEnergy base (fun j => neighborField h l r j.1) p : ℂ)) :=
  local_zz_hamiltonian_diagonal base h l r

example {E : Type*} [Fintype E] [DecidableEq E]
    (base : (Bool × Bool) × E → ℝ) (h l r : ℝ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × ((Bool × Bool) × E))) (T : ℝ) :
    (∫ t in (0 : ℝ)..T,
      (Matrix.trace (TensorGate PauliX (1 : Matrix ((Bool × Bool) × E) ((Bool × Bool) × E) ℂ) *
        (HamiltonianEvolution (localZZHamiltonian base h l r) t * ketDensity ψ *
          (HamiltonianEvolution (localZZHamiltonian base h l r) t)ᴴ))).re) =
        isingIntegral base (fun j => neighborField h l r j.1) ψ T :=
  local_zz_readout_integral base h l r ψ T

/-- Distant diagonal interactions can be changed at every time without changing
the original integral, for any entangled input ket. -/
example {E : Type*} [Fintype E] [DecidableEq E]
    (base other : (Bool × Bool) × E → ℝ) (h l r : ℝ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × ((Bool × Bool) × E))) (T : ℝ) :
    isingIntegral base (fun j => neighborField h l r j.1) ψ T =
      isingIntegral other (fun j => neighborField h l r j.1) ψ T :=
  local_zz_integral_base_invariant base other h l r ψ T

example {C : Type*} [Fintype C] [DecidableEq C]
    (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × C)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (c d : C → ℝ)
    (A ε : ℝ) (L M : ℕ) (hL : 0 < L) (hM : 0 < M) (hε : 0 < ε)
    (hcd : ∀ j, c j ^ 2 + d j ^ 2 ≤ A ^ 2)
    (hsamples : 8 * A ^ 2 ≤ (L : ℝ) * ε ^ 2) :
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin M → Fin L → Bool × (Bool × C) =>
        ε < |(fairPauliLaw ψ hψ).medianOfMeans (pauliScore c d) ω -
          (Matrix.trace (integratedPauli c d * ketDensity ψ)).re|),
      ∏ m, (fairPauliLaw ψ hψ).probOf (ω m)) ≤ 3 ^ (M / 2) / 2 ^ M :=
  fair_pauli_median_error ψ hψ c d A ε L M hL hM hε hcd hsamples

example {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (c d : S → ℝ) :
    (localPauliLaw ψ hψ).expect (pauliScore c d) =
      (fairPauliLaw ψ hψ).expect
        (pauliScore (fun j => c j.1) (fun j => d j.1)) :=
  local_pauli_expect ψ hψ c d

example {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (c d : S → ℝ)
    (A : ℝ) (hcd : ∀ s, c s ^ 2 + d s ^ 2 ≤ A ^ 2) :
    (localPauliLaw ψ hψ).variance (pauliScore c d) ≤ 2 * A ^ 2 :=
  local_pauli_variance_bound ψ hψ c d A hcd

example {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    (base : S × E → ℝ) (field : S → ℝ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (T : ℝ) :
    (localPauliLaw ψ hψ).expect
      (pauliScore (isingCosCoeff field T) (isingSinCoeff field T)) =
        isingIntegral base (fun j => field j.1) ψ T :=
  local_pauli_integral_mean base field ψ hψ T

/-- A genuinely rotating one-dimensional ket has constant physical density.
The real-time derivative bridge retains the conjugate sign. -/
example (t : ℝ) :
    HasDerivAt (fun s : ℝ => ketDensity
      (fun _ : Fin 1 => Complex.exp (-Complex.I * (s : ℂ))))
      (0 : Matrix (Fin 1) (Fin 1) ℂ) t := by
  have hv : HasDerivAt (fun s : ℝ => Complex.exp (-Complex.I * (s : ℂ)))
      (-Complex.I * Complex.exp (-Complex.I * (t : ℂ))) t := by
    convert (((hasDerivAt_id t).ofReal_comp.const_mul (-Complex.I)).cexp) using 1
    · rfl
    · simp only [id_eq]
      norm_num
      exact mul_comm _ _
  have hp : HasDerivAt (fun s : ℝ => (fun _ : Fin 1 => Complex.exp (-Complex.I * (s : ℂ))))
      ((-Complex.I) • ((1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ
        (fun _ : Fin 1 => Complex.exp (-Complex.I * (t : ℂ))))) t := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa only [Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] using hv
  simpa [densityGenerator] using
    ket_density_hasDerivAt (1 : Matrix (Fin 1) (Fin 1) ℂ)
      (fun s : ℝ => (fun _ : Fin 1 => Complex.exp (-Complex.I * (s : ℂ)))) t
      (by simp [Matrix.IsHermitian]) hp

example {I : Type*} [Fintype I] [DecidableEq I] (energy : I → ℝ) (t : ℝ) :
    (diagonalEvolution energy t)ᴴ * diagonalEvolution energy t = 1 ∧
      diagonalEvolution energy t * (diagonalEvolution energy t)ᴴ = 1 :=
  diagonal_evolution_unitary energy t

example {I : Type*} [Fintype I] [DecidableEq I]
    (energy : I → ℝ) (O ρ : Matrix I I ℂ) (t : ℝ) :
    Matrix.trace (O * (diagonalEvolution energy t * ρ * (diagonalEvolution energy t)ᴴ)) =
      modeSignal (fun p : I × I => O p.1 p.2 * ρ p.2 p.1)
        (fun p => energy p.1 - energy p.2) t :=
  diagonal_readout_mode_signal energy O ρ t

example {I : Type*} [Fintype I] [DecidableEq I]
    (energy : I → ℝ) (O ρ : Matrix I I ℂ) (T : ℝ) :
    (∫ t in (0 : ℝ)..T,
      Matrix.trace (O * (diagonalEvolution energy t * ρ * (diagonalEvolution energy t)ᴴ))) =
      Matrix.trace (integratedDiagonalObservable energy O T * ρ) :=
  diagonal_readout_integral energy O ρ T

/-- Only axis, center, and two neighbors are recorded; the input environment
and its arbitrary state remain in the actual preparation promise. -/
example {E : Type*} [Fintype E] [DecidableEq E]
    (base : (Bool × Bool) × E → ℝ) (field : Bool × Bool → ℝ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × ((Bool × Bool) × E))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ)
    (T Δ ε : ℝ) (L M : ℕ) (hΔ : 0 < Δ) (hgap : ∀ s, Δ ≤ |field s|)
    (hL : 0 < L) (hM : 0 < M) (hε : 0 < ε)
    (hsamples : 8 * (min |T| (1 / Δ)) ^ 2 ≤ (L : ℝ) * ε ^ 2) :
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin M → Fin L → Bool × (Bool × (Bool × Bool)) =>
        ε < |(localPauliLaw ψ hψ).medianOfMeans
          (pauliScore (isingCosCoeff field T) (isingSinCoeff field T)) ω -
            isingIntegral base (fun j => field j.1) ψ T|),
      ∏ m, (localPauliLaw ψ hψ).probOf (ω m)) ≤ 3 ^ (M / 2) / 2 ^ M :=
  local_pauli_integral_median_error base field ψ hψ T Δ ε L M
    hΔ hgap hL hM hε hsamples

example {C : Type*} [Fintype C] [DecidableEq C]
    (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × C)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (c d : C → ℝ) :
    (fairPauliLaw ψ hψ).expect (pauliScore c d) =
      (Matrix.trace (integratedPauli c d * ketDensity ψ)).re :=
  fair_pauli_mean ψ hψ c d

example {C : Type*} [Fintype C] [DecidableEq C]
    (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × C)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (c d : C → ℝ)
    (A : ℝ) (hcd : ∀ j, c j ^ 2 + d j ^ 2 ≤ A ^ 2) :
    (fairPauliLaw ψ hψ).variance (pauliScore c d) ≤ 2 * A ^ 2 :=
  fair_pauli_variance_bound ψ hψ c d A hcd

example (ω T : ℝ) : ‖phaseIntegral ω T‖ ≤ |T| :=
  phase_integral_norm_le_duration ω T

example (ω T Δ : ℝ) (hΔ : 0 < Δ) (hgap : Δ ≤ |ω|) :
    ‖phaseIntegral ω T‖ ≤ min |T| (2 / Δ) :=
  phase_integral_norm_le_gap ω T Δ hΔ hgap

example (ω ν T Δ : ℝ) (hΔ : 0 < Δ) (hω : Δ ≤ |ω|) (hν : Δ ≤ |ν|) :
    ‖phaseIntegral ω T - phaseIntegral ν T‖ ≤
      (|T| / Δ + 2 / Δ ^ 2) * |ω - ν| :=
  phase_integral_frequency_error ω ν T Δ hΔ hω hν

example (ω T : ℝ) : phaseIntegral (-ω) T = star (phaseIntegral ω T) :=
  phase_integral_neg ω T

example {C : Type*} [Fintype C] [DecidableEq C]
    (base field : C → ℝ) (T : ℝ) :
    integratedDiagonalObservable (sectorEnergy base field)
      (Matrix.blockDiagonal (fun _ : C => PauliX)) T =
      integratedPauli (isingCosCoeff field T) (isingSinCoeff field T) :=
  integrated_diagonal_pauli base field T

example {C : Type*} [Fintype C] [DecidableEq C]
    (base field : C → ℝ) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × C)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (T : ℝ) :
    (fairPauliLaw ψ hψ).expect
      (pauliScore (isingCosCoeff field T) (isingSinCoeff field T)) =
        isingIntegral base field ψ T :=
  ising_integral_mean base field ψ hψ T

example {C : Type*} [Fintype C] [DecidableEq C]
    (field : C → ℝ) (T Δ : ℝ) (hΔ : 0 < Δ) (hgap : ∀ j, Δ ≤ |field j|) (j : C) :
    isingCosCoeff field T j ^ 2 + isingSinCoeff field T j ^ 2 ≤
      (min |T| (1 / Δ)) ^ 2 :=
  ising_coeff_radius_bound field T Δ hΔ hgap j

/-- The estimator is centered at the actual integral, with derived gap radius. -/
example {C : Type*} [Fintype C] [DecidableEq C]
    (base field : C → ℝ) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × C)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ)
    (T Δ ε : ℝ) (L M : ℕ) (hΔ : 0 < Δ) (hgap : ∀ j, Δ ≤ |field j|)
    (hL : 0 < L) (hM : 0 < M) (hε : 0 < ε)
    (hsamples : 8 * (min |T| (1 / Δ)) ^ 2 ≤ (L : ℝ) * ε ^ 2) :
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin M → Fin L → Bool × (Bool × C) =>
        ε < |(fairPauliLaw ψ hψ).medianOfMeans
          (pauliScore (isingCosCoeff field T) (isingSinCoeff field T)) ω -
            isingIntegral base field ψ T|),
      ∏ m, (fairPauliLaw ψ hψ).probOf (ω m)) ≤ 3 ^ (M / 2) / 2 ^ M :=
  ising_integral_median_error base field ψ hψ T Δ ε L M hΔ hgap hL hM hε hsamples

example {I : Type*} [Fintype I] [DecidableEq I]
    (O : Matrix I I ℂ) (ψ : I → ℂ) :
    Matrix.trace (O * ketDensity ψ) = ∑ i, star (ψ i) * (O *ᵥ ψ) i :=
  trace_ket_density O ψ

example {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℂ) (ψ : ℝ → I → ℂ) (t : ℝ) (hH : H.IsHermitian)
    (hψ : HasDerivAt ψ ((-Complex.I) • (H *ᵥ ψ t)) t) :
    HasDerivAt (fun s => ketDensity (ψ s))
      (densityGenerator H (ketDensity (ψ t))) t :=
  ket_density_hasDerivAt H ψ t hH hψ

example (ω T : ℝ) :
    (∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) =
      phaseIntegral ω T := phase_integral_eq ω T

example {C : Type*} [Fintype C] (c : C → ℂ) (ω : C → ℝ) (T Δ : ℝ)
    (hΔ : 0 < Δ) (hgap : ∀ j, ω j ≠ 0 → Δ ≤ |ω j|) :
    ‖(∫ t in (0 : ℝ)..T, modeSignal c ω t) -
      (T : ℂ) * (∑ j, if ω j = 0 then c j else 0)‖ ≤
      (2 / Δ) * ∑ j, if ω j = 0 then 0 else ‖c j‖ :=
  mode_integral_oscillatory_bound c ω T Δ hΔ hgap

example {I : Type*} [Fintype I] [DecidableEq I] (energy : I → ℝ) (T : ℝ) :
    diagonalEvolution energy T =
      HamiltonianEvolution (Matrix.diagonal (fun i => (energy i : ℂ))) T :=
  diagonal_evolution_eq_hamiltonian energy T

example {I : Type*} [Fintype I] [DecidableEq I]
    (energy : I → ℝ) (O ρ : Matrix I I ℂ) (T Δ : ℝ) (hΔ : 0 < Δ)
    (hgap : ∀ i j, energy i ≠ energy j → Δ ≤ |energy i - energy j|) :
    ‖Matrix.trace (integratedDiagonalObservable energy O T * ρ) -
      (T : ℂ) * (∑ p : I × I,
        if energy p.1 = energy p.2 then O p.1 p.2 * ρ p.2 p.1 else 0)‖ ≤
      (2 / Δ) * ∑ p : I × I,
        if energy p.1 = energy p.2 then 0 else ‖O p.1 p.2 * ρ p.2 p.1‖ :=
  diagonal_readout_oscillatory_bound energy O ρ T Δ hΔ hgap

/-- A nonzero scalar Hamiltonian has a physical off-diagonal degenerate mode.
The pure plus-state has unit X readout for all time, so its integral is T. -/
example (T : ℝ) :
    (∫ t in (0 : ℝ)..T,
      Matrix.trace (PauliX * (diagonalEvolution (fun _ : Bool => (7 : ℝ)) t *
        ketDensity Plus * (diagonalEvolution (fun _ : Bool => (7 : ℝ)) t)ᴴ))) = (T : ℂ) := by
  rw [diagonal_readout_integral]
  have hk : integratedDiagonalObservable (fun _ : Bool => (7 : ℝ)) PauliX T =
      (T : ℂ) • PauliX := by
    ext i j
    simp [integratedDiagonalObservable, phaseIntegral, mul_comm]
  rw [hk, Matrix.smul_mul, Matrix.trace_smul, trace_ket_density]
  have hp : PauliX *ᵥ Plus = Plus := by
    ext z
    cases z <;> simp [PauliX, permMatrix, Plus, Hadamard, Matrix.mulVec, dotProduct]
  rw [hp]
  have hn : ∑ i : Bool, star (Plus i) * Plus i = (1 : ℂ) := by
    exact (normalized_iff_inner_self Plus).mp normalized_plus
  rw [hn]
  simp [smul_eq_mul]

example {C : Type*} [Fintype C] (w f g e : C → ℝ)
    (hw : ∀ j, 0 ≤ w j) (he : ∀ j, |f j - g j| ≤ e j) :
    |weightedReadout w f - weightedReadout w g| ≤ weightedReadout w e :=
  weighted_readout_error w f g e hw he

example (f g : Fin 2 → ℝ) (δ : ℝ)
    (he : ∀ j, |f j - g j| ≤ δ) :
    |weightedReadout (fun _ => 1 / 2) f -
      weightedReadout (fun _ => 1 / 2) g| ≤ δ := by
  apply weighted_readout_uniform_error _ _ _ δ (by intro j; norm_num) _ he
  norm_num [Fin.sum_univ_two]

example {C I : Type*} [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I] (O : C → Matrix I I ℂ)
    (ρ : Matrix (I × C) (I × C) ℂ) :
    Matrix.trace (Matrix.blockDiagonal O * ρ) =
      ∑ j, Matrix.trace (O j * ρ.submatrix (fun a => (a,j)) (fun b => (b,j))) :=
  clock_readout_trace O ρ

example : ¬ ∃ V D : Matrix (Fin 2) (Fin 2) ℂ,
    (∀ i j, i ≠ j → D i j = 0) ∧
    augmentedZeroMode = V * D * V⁻¹ ∧
    V * V⁻¹ = 1 ∧ V⁻¹ * V = 1 :=
  augmented_zero_mode_not_diagonalizable

/-- The maximally mixed physical state retains the zero frequency and unit readout. -/
example (H : Matrix (Fin 2) (Fin 2) ℂ) :
    densityGenerator H ((1 / 2 : ℂ) • 1) = 0 := by
  simp [densityGenerator]

example : Matrix.trace ((1 : Matrix (Fin 2) (Fin 2) ℂ) * ((1 / 2 : ℂ) • 1)) = 1 := by
  norm_num [Matrix.trace_smul]

private noncomputable def coherentClock : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ :=
  Matrix.of fun _ _ => 1 / 2

private noncomputable def mixedClock : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ :=
  Matrix.of fun x y => if x.2 = y.2 then 1 / 2 else 0

/-- All off-diagonal clock coherences can change while the diagonal readout stays fixed. -/
example (O : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ) :
    clockReadout O coherentClock = clockReadout O mixedClock := by
  have hb (j : Fin 2) :
      coherentClock.submatrix (fun a => (a,j)) (fun b => (b,j)) =
        mixedClock.submatrix (fun a => (a,j)) (fun b => (b,j)) := by
    ext a b
    simp [coherentClock, mixedClock, Matrix.submatrix_apply]
  simp only [clock_readout_eq_sum, hb]

private noncomputable def interference : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ :=
  Matrix.of fun x y => if x.2 = y.2 then 0 else 1

/-- An off-diagonal clock observable distinguishes the same two actual matrices. -/
example : Matrix.trace (interference * coherentClock) = 1 ∧
    Matrix.trace (interference * mixedClock) = 0 := by
  norm_num [Matrix.trace, Matrix.mul_apply, Matrix.diag_apply,
    interference, coherentClock, mixedClock, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_one]

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M R : E →L[ℂ] E) (ell : E →L[ℂ] ℂ)
    (hleft : R.comp M = ContinuousLinearMap.id ℂ E)
    (b y z : E) (hy : M y = b) :
    ‖ell (y - z)‖ ≤ ‖ell.comp R‖ * ‖b - M z‖ :=
  target_residual_bound M R ell hleft b y z hy

example {C I : Type*} [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I] (O : C → Matrix I I ℂ)
    (ρ σ : Matrix (I × C) (I × C) ℂ) (w f g e : C → ℝ)
    (T J estimate εq εa : ℝ)
    (hρ : ∀ j, (Matrix.trace (O j *
      ρ.submatrix (fun a => (a,j)) (fun b => (b,j)))).re = w j * f j)
    (hσ : ∀ j, (Matrix.trace (O j *
      σ.submatrix (fun a => (a,j)) (fun b => (b,j)))).re = w j * g j)
    (hw : ∀ j, 0 ≤ w j) (hT : 0 ≤ T)
    (hfg : ∀ j, |f j - g j| ≤ e j)
    (hq : |J - T * clockReadout O ρ| ≤ εq)
    (ha : |estimate - clockReadout O σ| ≤ εa) :
    |J - T * estimate| ≤ εq + T * (weightedReadout w e + εa) :=
  clock_integral_readout_error_budget O ρ σ w f g e T J estimate εq εa
    hρ hσ hw hT hfg hq ha

example {I : Type*} [Fintype I] [DecidableEq I]
    (H ρ : Matrix I I ℂ) (c : ℂ) :
    densityGenerator (H + c • 1) ρ = densityGenerator H ρ :=
  density_generator_scalar_shift H ρ c

end Qatlib.Tests.DenseHistoryRegression
