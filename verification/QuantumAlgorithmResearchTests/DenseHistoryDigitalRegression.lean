import QuantumAlgorithmResearch.DenseHistory.PreparedPauliReadout
import QuantumAlgorithmResearch.DenseHistory.ChainReadout
import QuantumAlgorithmResearch.DenseHistory.DigitalParameters
import QuantumAlgorithmResearch.DenseHistory.DigitalIsingTable
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge

set_option autoImplicit false

namespace Qatlib.Tests.DenseHistoryDigitalRegression

open QuantumAlgorithmResearch.DenseHistory
open scoped Classical Matrix

example {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    (base : S × E → ℝ) (field : S → ℝ)
    (ψ φ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (hφ : Qatlib.Foundations.PureStateMath.Normalized φ)
    (ct dt : S → ℝ) (T Δ ε τ δ : ℝ) (L M : ℕ)
    (hΔ : 0 < Δ) (hgap : ∀ s, Δ ≤ |field s|)
    (hL : 0 < L) (hM : 0 < M) (hε : 0 < ε) (hτ : 0 ≤ τ) (hδ : 0 ≤ δ)
    (hfidelity : Real.sqrt (1 - ‖Qatlib.Foundations.PureStateMath.Inner ψ φ‖ ^ 2) ≤ δ)
    (hc : ∀ s, |ct s - isingCosCoeff field T s| ≤ τ)
    (hd : ∀ s, |dt s - isingSinCoeff field T s| ≤ τ)
    (hsamples : 8*(min |T| (1/Δ)+2*τ)^2 ≤ (L:ℝ)*ε^2) :
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin M → Fin L → Bool × (Bool × S) =>
        ε+2*τ+4*(min |T| (1/Δ)+2*τ)*δ <
          |(localPauliLaw φ hφ).medianOfMeans (pauliScore ct dt) ω -
            isingIntegral base (fun j => field j.1) ψ T|),
      ∏ i, (localPauliLaw φ hφ).probOf (ω i)) ≤ 3^(M/2)/2^M :=
  local_pauli_prepared_certified_integral_median_error base field ψ φ hψ hφ ct dt
    T Δ ε τ δ L M hΔ hgap hL hM hε hτ hδ hfidelity hc hd hsamples

/-- At the minimal chain length, the actual two edges and both neighbor
onsite energies survive even though there are no environment coordinates. -/
example (h : Fin 3 → ℝ) (J : Fin 2 → ℝ) (p : Bool × ChainSector (0 : Fin 1)) :
    chainEnergy h J (chainAssemble 0 p) =
      (h 0*spinSign p.2.1.1 + h 2*spinSign p.2.1.2) +
        spinSign p.1*(h 1+J 0*spinSign p.2.1.1+J 1*spinSign p.2.1.2) := by
  simp [chainEnergy, Fin.sum_univ_three, Fin.sum_univ_two, chainAssemble,
    leftSite, centerSite, rightSite]
  ring

example {m : ℕ} (q : Fin (m+1)) (h : Fin (m+3)→ℝ) (J : Fin (m+2)→ℝ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (m+3))) (T : ℝ) :
    chainIntegral q h J ψ T =
      isingIntegral (chainBase q h J)
        (fun j => neighborField (h (centerSite q)) (J q.castSucc) (J q.succ) j.1)
        (relabelState (chainRegroup q) ψ) T := chain_readout_integral q h J ψ T

/-- The physical full-chain zero-frequency case still has linear T readout. -/
example {m : ℕ} (q : Fin (m+1)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (m+3))) (T : ℝ) :
    chainIntegral q (fun _ => 0) (fun _ => 0) ψ T =
      T * (Matrix.trace (chainX q * ketDensity ψ)).re := by
  simp [chainIntegral, chainHamiltonian, HamiltonianEvolution, NormedSpace.exp_zero]

example (θ : ℚ) (r : ℕ) :
    (4:ℚ)^(phaseScale θ+1)/(2:ℚ)^(phasePrecision θ r) = 1/(2:ℚ)^r :=
  phase_precision_budget θ r

example (θ : ℚ) : |θ| ≤ (2:ℚ)^(phaseScale θ)/2 := phase_scale_valid θ

example (θ : ℚ) (r : ℕ) : 0 < phasePrecision θ r := phase_precision_positive θ r

example {m : ℕ} (q : Fin (m+1)) (h : Fin (m+3)→ℝ) (J : Fin (m+2)→ℝ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (m+3))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (T Δ ε : ℝ) (L M : ℕ)
    (hΔ : 0 < Δ)
    (hgap : ∀ s, Δ ≤ |neighborField (h (centerSite q)) (J q.castSucc) (J q.succ) s|)
    (hL : 0 < L) (hM : 0 < M) (hε : 0 < ε)
    (hsamples : 8*(min |T| (1/Δ))^2 ≤ (L:ℝ)*ε^2) :
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin M → Fin L → Bool × (Bool × (Bool × Bool)) =>
        ε < |(localPauliLaw (relabelState (chainRegroup q) ψ)
          (normalized_relabelState (chainRegroup q) hψ)).medianOfMeans
          (pauliScore
            (isingCosCoeff (neighborField (h (centerSite q)) (J q.castSucc) (J q.succ)) T)
            (isingSinCoeff (neighborField (h (centerSite q)) (J q.castSucc) (J q.succ)) T)) ω -
          chainIntegral q h J ψ T|),
      ∏ i, (localPauliLaw (relabelState (chainRegroup q) ψ)
        (normalized_relabelState (chainRegroup q) hψ)).probOf (ω i)) ≤ 3^(M/2)/2^M :=
  chain_integral_median_error q h J ψ hψ T Δ ε L M hΔ hgap hL hM hε hsamples

example : phaseScale 0 = 1 := rfl

example : phaseScale (-1024) = 12 := rfl

example (θ : ℚ) (r : ℕ) :
    ‖gaussianRatComplex (automaticPhase θ r) - Complex.exp (Complex.I*(θ:ℂ))‖ ≤
      1/(2:ℝ)^r := automatic_phase_error θ r

/-- Exact rational evaluation of a nonzero angle exercises the complete
Taylor, rounding, and squaring generator. -/
example : automaticPhase (1/8) 4 = (507/512, 121/1024) := by decide +kernel

/-- Negative values round downward; the zero mode is represented explicitly. -/
example : digitalIsingCoeff 0 (-1/3) 4 2 = (-1/2,0) := by decide +kernel

example (T : ℚ) (r q : ℕ) :
    |((digitalIsingCoeff 0 T r q).1:ℝ)-(T:ℝ)| ≤ 1/(2:ℝ)^q ∧
      (digitalIsingCoeff 0 T r q).2 = 0 := digital_ising_zero_error T r q

example (b T : ℚ) (r q : ℕ) (hb : b ≠ 0) :
    |((digitalIsingCoeff b T r q).1:ℝ) - (phaseIntegral (2*(b:ℝ)) (T:ℝ)).re| ≤
        1/(2:ℝ)^q+(1/(2:ℝ)^r)/|2*(b:ℝ)| ∧
    |((digitalIsingCoeff b T r q).2:ℝ) - (phaseIntegral (2*(b:ℝ)) (T:ℝ)).im| ≤
        1/(2:ℝ)^q+(1/(2:ℝ)^r)/|2*(b:ℝ)| :=
  digital_ising_coefficient_error b T r q hb

example {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    (base : S × E → ℝ) (field : S → ℚ)
    (ψ φ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (hφ : Qatlib.Foundations.PureStateMath.Normalized φ) (T : ℚ)
    (Δ ε τ δ : ℝ) (r q L M : ℕ) (hΔ : 0 < Δ) (hgap : ∀ s, Δ ≤ |(field s:ℝ)|)
    (hL : 0 < L) (hM : 0 < M) (hε : 0 < ε) (hτ : 0 ≤ τ) (hδ : 0 ≤ δ)
    (hfidelity : Real.sqrt (1-‖Qatlib.Foundations.PureStateMath.Inner ψ φ‖^2) ≤ δ)
    (hprecision : 1/(2:ℝ)^q+(1/(2:ℝ)^r)/(2*Δ) ≤ τ)
    (hsamples : 8*(min |(T:ℝ)| (1/Δ)+2*τ)^2 ≤ (L:ℝ)*ε^2) :
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin M → Fin L → Bool × (Bool × S) =>
        ε+2*τ+4*(min |(T:ℝ)| (1/Δ)+2*τ)*δ < |(localPauliLaw φ hφ).medianOfMeans
          (pauliScore (fun s => ((digitalIsingCoeff (field s) T r q).1:ℝ))
            (fun s => ((digitalIsingCoeff (field s) T r q).2:ℝ))) ω -
          isingIntegral base (fun j => (field j.1:ℝ)) ψ (T:ℝ)|),
      ∏ i, (localPauliLaw φ hφ).probOf (ω i)) ≤ 3^(M/2)/2^M :=
  digital_ising_prepared_integral_median_error base field ψ φ hψ hφ T
    Δ ε τ δ r q L M hΔ hgap hL hM hε hτ hδ hfidelity hprecision hsamples

example (Δ τ : ℚ) (hΔ : 0 < Δ) (hτ : 0 < τ) :
    1/(2:ℚ)^(coefficientOutputBits τ)+
      (1/(2:ℚ)^(coefficientPhaseBits Δ τ))/(2*Δ) ≤ τ :=
  coefficient_precision_valid Δ τ hΔ hτ

example {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    (base : S × E → ℝ) (field : S → ℚ)
    (ψ φ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (hφ : Qatlib.Foundations.PureStateMath.Normalized φ)
    (T Δ τ : ℚ) (ε δ : ℝ) (L M : ℕ) (hΔ : 0 < Δ) (hτ : 0 < τ)
    (hgap : ∀ s, Δ ≤ |field s|) (hL : 0 < L) (hM : 0 < M) (hε : 0 < ε)
    (hδ : 0 ≤ δ) (hfidelity : Real.sqrt (1-‖Qatlib.Foundations.PureStateMath.Inner ψ φ‖^2) ≤ δ)
    (hsamples : 8*(min |(T:ℝ)| (1/(Δ:ℝ))+2*(τ:ℝ))^2 ≤ (L:ℝ)*ε^2) :
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin M → Fin L → Bool × (Bool × S) =>
        ε+2*(τ:ℝ)+4*(min |(T:ℝ)| (1/(Δ:ℝ))+2*(τ:ℝ))*δ <
          |(localPauliLaw φ hφ).medianOfMeans
            (pauliScore (fun s => ((automaticIsingCoeff (field s) T Δ τ).1:ℝ))
              (fun s => ((automaticIsingCoeff (field s) T Δ τ).2:ℝ))) ω -
            isingIntegral base (fun j => (field j.1:ℝ)) ψ (T:ℝ)|),
      ∏ i, (localPauliLaw φ hφ).probOf (ω i)) ≤ 3^(M/2)/2^M :=
  automatic_ising_prepared_integral_median_error base field ψ φ hψ hφ
    T Δ τ ε δ L M hΔ hτ hgap hL hM hε hδ hfidelity hsamples

end Qatlib.Tests.DenseHistoryDigitalRegression
