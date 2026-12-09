import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalLazyRefreshAndSpectralBridge
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumCoherenceDecayAndSpectralProjector
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Shared-register compiled diagonal/off-diagonal coherence decoupling, universal damping, and Cesàro leakage budgets

This module connects the diagonal (`diagPart`) and off-diagonal quantum coherence (`offDiagPart`)
orthogonal superoperator decomposition, Pythagorean Frobenius identity, and universal `(1 - α)^t`
coherence damping (`GeneralQuantumCoherenceDecayAndSpectralProjector`) with the shared-register
rational lazy-refresh compilation pipeline and compiled Cesàro channels
(`SharedRationalLazyRefreshAndSpectralBridge`):

1. **Entrywise Perturbation & Norm Helpers for `diagPart` and `offDiagPart`**:
   - Proves `norm_diagPart_sub_eq`, `norm_diagPart_sub_le`, `norm_offDiagPart_sub_eq`,
     `norm_offDiagPart_sub_le`, `norm_diagPart_entry_le_of_entry_le`, and
     `norm_offDiagPart_entry_le_of_entry_le`, showing that `diagPart` and `offDiagPart` are
     entrywise non-expansive projections.
2. **Exact Ideal Step-Kraus and Ideal Compiled-Cesàro Diagonal/Off-Diagonal Decoupling**:
   - Proves `diagPart_stepKrausChannel_idealStepKraus_offDiagPart_eq_zero`,
     `diagPart_stepKrausChannel_idealStepKraus_iterate_offDiagPart_eq_zero`,
     `diagPart_stepKrausChannel_idealStepKraus_iterate_eq_diagPart`,
     `diagPart_compiledCesaroChannel_idealStepKraus_offDiagPart_eq_zero`, and
     `diagPart_compiledCesaroChannel_idealStepKraus_eq_diagPart`.
3. **Compiled Trajectory Approximate Coherence Subspace Invariance & Diagonal Evolution Decoupling**:
   - Proves `compiled_iterated_offDiagPart_leakage_to_diagPart_le`,
     `compiled_iterated_diagPart_decoupling_approx`,
     `compiled_cesaro_offDiagPart_leakage_to_diagPart_le`, and
     `compiled_cesaro_diagPart_decoupling_approx`.
4. **Logarithmic Precision Budgets (`≤ (1 / 2) ^ (K + 1)`) for Compiled Coherence Decoupling & Universal Damping**:
   - Proves `compiled_cesaro_coherence_leakage_precision_budget`,
     `compiled_cesaro_diagPart_decoupling_precision_budget`,
     `compiled_iterated_refresh_offDiagPart_damping_approx`, and
     `compiled_iterated_lazyRefresh_offDiagPart_damping_approx`.
5. **Master Shared-Register Coherence Decoupling Synthesis & Canonical `Fin 3` Specialization**:
   - Proves `sharedRationalDiagonalCoherenceDecoupling_master_synthesis` and
     `sharedRationalRefreshSwap3_coherence_decoupling_synthesis`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern

set_option autoImplicit false
set_option maxHeartbeats 3000000


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSpectralContractionAndVarianceBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralCesaroMixingAndProjectorSynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleSpectralAndLazyRefreshBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumCoherenceDecayAndSpectralProjector
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker ComplexOrder

/-! ## Section 1: `diagPart` and `offDiagPart` Entrywise Perturbation & Norm Helpers -/

/-- Exact entrywise norm of `diagPart A - diagPart B`: equals `‖A x x - B x x‖` on the diagonal
and `0` off the diagonal. -/
theorem norm_diagPart_sub_eq {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n) :
    ‖diagPart A x y - diagPart B x y‖ = if x = y then ‖A x x - B x x‖ else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp [diagPart]
  · simp [diagPart, hxy]

/-- `diagPart` is entrywise non-expansive:
`‖diagPart A x y - diagPart B x y‖ ≤ ‖A x y - B x y‖`. -/
theorem norm_diagPart_sub_le {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n) :
    ‖diagPart A x y - diagPart B x y‖ ≤ ‖A x y - B x y‖ := by
  rw [norm_diagPart_sub_eq]
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp [hxy, norm_nonneg]

/-- Exact entrywise norm of `offDiagPart A - offDiagPart B`: equals `0` on the diagonal
and `‖A x y - B x y‖` off the diagonal. -/
theorem norm_offDiagPart_sub_eq {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n) :
    ‖offDiagPart A x y - offDiagPart B x y‖ = if x = y then 0 else ‖A x y - B x y‖ := by
  by_cases hxy : x = y
  · subst hxy
    simp [offDiagPart]
  · simp [offDiagPart, hxy]

/-- `offDiagPart` is entrywise non-expansive:
`‖offDiagPart A x y - offDiagPart B x y‖ ≤ ‖A x y - B x y‖`. -/
theorem norm_offDiagPart_sub_le {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n) :
    ‖offDiagPart A x y - offDiagPart B x y‖ ≤ ‖A x y - B x y‖ := by
  rw [norm_offDiagPart_sub_eq]
  by_cases hxy : x = y
  · subst hxy
    simp [norm_nonneg]
  · simp [hxy]

/-- If every entry of `A` has norm at most `M` (`0 ≤ M`), then every entry of `diagPart A`
has norm at most `M`. -/
theorem norm_diagPart_entry_le_of_entry_le {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {M : ℝ} (hM0 : 0 ≤ M)
    (hA : ∀ x y : Fin n, ‖A x y‖ ≤ M) (x y : Fin n) :
    ‖diagPart A x y‖ ≤ M := by
  by_cases hxy : x = y
  · subst hxy
    simpa [diagPart] using hA x x
  · simpa [diagPart, hxy] using hM0

/-- If every entry of `A` has norm at most `M` (`0 ≤ M`), then every entry of `offDiagPart A`
has norm at most `M`. -/
theorem norm_offDiagPart_entry_le_of_entry_le {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {M : ℝ} (hM0 : 0 ≤ M)
    (hA : ∀ x y : Fin n, ‖A x y‖ ≤ M) (x y : Fin n) :
    ‖offDiagPart A x y‖ ≤ M := by
  by_cases hxy : x = y
  · subst hxy
    simpa [offDiagPart] using hM0
  · simpa [offDiagPart, hxy] using hA x y

/-! ## Section 2: Exact Ideal Step-Kraus and Ideal Compiled-Cesàro Diagonal/Off-Diagonal Decoupling -/

/-- For the ideal step Kraus family `idealStepKraus S π P T`, the diagonal part of the
1-step action on `offDiagPart A` vanishes identically. -/
theorem diagPart_stepKrausChannel_idealStepKraus_offDiagPart_eq_zero {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    diagPart (stepKrausChannel (idealStepKraus S π P T) (offDiagPart A)) = 0 := by
  rw [stepKrausChannel_idealStepKraus_eq_weightedLift S π C P hC hP k T hT,
    diagPart_weightedLift_offDiagPart_eq_zero]

/-- For the ideal step Kraus family `idealStepKraus S π P T`, the diagonal part of the
$t$-step iterate on `offDiagPart A` vanishes identically for every $t \in \mathbb{N}$. -/
theorem diagPart_stepKrausChannel_idealStepKraus_iterate_offDiagPart_eq_zero {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    diagPart (((stepKrausChannel (idealStepKraus S π P T))^[t]) (offDiagPart A)) = 0 := by
  rw [stepKrausChannel_idealStepKraus_iterate_eq_weightedLift_iterate S π C P hC hP k T hT,
    diagPart_weightedLift_iter_offDiagPart_eq_zero]

/-- For the ideal step Kraus family `idealStepKraus S π P T`, the $t$-step diagonal evolution
depends purely on `diagPart A`. -/
theorem diagPart_stepKrausChannel_idealStepKraus_iterate_eq_diagPart {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    diagPart (((stepKrausChannel (idealStepKraus S π P T))^[t]) A) =
      diagPart (((stepKrausChannel (idealStepKraus S π P T))^[t]) (diagPart A)) := by
  rw [stepKrausChannel_idealStepKraus_iterate_eq_weightedLift_iterate S π C P hC hP k T hT,
    stepKrausChannel_idealStepKraus_iterate_eq_weightedLift_iterate S π C P hC hP k T hT,
    diagPart_weightedLift_iter_eq_diagPart_weightedLift_iter_diagPart]

/-- For the ideal step Kraus family `idealStepKraus S π P T`, the diagonal part of
`compiledCesaroChannel (idealStepKraus S π P T) t (offDiagPart A)` vanishes identically. -/
theorem diagPart_compiledCesaroChannel_idealStepKraus_offDiagPart_eq_zero {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    diagPart (compiledCesaroChannel (idealStepKraus S π P T) t (offDiagPart A)) = 0 := by
  rw [compiledCesaroChannel_idealStepKraus_eq_cesaroLift S π C P hC hP k T hT,
    diagPart_cesaroLift_offDiagPart_eq_zero]

/-- For the ideal step Kraus family `idealStepKraus S π P T`, the diagonal part of
`compiledCesaroChannel (idealStepKraus S π P T) t A` depends purely on `diagPart A`. -/
theorem diagPart_compiledCesaroChannel_idealStepKraus_eq_diagPart {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    diagPart (compiledCesaroChannel (idealStepKraus S π P T) t A) =
      diagPart (compiledCesaroChannel (idealStepKraus S π P T) t (diagPart A)) := by
  rw [compiledCesaroChannel_idealStepKraus_eq_cesaroLift S π C P hC hP k T hT,
    compiledCesaroChannel_idealStepKraus_eq_cesaroLift S π C P hC hP k T hT,
    diagPart_cesaroLift_eq_diagPart_cesaroLift_diagPart]

/-! ## Section 3: Compiled Trajectory Approximate Coherence Subspace Invariance & Diagonal Decoupling -/

/-- Entrywise bound on off-diagonal coherence leakage into `diagPart` along a $t$-step compiled
trajectory `((stepKrausChannel K)^[t])`: bounded by the $t$-step trajectory deviation from
`((weightedLift S π)^[t]) (offDiagPart A)`. -/
theorem compiled_iterated_offDiagPart_leakage_to_diagPart_le {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n) :
    ‖(diagPart (((stepKrausChannel K)^[t]) (offDiagPart A))) x y‖ ≤
      ‖(((stepKrausChannel K)^[t]) (offDiagPart A)) x y -
        (((weightedLift S π)^[t]) (offDiagPart A)) x y‖ := by
  have hzero :
      diagPart (((weightedLift S π)^[t]) (offDiagPart A)) x y = 0 := by
    rw [diagPart_weightedLift_iter_offDiagPart_eq_zero, Matrix.zero_apply]
  have hsub :
      (diagPart (((stepKrausChannel K)^[t]) (offDiagPart A))) x y =
        (diagPart (((stepKrausChannel K)^[t]) (offDiagPart A))) x y -
          diagPart (((weightedLift S π)^[t]) (offDiagPart A)) x y := by
    rw [hzero, sub_zero]
  rw [hsub]
  exact norm_diagPart_sub_le _ _ x y

/-- Entrywise bound on the $t$-step diagonal-evolution decoupling error between
`diagPart (((stepKrausChannel K)^[t]) A)` and `diagPart (((weightedLift S π)^[t]) (diagPart A))`. -/
theorem compiled_iterated_diagPart_decoupling_approx {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n) :
    ‖(diagPart (((stepKrausChannel K)^[t]) A)) x y -
        (diagPart (((weightedLift S π)^[t]) (diagPart A))) x y‖ ≤
      ‖(((stepKrausChannel K)^[t]) A) x y -
        (((weightedLift S π)^[t]) A) x y‖ := by
  rw [← diagPart_weightedLift_iter_eq_diagPart_weightedLift_iter_diagPart S π t A]
  exact norm_diagPart_sub_le _ _ x y

/-- Entrywise bound on off-diagonal coherence leakage into `diagPart` for the compiled Cesàro
channel `compiledCesaroChannel K t`: bounded by the Cesàro deviation from
`cesaroLift S π t (offDiagPart A)`. -/
theorem compiled_cesaro_offDiagPart_leakage_to_diagPart_le {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n) :
    ‖(diagPart (compiledCesaroChannel K t (offDiagPart A))) x y‖ ≤
      ‖(compiledCesaroChannel K t (offDiagPart A)) x y -
        (cesaroLift S π t (offDiagPart A)) x y‖ := by
  have hzero :
      diagPart (cesaroLift S π t (offDiagPart A)) x y = 0 := by
    rw [diagPart_cesaroLift_offDiagPart_eq_zero, Matrix.zero_apply]
  have hsub :
      (diagPart (compiledCesaroChannel K t (offDiagPart A))) x y =
        (diagPart (compiledCesaroChannel K t (offDiagPart A))) x y -
          diagPart (cesaroLift S π t (offDiagPart A)) x y := by
    rw [hzero, sub_zero]
  rw [hsub]
  exact norm_diagPart_sub_le _ _ x y

/-- Entrywise bound on the Cesàro diagonal-evolution decoupling error between
`diagPart (compiledCesaroChannel K t A)` and `diagPart (cesaroLift S π t (diagPart A))`. -/
theorem compiled_cesaro_diagPart_decoupling_approx {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n) :
    ‖(diagPart (compiledCesaroChannel K t A)) x y -
        (diagPart (cesaroLift S π t (diagPart A))) x y‖ ≤
      ‖(compiledCesaroChannel K t A) x y -
        (cesaroLift S π t A) x y‖ := by
  rw [← diagPart_cesaroLift_eq_diagPart_cesaroLift_diagPart S π t A]
  exact norm_diagPart_sub_le _ _ x y

/-! ## Section 4: Logarithmic Precision Budgets (`≤ (1 / 2) ^ (K + 1)`) for Coherence Decoupling & Damping -/

/-- Logarithmic precision budget (`trajectoryCompilationPrecision t B_M K ≤ k`) for compiled
Cesàro off-diagonal coherence leakage into `diagPart`:
if each step $s \in \{0, \dots, t\}$ satisfies
`‖(((stepKrausChannel K_comp)^[s]) (offDiagPart A) - ((weightedLift S π)^[s]) (offDiagPart A)) x y‖ ≤ δ_t`
with `δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2)))`, then
`‖(diagPart (compiledCesaroChannel K_comp t (offDiagPart A))) x y‖ ≤ (1 / 2 : ℝ) ^ (K + 1)`. -/
theorem compiled_cesaro_coherence_leakage_precision_budget {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (K_comp : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    {t B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision t B_M K ≤ k)
    (δ_t : ℝ)
    (hδ_t : δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))))
    (A : Operator n) (x y : Fin n)
    (hstep : ∀ s ∈ Finset.range (t + 1),
      ‖(((stepKrausChannel K_comp)^[s]) (offDiagPart A) -
        ((weightedLift S π)^[s]) (offDiagPart A)) x y‖ ≤ δ_t) :
    ‖(diagPart (compiledCesaroChannel K_comp t (offDiagPart A))) x y‖ ≤
      (1 / 2 : ℝ) ^ (K + 1) := by
  refine (compiled_cesaro_offDiagPart_leakage_to_diagPart_le S π K_comp t A x y).trans ?_
  rw [compiledCesaroChannel_eq_cesaroChannelMap, ← Matrix.sub_apply]
  exact (cesaroChannelMap_precision_budget S π hk
    (fun s => (stepKrausChannel K_comp)^[s]) δ_t hδ_t).1 (offDiagPart A) x y hstep

/-- Logarithmic precision budget (`trajectoryCompilationPrecision t B_M K ≤ k`) for compiled
Cesàro diagonal-evolution decoupling:
if each step $s \in \{0, \dots, t\}$ satisfies
`‖(((stepKrausChannel K_comp)^[s]) A - ((weightedLift S π)^[s]) A) x y‖ ≤ δ_t`
with `δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2)))`, then
`‖(diagPart (compiledCesaroChannel K_comp t A)) x y - (diagPart (cesaroLift S π t (diagPart A))) x y‖ ≤ (1 / 2 : ℝ) ^ (K + 1)`. -/
theorem compiled_cesaro_diagPart_decoupling_precision_budget {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (K_comp : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    {t B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision t B_M K ≤ k)
    (δ_t : ℝ)
    (hδ_t : δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))))
    (A : Operator n) (x y : Fin n)
    (hstep : ∀ s ∈ Finset.range (t + 1),
      ‖(((stepKrausChannel K_comp)^[s]) A - ((weightedLift S π)^[s]) A) x y‖ ≤ δ_t) :
    ‖(diagPart (compiledCesaroChannel K_comp t A)) x y -
        (diagPart (cesaroLift S π t (diagPart A))) x y‖ ≤
      (1 / 2 : ℝ) ^ (K + 1) := by
  refine (compiled_cesaro_diagPart_decoupling_approx S π K_comp t A x y).trans ?_
  rw [compiledCesaroChannel_eq_cesaroChannelMap, ← Matrix.sub_apply]
  exact (cesaroChannelMap_precision_budget S π hk
    (fun s => (stepKrausChannel K_comp)^[s]) δ_t hδ_t).1 A x y hstep

/-- Entrywise bound on universal `(1 - α)^t` off-diagonal coherence damping along a compiled
trajectory `((stepKrausChannel K_comp)^[t])` for `refreshSource S π α hα0 hα1`. -/
theorem compiled_iterated_refresh_offDiagPart_damping_approx {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (K_comp : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n) :
    let S_ref := refreshSource S π α hα0 hα1
    let π_ref := refreshLaw S π α hα0 hα1
    ‖(offDiagPart (((stepKrausChannel K_comp)^[t]) (offDiagPart A))) x y -
        (((1 - α) ^ t : ℝ) : ℂ) *
          (offDiagPart (((weightedLift S π)^[t]) (offDiagPart A)) x y)‖ ≤
      ‖(((stepKrausChannel K_comp)^[t]) (offDiagPart A)) x y -
        (((weightedLift S_ref π_ref)^[t]) (offDiagPart A)) x y‖ ∧
    ‖(((stepKrausChannel K_comp)^[t]) (offDiagPart A)) x y -
        (((1 - α) ^ t : ℝ) : ℂ) *
          (((weightedLift S π)^[t]) (offDiagPart A) x y)‖ =
      ‖(((stepKrausChannel K_comp)^[t]) (offDiagPart A)) x y -
        (((weightedLift S_ref π_ref)^[t]) (offDiagPart A)) x y‖ := by
  dsimp only
  have hdamp := weightedLift_iter_refreshSource_offDiagPart S π α hα0 hα1 t A
  have h1 :
      (((1 - α) ^ t : ℝ) : ℂ) *
          (offDiagPart (((weightedLift S π)^[t]) (offDiagPart A)) x y) =
        offDiagPart
          (((weightedLift (refreshSource S π α hα0 hα1)
              (refreshLaw S π α hα0 hα1))^[t]) (offDiagPart A)) x y := by
    rw [hdamp, offDiagPart_smul, Matrix.smul_apply, smul_eq_mul]
  have h2 :
      (((1 - α) ^ t : ℝ) : ℂ) * (((weightedLift S π)^[t]) (offDiagPart A) x y) =
        (((weightedLift (refreshSource S π α hα0 hα1)
            (refreshLaw S π α hα0 hα1))^[t]) (offDiagPart A)) x y := by
    rw [hdamp, Matrix.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact norm_offDiagPart_sub_le _ _ x y
  · rw [h2]

/-- Entrywise bound on universal `(1 - α_ref)^t` off-diagonal coherence damping along a compiled
trajectory `((stepKrausChannel K_comp)^[t])` for `lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1`. -/
theorem compiled_iterated_lazyRefresh_offDiagPart_damping_approx {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    (K_comp : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n) :
    let S_lr := lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1
    let π_lr := lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1
    let S_lazy := lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0)
    let π_lazy := lazyLaw S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π
    ‖(offDiagPart (((stepKrausChannel K_comp)^[t]) (offDiagPart A))) x y -
        (((1 - α_ref) ^ t : ℝ) : ℂ) *
          (offDiagPart (((weightedLift S_lazy π_lazy)^[t]) (offDiagPart A)) x y)‖ ≤
      ‖(((stepKrausChannel K_comp)^[t]) (offDiagPart A)) x y -
        (((weightedLift S_lr π_lr)^[t]) (offDiagPart A)) x y‖ ∧
    ‖(((stepKrausChannel K_comp)^[t]) (offDiagPart A)) x y -
        (((1 - α_ref) ^ t : ℝ) : ℂ) *
          (((weightedLift S_lazy π_lazy)^[t]) (offDiagPart A) x y)‖ =
      ‖(((stepKrausChannel K_comp)^[t]) (offDiagPart A)) x y -
        (((weightedLift S_lr π_lr)^[t]) (offDiagPart A)) x y‖ :=
  compiled_iterated_refresh_offDiagPart_damping_approx
    (lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0))
    (lazyLaw S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π)
    α_ref hr0 hr1 K_comp t A x y

/-! ## Section 5: Master Shared-Register Coherence Decoupling Synthesis & Canonical `Fin 3` Specialization -/

/-- Flagship Wave 17A master synthesis for `lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1`
on the shared physical register:
at `t := quantitativeMixingSteps N_ε B_c (K + 1)` under
`trajectoryCompilationPrecision t B_M K ≤ k`, unifies:
1. Rational and real detailed balance, complete positivity, and simultaneous aperiodicity + Doeblin
   diagonal lower bound `(1 - α_ref_q) * α_lazy_q + α_ref_q * π.prob x ≤ S_lr.kernel x x`,
2. Zero quantum queries, legality, unitarity, and explicit gate bill for `allStatesCompiledBank`,
3. Cumulative sector-block and effective-coupling precision `≤ (1 / 2) ^ (K + 1)` + ideal and
   physical trajectory half-trace convergence `≤ (1 / 2) ^ (K + 1)` and `≤ (1 / 2) ^ K`,
4. Exact ideal step-Kraus and compiled-Cesàro diagonal/off-diagonal decoupling (`diagPart` of
   `offDiagPart B` is `0`, `diagPart` evolution depends solely on `diagPart B`, Pythagorean
   Frobenius decomposition, and universal `(1 - α_ref_q)^t` off-diagonal coherence damping),
5. Compiled trajectory coherence-leakage, diagonal-decoupling, and universal `(1 - α_ref_q)^t`
   damping approximation bounds for `stepKrausChannel K_comp`,
6. Precision-budgeted compiled Cesàro coherence leakage `≤ (1 / 2) ^ (K + 1)` and diagonal
   decoupling `≤ (1 / 2) ^ (K + 1)`,
7. Sharpened Poincaré inequality, `(1 - α_ref_q) ^ (2 * t)` classical variance contraction, and
   exact geometric Cesàro phase contraction. -/
theorem sharedRationalDiagonalCoherenceDecoupling_master_synthesis
    {R : Type*} [Fintype R] [DecidableEq R]
    {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hCP : CompletelyPositive (weightedMap S π))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (π_q : Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (α_lazy_q α_ref_q : ℚ)
    (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
    (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
    {N_ε B_c B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision (quantitativeMixingSteps N_ε B_c (K + 1)) B_M K ≤ k)
    (T : RoundedTargets n)
    (hT : compileTargets n (lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q)
      (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q) k = some T)
    (s q : ℕ) (hq : sharedFullBankSelectorBits n T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (hn_s : n ≤ 2 ^ s)
    (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
    (hN : (1 : ℝ) ≤ (N_ε : ℝ) * (α_ref_q : ℝ))
    {C_dom : ℝ} (hC0 : 0 ≤ C_dom) (hCB : C_dom ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x)
    (A : Operator n) (hA : A.PosSemidef) (htr : Matrix.trace A = 1)
    (Enc : Operator n →ₗ[ℂ] Operator D)
    (hEnc : ∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B)
    (Φ_step : Operator D →ₗ[ℂ] Operator D)
    (hcontract : ∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X)
    (δ_step : ℝ)
    (hlocal : ∀ m : ℕ,
      Matrix.traceNorm
          (Φ_step
              (Enc (((weightedLift
                (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
                (lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1))^[m]) A)) -
            Enc (((weightedLift
              (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
              (lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1))^[m + 1]) A)) / 2 ≤
        δ_step)
    (hδ_step : δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) :
    let S_lr := lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
    let π_lr := lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
    let S_lazy := lazySource S (1 - (α_lazy_q : ℝ)) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0)
    let π_lazy := lazyLaw S (1 - (α_lazy_q : ℝ)) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π
    let r := T.registerBits
    let hn_r : n ≤ 2 ^ r :=
      (compileTargets_endpoint n (lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q)
        (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q) k T hT).2.2.2.2.1
    let w := allStatesBankWord s r q checked
    let U := allStatesBankIdealMatrix s r q checked
    let t := quantitativeMixingSteps N_ε B_c (K + 1)
    let K_comp := compiledStepKraus S_lr π_lr hn_r checked
    let K_ideal := idealStepKraus S_lr π_lr
      (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q) T
    (IsRationalDetailedBalanced
        (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q) π_q ∧
      S_lr.DetailedBalanced π.prob ∧
      CompletelyPositive (weightedMap S_lr π_lr) ∧
      ∀ x : Fin n,
        (1 - (α_ref_q : ℝ)) * (α_lazy_q : ℝ) + (α_ref_q : ℝ) * π.prob x ≤ S_lr.kernel x x) ∧
    (finiteWordLegal (sharedWidth s r q) w = true ∧
      finiteCodeWordMatrix (sharedWidth s r q) w ∈
        Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
      U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
      QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
      GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
        n * (2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q)) ∧
    ((∀ o' o : Fin (2 ^ s),
        (t : ℝ) *
          ((2 : ℝ) ^ B_M *
            ‖(sharedSectorBlock s r q o'.val o.val (finiteCodeWordMatrix (sharedWidth s r q) w) -
                sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖) ≤
          (1 / 2 : ℝ) ^ (K + 1)) ∧
      (∀ a b x y : Fin n,
        (t : ℝ) *
          ((2 : ℝ) ^ B_M *
            |compiledStepCoupling S_lr hn_r checked a b x y - S_lr.coupling a b x y|) ≤
          (1 / 2 : ℝ) ^ (K + 1)) ∧
      (t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
      Matrix.traceNorm (((weightedLift S_lr π_lr)^[t]) A - sourceTarget π) / 2 ≤
        (1 / 2 : ℝ) ^ (K + 1) ∧
      Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
        (1 / 2 : ℝ) ^ K) ∧
    (∀ B : Operator n,
      diagPart (((stepKrausChannel K_ideal)^[t]) (offDiagPart B)) = 0 ∧
      diagPart (((stepKrausChannel K_ideal)^[t]) B) =
        diagPart (((stepKrausChannel K_ideal)^[t]) (diagPart B)) ∧
      diagPart (compiledCesaroChannel K_ideal t (offDiagPart B)) = 0 ∧
      diagPart (compiledCesaroChannel K_ideal t B) =
        diagPart (compiledCesaroChannel K_ideal t (diagPart B)) ∧
      ((weightedLift S_lr π_lr)^[t]) (offDiagPart B) =
        (((1 - (α_ref_q : ℝ)) ^ t : ℝ) : ℂ) • ((weightedLift S_lazy π_lazy)^[t]) (offDiagPart B) ∧
      (Matrix.trace ((((weightedLift S_lr π_lr)^[t]) B).conjTranspose *
          ((weightedLift S_lr π_lr)^[t]) B)).re =
        (Matrix.trace
          ((diagPart (((weightedLift S_lr π_lr)^[t]) (diagPart B))).conjTranspose *
            diagPart (((weightedLift S_lr π_lr)^[t]) (diagPart B)))).re +
          (Matrix.trace
            ((offDiagPart (((weightedLift S_lr π_lr)^[t]) B)).conjTranspose *
              offDiagPart (((weightedLift S_lr π_lr)^[t]) B))).re) ∧
    (∀ (B : Operator n) (x y : Fin n),
      ‖(diagPart (((stepKrausChannel K_comp)^[t]) (offDiagPart B))) x y‖ ≤
        ‖(((stepKrausChannel K_comp)^[t]) (offDiagPart B)) x y -
          (((weightedLift S_lr π_lr)^[t]) (offDiagPart B)) x y‖ ∧
      ‖(diagPart (((stepKrausChannel K_comp)^[t]) B)) x y -
          (diagPart (((weightedLift S_lr π_lr)^[t]) (diagPart B))) x y‖ ≤
        ‖(((stepKrausChannel K_comp)^[t]) B) x y -
          (((weightedLift S_lr π_lr)^[t]) B) x y‖ ∧
      ‖(offDiagPart (((stepKrausChannel K_comp)^[t]) (offDiagPart B))) x y -
          (((1 - (α_ref_q : ℝ)) ^ t : ℝ) : ℂ) *
            (offDiagPart (((weightedLift S_lazy π_lazy)^[t]) (offDiagPart B)) x y)‖ ≤
        ‖(((stepKrausChannel K_comp)^[t]) (offDiagPart B)) x y -
          (((weightedLift S_lr π_lr)^[t]) (offDiagPart B)) x y‖) ∧
    (∀ (δ_t : ℝ),
      δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
      (∀ (B : Operator n) (x y : Fin n),
        (∀ m ∈ Finset.range (t + 1),
          ‖(((stepKrausChannel K_comp)^[m]) (offDiagPart B) -
            ((weightedLift S_lr π_lr)^[m]) (offDiagPart B)) x y‖ ≤ δ_t) →
        ‖(diagPart (compiledCesaroChannel K_comp t (offDiagPart B))) x y‖ ≤
          (1 / 2 : ℝ) ^ (K + 1)) ∧
      (∀ (B : Operator n) (x y : Fin n),
        (∀ m ∈ Finset.range (t + 1),
          ‖(((stepKrausChannel K_comp)^[m]) B -
            ((weightedLift S_lr π_lr)^[m]) B) x y‖ ≤ δ_t) →
        ‖(diagPart (compiledCesaroChannel K_comp t B)) x y -
            (diagPart (cesaroLift S_lr π_lr t (diagPart B))) x y‖ ≤
          (1 / 2 : ℝ) ^ (K + 1))) ∧
    ((∀ f : Fin n → ℝ,
        dirichletForm S_lr π.prob f =
          (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * dirichletForm S π.prob f +
            (α_ref_q : ℝ) * stationaryVariance π.prob f ∧
        (α_ref_q : ℝ) * stationaryVariance π.prob f ≤ dirichletForm S_lr π.prob f ∧
        stationaryVariance π.prob (iterKernelAct S_lr t f) ≤
          (1 - (α_ref_q : ℝ)) ^ (2 * t) * stationaryVariance π.prob f) ∧
      (∀ {γ : ℝ},
        (∀ g : Fin n → ℝ, γ * stationaryVariance π.prob g ≤ dirichletForm S π.prob g) →
        ∀ f : Fin n → ℝ,
          ((α_ref_q : ℝ) + (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * γ) *
              stationaryVariance π.prob f ≤
            dirichletForm S_lr π.prob f)) := by
  dsimp only
  let S_lr := lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
  let π_lr := lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
  have hC_lr := lazyRefreshRationalCoupling_cast S π C hC π_q hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1
  have hP_lr := lazyRefreshRationalKernel_cast S π P hP π_q hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1
  have h16 := sharedRationalLazyRefresh_master_synthesis (R := R)
    S π hCP C P π_q hC hP hπ hDB_q α_lazy_q α_ref_q hl0 hl1 hr0 hr1
    hk T hT s q hq hs hn_s checked hchk hN hC0 hCB hmass
    A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  dsimp only at h16
  rcases h16 with ⟨hDB_part, hcirc_part, htraj_part, _, hpoinc_part, _, _⟩
  refine ⟨hDB_part, hcirc_part, htraj_part,
    fun B =>
      ⟨diagPart_stepKrausChannel_idealStepKraus_iterate_offDiagPart_eq_zero
         S_lr π_lr _ _ hC_lr hP_lr k T hT _ B,
       diagPart_stepKrausChannel_idealStepKraus_iterate_eq_diagPart
         S_lr π_lr _ _ hC_lr hP_lr k T hT _ B,
       diagPart_compiledCesaroChannel_idealStepKraus_offDiagPart_eq_zero
         S_lr π_lr _ _ hC_lr hP_lr k T hT _ B,
       diagPart_compiledCesaroChannel_idealStepKraus_eq_diagPart
         S_lr π_lr _ _ hC_lr hP_lr k T hT _ B,
       weightedLift_iter_lazyRefreshSource_offDiagPart
         S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1 _ B,
       weightedLift_iter_frobNormSq_pythagorean S_lr π_lr _ B⟩,
    fun B x y =>
      ⟨compiled_iterated_offDiagPart_leakage_to_diagPart_le S_lr π_lr _ _ B x y,
       compiled_iterated_diagPart_decoupling_approx S_lr π_lr _ _ B x y,
       (compiled_iterated_lazyRefresh_offDiagPart_damping_approx
         S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1 _ _ B x y).1⟩,
    fun δ_t hδ_t =>
      ⟨fun B x y hstep =>
         compiled_cesaro_coherence_leakage_precision_budget
           S_lr π_lr _ hk δ_t hδ_t B x y hstep,
       fun B x y hstep =>
         compiled_cesaro_diagPart_decoupling_precision_budget
           S_lr π_lr _ hk δ_t hδ_t B x y hstep⟩,
    hpoinc_part⟩

/-- Concrete `Fin 3` instantiation of `sharedRationalDiagonalCoherenceDecoupling_master_synthesis`
for `lazyRefreshSwapRationalCoupling3 α_lazy_q α_ref_q` (`swapSource3`, `swapLaw3`,
`B_c = 2`, `C_dom = 3 ≤ 2 ^ 2`):
combines the $m$-step exponential survival bound `≤ if x = y then 0 else (1 - α_ref_q) ^ m`
with all 7 master conclusions of `sharedRationalDiagonalCoherenceDecoupling_master_synthesis` at
`t := quantitativeMixingSteps N_ε 2 (K + 1)`. -/
theorem sharedRationalRefreshSwap3_coherence_decoupling_synthesis
    {R : Type*} [Fintype R] [DecidableEq R]
    {D : ℕ} (α_lazy_q α_ref_q : ℚ)
    (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
    (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
    {N_ε B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision (quantitativeMixingSteps N_ε 2 (K + 1)) B_M K ≤ k)
    (T : RoundedTargets 3)
    (hT : compileTargets 3 (lazyRefreshSwapRationalCoupling3 α_lazy_q α_ref_q)
      (lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q) k = some T)
    (s q : ℕ) (hq : sharedFullBankSelectorBits 3 T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (hn_s : 3 ≤ 2 ^ s)
    (checked : Fin 3 → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin 3, compileCheckedBlock T k x = some (checked x))
    (hN : (1 : ℝ) ≤ (N_ε : ℝ) * (α_ref_q : ℝ))
    (A : Operator 3) (hA : A.PosSemidef) (htr : Matrix.trace A = 1)
    (Enc : Operator 3 →ₗ[ℂ] Operator D)
    (hEnc : ∀ B : Operator 3, Matrix.traceNorm (Enc B) = Matrix.traceNorm B)
    (Φ_step : Operator D →ₗ[ℂ] Operator D)
    (hcontract : ∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X)
    (δ_step : ℝ)
    (hlocal : ∀ m : ℕ,
      Matrix.traceNorm
          (Φ_step
              (Enc (((weightedLift
                (lazyRefreshSource swapSource3 swapLaw3
                  (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
                (lazyRefreshLaw swapSource3 swapLaw3
                  (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1))^[m]) A)) -
            Enc (((weightedLift
              (lazyRefreshSource swapSource3 swapLaw3
                (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
              (lazyRefreshLaw swapSource3 swapLaw3
                (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1))^[m + 1]) A)) / 2 ≤
        δ_step)
    (hδ_step : δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) :
    let S_lr := lazyRefreshSource swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
    let π_lr := lazyRefreshLaw swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
    let S_lazy := lazySource swapSource3 (1 - (α_lazy_q : ℝ)) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0)
    let π_lazy := lazyLaw swapSource3 (1 - (α_lazy_q : ℝ)) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) swapLaw3
    let r := T.registerBits
    let hn_r : 3 ≤ 2 ^ r :=
      (compileTargets_endpoint 3 (lazyRefreshSwapRationalCoupling3 α_lazy_q α_ref_q)
        (lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q) k T hT).2.2.2.2.1
    let w := allStatesBankWord s r q checked
    let U := allStatesBankIdealMatrix s r q checked
    let t := quantitativeMixingSteps N_ε 2 (K + 1)
    let K_comp := compiledStepKraus S_lr π_lr hn_r checked
    let K_ideal := idealStepKraus S_lr π_lr
      (lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q) T
    (∀ (m : ℕ) (x y : Fin 3),
      SourcePair.survival S_lr m x y ≤ if x = y then 0 else (1 - (α_ref_q : ℝ)) ^ m) ∧
    (IsRationalDetailedBalanced
        (lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q) uniformRationalProb3 ∧
      S_lr.DetailedBalanced swapLaw3.prob ∧
      CompletelyPositive (weightedMap S_lr π_lr) ∧
      ∀ x : Fin 3,
        (1 - (α_ref_q : ℝ)) * (α_lazy_q : ℝ) + (α_ref_q : ℝ) * swapLaw3.prob x ≤ S_lr.kernel x x) ∧
    (finiteWordLegal (sharedWidth s r q) w = true ∧
      finiteCodeWordMatrix (sharedWidth s r q) w ∈
        Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
      U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
      QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
      GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
        3 * (2 * (32 * s + 1) + 2 * 3 * sharedOuterReflectionMaxBill r q)) ∧
    ((∀ o' o : Fin (2 ^ s),
        (t : ℝ) *
          ((2 : ℝ) ^ B_M *
            ‖(sharedSectorBlock s r q o'.val o.val (finiteCodeWordMatrix (sharedWidth s r q) w) -
                sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖) ≤
          (1 / 2 : ℝ) ^ (K + 1)) ∧
      (∀ a b x y : Fin 3,
        (t : ℝ) *
          ((2 : ℝ) ^ B_M *
            |compiledStepCoupling S_lr hn_r checked a b x y - S_lr.coupling a b x y|) ≤
          (1 / 2 : ℝ) ^ (K + 1)) ∧
      (t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
      Matrix.traceNorm (((weightedLift S_lr π_lr)^[t]) A - sourceTarget swapLaw3) / 2 ≤
        (1 / 2 : ℝ) ^ (K + 1) ∧
      Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget swapLaw3)) / 2 ≤
        (1 / 2 : ℝ) ^ K) ∧
    (∀ B : Operator 3,
      diagPart (((stepKrausChannel K_ideal)^[t]) (offDiagPart B)) = 0 ∧
      diagPart (((stepKrausChannel K_ideal)^[t]) B) =
        diagPart (((stepKrausChannel K_ideal)^[t]) (diagPart B)) ∧
      diagPart (compiledCesaroChannel K_ideal t (offDiagPart B)) = 0 ∧
      diagPart (compiledCesaroChannel K_ideal t B) =
        diagPart (compiledCesaroChannel K_ideal t (diagPart B)) ∧
      ((weightedLift S_lr π_lr)^[t]) (offDiagPart B) =
        (((1 - (α_ref_q : ℝ)) ^ t : ℝ) : ℂ) • ((weightedLift S_lazy π_lazy)^[t]) (offDiagPart B) ∧
      (Matrix.trace ((((weightedLift S_lr π_lr)^[t]) B).conjTranspose *
          ((weightedLift S_lr π_lr)^[t]) B)).re =
        (Matrix.trace
          ((diagPart (((weightedLift S_lr π_lr)^[t]) (diagPart B))).conjTranspose *
            diagPart (((weightedLift S_lr π_lr)^[t]) (diagPart B)))).re +
          (Matrix.trace
            ((offDiagPart (((weightedLift S_lr π_lr)^[t]) B)).conjTranspose *
              offDiagPart (((weightedLift S_lr π_lr)^[t]) B))).re) ∧
    (∀ (B : Operator 3) (x y : Fin 3),
      ‖(diagPart (((stepKrausChannel K_comp)^[t]) (offDiagPart B))) x y‖ ≤
        ‖(((stepKrausChannel K_comp)^[t]) (offDiagPart B)) x y -
          (((weightedLift S_lr π_lr)^[t]) (offDiagPart B)) x y‖ ∧
      ‖(diagPart (((stepKrausChannel K_comp)^[t]) B)) x y -
          (diagPart (((weightedLift S_lr π_lr)^[t]) (diagPart B))) x y‖ ≤
        ‖(((stepKrausChannel K_comp)^[t]) B) x y -
          (((weightedLift S_lr π_lr)^[t]) B) x y‖ ∧
      ‖(offDiagPart (((stepKrausChannel K_comp)^[t]) (offDiagPart B))) x y -
          (((1 - (α_ref_q : ℝ)) ^ t : ℝ) : ℂ) *
            (offDiagPart (((weightedLift S_lazy π_lazy)^[t]) (offDiagPart B)) x y)‖ ≤
        ‖(((stepKrausChannel K_comp)^[t]) (offDiagPart B)) x y -
          (((weightedLift S_lr π_lr)^[t]) (offDiagPart B)) x y‖) ∧
    (∀ (δ_t : ℝ),
      δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
      (∀ (B : Operator 3) (x y : Fin 3),
        (∀ m ∈ Finset.range (t + 1),
          ‖(((stepKrausChannel K_comp)^[m]) (offDiagPart B) -
            ((weightedLift S_lr π_lr)^[m]) (offDiagPart B)) x y‖ ≤ δ_t) →
        ‖(diagPart (compiledCesaroChannel K_comp t (offDiagPart B))) x y‖ ≤
          (1 / 2 : ℝ) ^ (K + 1)) ∧
      (∀ (B : Operator 3) (x y : Fin 3),
        (∀ m ∈ Finset.range (t + 1),
          ‖(((stepKrausChannel K_comp)^[m]) B -
            ((weightedLift S_lr π_lr)^[m]) B) x y‖ ≤ δ_t) →
        ‖(diagPart (compiledCesaroChannel K_comp t B)) x y -
            (diagPart (cesaroLift S_lr π_lr t (diagPart B))) x y‖ ≤
          (1 / 2 : ℝ) ^ (K + 1))) ∧
    ((∀ f : Fin 3 → ℝ,
        dirichletForm S_lr swapLaw3.prob f =
          (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * dirichletForm swapSource3 swapLaw3.prob f +
            (α_ref_q : ℝ) * stationaryVariance swapLaw3.prob f ∧
        (α_ref_q : ℝ) * stationaryVariance swapLaw3.prob f ≤ dirichletForm S_lr swapLaw3.prob f ∧
        stationaryVariance swapLaw3.prob (iterKernelAct S_lr t f) ≤
          (1 - (α_ref_q : ℝ)) ^ (2 * t) * stationaryVariance swapLaw3.prob f) ∧
      (∀ {γ : ℝ},
        (∀ g : Fin 3 → ℝ,
          γ * stationaryVariance swapLaw3.prob g ≤ dirichletForm swapSource3 swapLaw3.prob g) →
        ∀ f : Fin 3 → ℝ,
          ((α_ref_q : ℝ) + (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * γ) *
              stationaryVariance swapLaw3.prob f ≤
            dirichletForm S_lr swapLaw3.prob f)) := by
  dsimp only
  have hmass : ∀ x : Fin 3, 1 ≤ (3 : ℝ) * swapLaw3.prob x := by
    intro x
    norm_num [swapLaw3]
  have hsyn := sharedRationalDiagonalCoherenceDecoupling_master_synthesis (R := R)
    swapSource3 swapLaw3 swapSource3_completelyPositive
    swapRationalCoupling3 swapRationalKernel3 uniformRationalProb3
    swapRationalCoupling3_cast swapRationalKernel3_cast uniformRationalProb3_cast
    isRationalDetailedBalanced_swapRationalKernel3
    α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hk T hT s q hq hs hn_s checked hchk hN
    (C_dom := 3) (by norm_num) (by norm_num) hmass
    A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  exact ⟨survival_lazyRefreshSource_le_pow
      swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1,
    hsyn⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (norm_diagPart_sub_eq
   norm_diagPart_sub_le
   norm_offDiagPart_sub_eq
   norm_offDiagPart_sub_le
   norm_diagPart_entry_le_of_entry_le
   norm_offDiagPart_entry_le_of_entry_le
   diagPart_stepKrausChannel_idealStepKraus_offDiagPart_eq_zero
   diagPart_stepKrausChannel_idealStepKraus_iterate_offDiagPart_eq_zero
   diagPart_stepKrausChannel_idealStepKraus_iterate_eq_diagPart
   diagPart_compiledCesaroChannel_idealStepKraus_offDiagPart_eq_zero
   diagPart_compiledCesaroChannel_idealStepKraus_eq_diagPart
   compiled_iterated_offDiagPart_leakage_to_diagPart_le
   compiled_iterated_diagPart_decoupling_approx
   compiled_cesaro_offDiagPart_leakage_to_diagPart_le
   compiled_cesaro_diagPart_decoupling_approx
   compiled_cesaro_coherence_leakage_precision_budget
   compiled_cesaro_diagPart_decoupling_precision_budget
   compiled_iterated_refresh_offDiagPart_damping_approx
   compiled_iterated_lazyRefresh_offDiagPart_damping_approx
   sharedRationalDiagonalCoherenceDecoupling_master_synthesis
   sharedRationalRefreshSwap3_coherence_decoupling_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export DyadicPattern
  (norm_diagPart_sub_eq
   norm_diagPart_sub_le
   norm_offDiagPart_sub_eq
   norm_offDiagPart_sub_le
   norm_diagPart_entry_le_of_entry_le
   norm_offDiagPart_entry_le_of_entry_le
   diagPart_stepKrausChannel_idealStepKraus_offDiagPart_eq_zero
   diagPart_stepKrausChannel_idealStepKraus_iterate_offDiagPart_eq_zero
   diagPart_stepKrausChannel_idealStepKraus_iterate_eq_diagPart
   diagPart_compiledCesaroChannel_idealStepKraus_offDiagPart_eq_zero
   diagPart_compiledCesaroChannel_idealStepKraus_eq_diagPart
   compiled_iterated_offDiagPart_leakage_to_diagPart_le
   compiled_iterated_diagPart_decoupling_approx
   compiled_cesaro_offDiagPart_leakage_to_diagPart_le
   compiled_cesaro_diagPart_decoupling_approx
   compiled_cesaro_coherence_leakage_precision_budget
   compiled_cesaro_diagPart_decoupling_precision_budget
   compiled_iterated_refresh_offDiagPart_damping_approx
   compiled_iterated_lazyRefresh_offDiagPart_damping_approx
   sharedRationalDiagonalCoherenceDecoupling_master_synthesis
   sharedRationalRefreshSwap3_coherence_decoupling_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (norm_diagPart_sub_eq
   norm_diagPart_sub_le
   norm_offDiagPart_sub_eq
   norm_offDiagPart_sub_le
   norm_diagPart_entry_le_of_entry_le
   norm_offDiagPart_entry_le_of_entry_le
   diagPart_stepKrausChannel_idealStepKraus_offDiagPart_eq_zero
   diagPart_stepKrausChannel_idealStepKraus_iterate_offDiagPart_eq_zero
   diagPart_stepKrausChannel_idealStepKraus_iterate_eq_diagPart
   diagPart_compiledCesaroChannel_idealStepKraus_offDiagPart_eq_zero
   diagPart_compiledCesaroChannel_idealStepKraus_eq_diagPart
   compiled_iterated_offDiagPart_leakage_to_diagPart_le
   compiled_iterated_diagPart_decoupling_approx
   compiled_cesaro_offDiagPart_leakage_to_diagPart_le
   compiled_cesaro_diagPart_decoupling_approx
   compiled_cesaro_coherence_leakage_precision_budget
   compiled_cesaro_diagPart_decoupling_precision_budget
   compiled_iterated_refresh_offDiagPart_damping_approx
   compiled_iterated_lazyRefresh_offDiagPart_damping_approx
   sharedRationalDiagonalCoherenceDecoupling_master_synthesis
   sharedRationalRefreshSwap3_coherence_decoupling_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (norm_diagPart_sub_eq
   norm_diagPart_sub_le
   norm_offDiagPart_sub_eq
   norm_offDiagPart_sub_le
   norm_diagPart_entry_le_of_entry_le
   norm_offDiagPart_entry_le_of_entry_le
   diagPart_stepKrausChannel_idealStepKraus_offDiagPart_eq_zero
   diagPart_stepKrausChannel_idealStepKraus_iterate_offDiagPart_eq_zero
   diagPart_stepKrausChannel_idealStepKraus_iterate_eq_diagPart
   diagPart_compiledCesaroChannel_idealStepKraus_offDiagPart_eq_zero
   diagPart_compiledCesaroChannel_idealStepKraus_eq_diagPart
   compiled_iterated_offDiagPart_leakage_to_diagPart_le
   compiled_iterated_diagPart_decoupling_approx
   compiled_cesaro_offDiagPart_leakage_to_diagPart_le
   compiled_cesaro_diagPart_decoupling_approx
   compiled_cesaro_coherence_leakage_precision_budget
   compiled_cesaro_diagPart_decoupling_precision_budget
   compiled_iterated_refresh_offDiagPart_damping_approx
   compiled_iterated_lazyRefresh_offDiagPart_damping_approx
   sharedRationalDiagonalCoherenceDecoupling_master_synthesis
   sharedRationalRefreshSwap3_coherence_decoupling_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
