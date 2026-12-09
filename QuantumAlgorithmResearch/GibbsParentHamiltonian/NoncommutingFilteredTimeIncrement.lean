import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingCenteredComparison
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates


/-!
# Actual filtered proposal time increments and the vanishing small-time bound

The complete filtered proposal family
`Q p = physicalFilteredProposal H hH β (localPauliMatrix n p)` is the actual
Gaussian average `∫ s, U_s (P p) ∂ dllProposalMeasure β` of the unfiltered
local Pauli family `P = localPauliMatrix n`, with the original proposal
variance `β ^ 2 / 4`. This module formalizes the genuine time increment
`U_t Q - Q` of that filtered family and bounds it by the same filtered
commutator vector of the same Gibbs state:

`‖D_((U_t Q - Q)) (Y)‖ ≤ B * (Real.exp (κ * |t|) - 1) * ‖D_Q (Y)‖`,

where `κ = noncommutingPauliSharpRate β K k`, `η = etaCentered β κ` and the
conservative explicit factor is `B = 2 * exp (β ^ 2 * κ ^ 2 / 8) / (1 - η)`.
The scalar moment comes from the exact signed Gaussian moments of the actual
proposal measure of variance `β ^ 2 / 4`; the relative comparison is the
proved centered relative coercivity. Unlike the earlier complete filtered
time bound `R * exp (κ * |t|)` with `R = (1 + η) / (1 - η) > 1`, the
right-hand side here vanishes at `t = 0`: no artificial factor `R > 1`
survives at time zero.

All objects are actual `kmsCommutatorVector` of the same `hermGibbs`, and `Q`
is the actual `physicalFilteredProposal` of every local Pauli. No comparison,
increment or multiplier premise is supplied to the final statements; no
division by the rate occurs, so `K = 0`, `β = 0` and `t = 0` are covered
directly. The full proposal measure is kept, every family member and complex
input is retained, and no frequency component is discarded.

Main results:

* `kmsCommutatorVector_filteredProposal_timeIncrement_integral`: the exact
  increment identity, as the actual Gaussian average of complete bare
  increments of the same unfiltered family.
* `kmsCommutatorVector_filteredProposal_timeIncrement_le`: the general
  vector/integral increment step from an actual bare increment bound, an
  actual bare growth function and an actual scalar moment, with all
  integrability proved here.
* `kmsCommutatorVector_filteredLocalPauli_timeIncrement_le`: the complete
  local-Pauli increment estimate with the explicit factor `B` above.
* `kmsCommutatorVector_filteredLocalPauli_time_le_timeIncrement`: the
  filtered time bound `‖D_Q (U_t Y)‖ ≤ (1 + B * (exp (κ |t|) - 1)) * ‖D_Q (Y)‖`,
  whose factor is exactly `1` at `t = 0`.
* `physicalDllTimePlainEnergy_abs_sub_le_timeIncrement`: the pointwise full
  DLL energy estimate `|E_t (X) - E_0 (X)| ≤ d * (2 + d) * E_0 (X)` with
  `d = B * (exp (κ |t|) - 1)`, on every complex physical input `X`, keeping
  the original `1 / (6 * n)` mass and `n > 0`.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open MeasureTheory Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.Elementwise

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ} {P : Type*} [Fintype P]

@[reducible] private noncomputable def timeIncrementFamilyContinuousENorm :
    ContinuousENorm (P → Operator D) :=
  inferInstanceAs (ContinuousENorm (P → Fin D → Fin D → ℂ))
attribute [local instance] timeIncrementFamilyContinuousENorm

/-- Linear transport of the complete family commutator vector through an
actual Bochner integral; this is a linear identity, not a norm contraction. -/
theorem kmsCommutatorVector_family_integral
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (ρ Y : Operator D)
    (X : α → P → Operator D) (hX : Integrable X μ) :
    kmsCommutatorVector ρ (∫ t, X t ∂μ) Y = ∫ t, kmsCommutatorVector ρ (X t) Y ∂μ :=
  (kmsCommutatorVectorCLM (P := P) ρ Y).integral_comp_comm hX |>.symm

/-- The actual filtered proposal time increment is the actual Gaussian
average of the complete bare time increments of the same unfiltered family,
with respect to the original proposal measure of variance `β ^ 2 / 4`. No
term of the integral is discarded and no frequency component is dropped. -/
theorem kmsCommutatorVector_filteredProposal_timeIncrement_integral
    (H : Operator D) (hH : H.IsHermitian) (β t : ℝ) (A W : P → Operator D)
    (hW : ∀ p, W p = physicalRealTimeEvolution H hH t (A p) - A p) (Y : Operator D) :
    kmsCommutatorVector (hermGibbs H hH β)
        (fun p => physicalRealTimeEvolution H hH t
            (physicalFilteredProposal H hH β (A p)) -
          physicalFilteredProposal H hH β (A p)) Y =
      ∫ s, kmsCommutatorVector (hermGibbs H hH β)
        (fun p => physicalRealTimeEvolution H hH s (W p)) Y ∂dllProposalMeasure β := by
  have hkey : (fun p => physicalRealTimeEvolution H hH t
        (physicalFilteredProposal H hH β (A p)) - physicalFilteredProposal H hH β (A p))
      = (fun p => physicalFilteredProposal H hH β (physicalRealTimeEvolution H hH t (A p)) -
          physicalFilteredProposal H hH β (A p)) := by
    funext p
    refine (congrArg (fun x : Operator D => x - physicalFilteredProposal H hH β (A p)) ?_).symm
    exact physicalFilteredProposal_physicalRealTimeEvolution H hH β t (A p)
  rw [hkey]
  change kmsCommutatorVector (hermGibbs H hH β)
    ((fun p => physicalFilteredProposal H hH β (physicalRealTimeEvolution H hH t (A p))) -
      (fun p => physicalFilteredProposal H hH β (A p))) Y = _
  rw [kmsCommutatorVector_sub]
  have hEv : Integrable (fun s => fun p => physicalRealTimeEvolution H hH s
      (physicalRealTimeEvolution H hH t (A p))) (dllProposalMeasure β) := by
    apply integrable_pi_iff.mpr
    intro p
    exact physicalRealTimeEvolution_dllProposal_integrable H hH β
      (physicalRealTimeEvolution H hH t (A p))
  have hE : Integrable (fun s => fun p => physicalRealTimeEvolution H hH s (A p))
      (dllProposalMeasure β) := by
    apply integrable_pi_iff.mpr
    intro p
    exact physicalRealTimeEvolution_dllProposal_integrable H hH β (A p)
  have h1 : kmsCommutatorVector (hermGibbs H hH β)
      (fun p => physicalFilteredProposal H hH β (physicalRealTimeEvolution H hH t (A p))) Y
      = ∫ s, kmsCommutatorVector (hermGibbs H hH β)
        (fun p => physicalRealTimeEvolution H hH s (physicalRealTimeEvolution H hH t (A p))) Y
        ∂dllProposalMeasure β := by
    have hfam : (fun p => physicalFilteredProposal H hH β
          (physicalRealTimeEvolution H hH t (A p)))
        = ∫ s, (fun p => physicalRealTimeEvolution H hH s
            (physicalRealTimeEvolution H hH t (A p))) ∂dllProposalMeasure β := by
      funext p
      rw [eval_integral (fun p => physicalRealTimeEvolution_dllProposal_integrable H hH β
        (physicalRealTimeEvolution H hH t (A p)))]
      exact physicalFilteredProposal_eq_gaussianIntegral H hH β
        (physicalRealTimeEvolution H hH t (A p))
    rw [hfam]
    exact kmsCommutatorVector_family_integral (hermGibbs H hH β) Y
      (fun s => fun p => physicalRealTimeEvolution H hH s (physicalRealTimeEvolution H hH t (A p)))
      hEv
  have h2 : kmsCommutatorVector (hermGibbs H hH β)
      (fun p => physicalFilteredProposal H hH β (A p)) Y
      = ∫ s, kmsCommutatorVector (hermGibbs H hH β)
        (fun p => physicalRealTimeEvolution H hH s (A p)) Y ∂dllProposalMeasure β := by
    have hfam : (fun p => physicalFilteredProposal H hH β (A p))
        = ∫ s, (fun p => physicalRealTimeEvolution H hH s (A p)) ∂dllProposalMeasure β := by
      funext p
      rw [eval_integral (fun p => physicalRealTimeEvolution_dllProposal_integrable H hH β (A p))]
      exact physicalFilteredProposal_eq_gaussianIntegral H hH β (A p)
    rw [hfam]
    exact kmsCommutatorVector_family_integral (hermGibbs H hH β) Y
      (fun s => fun p => physicalRealTimeEvolution H hH s (A p)) hE
  rw [h1, h2]
  have hi1 : Integrable (fun s => kmsCommutatorVector (hermGibbs H hH β)
      (fun p => physicalRealTimeEvolution H hH s (physicalRealTimeEvolution H hH t (A p))) Y)
      (dllProposalMeasure β) :=
    integrable_kmsCommutatorVector (hermGibbs H hH β) Y _
      (by
        apply integrable_pi_iff.mpr
        intro p
        exact physicalRealTimeEvolution_dllProposal_integrable H hH β
          (physicalRealTimeEvolution H hH t (A p)))
  have hi2 : Integrable (fun s => kmsCommutatorVector (hermGibbs H hH β)
      (fun p => physicalRealTimeEvolution H hH s (A p)) Y) (dllProposalMeasure β) :=
    integrable_kmsCommutatorVector (hermGibbs H hH β) Y _ hE
  rw [← integral_sub hi1 hi2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  beta_reduce
  have hp : (fun p => physicalRealTimeEvolution H hH s (physicalRealTimeEvolution H hH t (A p))) -
      (fun p => physicalRealTimeEvolution H hH s (A p))
      = fun p => physicalRealTimeEvolution H hH s (W p) := by
    funext p
    rw [hW p]
    exact (physicalRealTimeEvolution_sub_source H hH s _ _).symm
  rw [← hp, kmsCommutatorVector_sub]

/-- The general complete vector increment step: an actual bare increment
bound, an actual bare growth function and an actual scalar moment yield the
increment estimate for the same complete filtered family. Every integrability
fact is derived here; the bare time difference is not supplied at the final
local-Pauli statement. -/
theorem kmsCommutatorVector_filteredProposal_timeIncrement_le
    (H : Operator D) (hH : H.IsHermitian) (β t : ℝ) (A W : P → Operator D)
    (hW : ∀ p, W p = physicalRealTimeEvolution H hH t (A p) - A p)
    (Y : Operator D) (c : ℝ) (hc : 0 ≤ c)
    (hbare : ∀ Z : Operator D, ‖kmsCommutatorVector (hermGibbs H hH β) W Z‖ ≤
      c * ‖kmsCommutatorVector (hermGibbs H hH β) A Z‖)
    (g : ℝ → ℝ) (hg : Integrable g (dllProposalMeasure β))
    (hgrow : ∀ s : ℝ, ‖kmsCommutatorVector (hermGibbs H hH β) A
        (physicalRealTimeEvolution H hH (-s) Y)‖ ≤
      g s * ‖kmsCommutatorVector (hermGibbs H hH β) A Y‖)
    (m : ℝ) (hm : ∫ s, g s ∂dllProposalMeasure β ≤ m) :
    ‖kmsCommutatorVector (hermGibbs H hH β)
        (fun p => physicalRealTimeEvolution H hH t
            (physicalFilteredProposal H hH β (A p)) -
          physicalFilteredProposal H hH β (A p)) Y‖ ≤
      c * m * ‖kmsCommutatorVector (hermGibbs H hH β) A Y‖ := by
  have hvec := kmsCommutatorVector_filteredProposal_timeIncrement_integral H hH β t A W hW Y
  have hV : Integrable (fun s => kmsCommutatorVector (hermGibbs H hH β)
      (fun p => physicalRealTimeEvolution H hH s (W p)) Y) (dllProposalMeasure β) := by
    apply integrable_kmsCommutatorVector
    apply integrable_pi_iff.mpr
    intro p
    exact physicalRealTimeEvolution_dllProposal_integrable H hH β (W p)
  have hpoint (s : ℝ) : ‖kmsCommutatorVector (hermGibbs H hH β)
        (fun p => physicalRealTimeEvolution H hH s (W p)) Y‖ ≤
      g s * (c * ‖kmsCommutatorVector (hermGibbs H hH β) A Y‖) := by
    rw [kmsCommutatorVector_norm_evolved_family H hH β s W Y]
    have h1 := hbare (physicalRealTimeEvolution H hH (-s) Y)
    have h2 := hgrow s
    calc
      _ ≤ c * ‖kmsCommutatorVector (hermGibbs H hH β) A
          (physicalRealTimeEvolution H hH (-s) Y)‖ := h1
      _ ≤ c * (g s * ‖kmsCommutatorVector (hermGibbs H hH β) A Y‖) :=
        mul_le_mul_of_nonneg_left h2 hc
      _ = _ := by ring
  have hdom : Integrable (fun s => g s * (c * ‖kmsCommutatorVector (hermGibbs H hH β) A Y‖))
      (dllProposalMeasure β) := hg.mul_const _
  have hnorm : ‖∫ s, kmsCommutatorVector (hermGibbs H hH β)
        (fun p => physicalRealTimeEvolution H hH s (W p)) Y ∂dllProposalMeasure β‖ ≤
      c * m * ‖kmsCommutatorVector (hermGibbs H hH β) A Y‖ := by
    calc
      _ ≤ ∫ s, ‖kmsCommutatorVector (hermGibbs H hH β)
            (fun p => physicalRealTimeEvolution H hH s (W p)) Y‖ ∂dllProposalMeasure β :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ s, g s * (c * ‖kmsCommutatorVector (hermGibbs H hH β) A Y‖) ∂dllProposalMeasure β :=
        integral_mono hV.norm hdom hpoint
      _ = (∫ s, g s ∂dllProposalMeasure β) * (c * ‖kmsCommutatorVector (hermGibbs H hH β) A Y‖) :=
        integral_mul_const _ _
      _ ≤ m * (c * ‖kmsCommutatorVector (hermGibbs H hH β) A Y‖) :=
        mul_le_mul_of_nonneg_right hm (mul_nonneg hc (norm_nonneg _))
      _ = _ := by ring
  rw [hvec]
  exact hnorm

/-- The conservative explicit increment factor
`B = 2 * exp (β ^ 2 * κ ^ 2 / 8) / (1 - η)` with
`κ = noncommutingPauliSharpRate β K k` and `η = etaCentered β κ`, obtained
from the exact signed Gaussian moments of the actual proposal measure of
variance `β ^ 2 / 4` and the proved centered relative coercivity. It is
nonnegative on the coercivity window `η < 1` and never divides by a rate. -/
noncomputable def noncommutingFilteredTimeIncrementFactor (β K : ℝ) (k : ℕ) : ℝ :=
  2 * Real.exp (β ^ 2 * noncommutingPauliSharpRate β K k ^ 2 / 8) /
    (1 - etaCentered β (noncommutingPauliSharpRate β K k))

theorem noncommutingFilteredTimeIncrementFactor_nonneg
    (β K : ℝ) (k : ℕ) (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1) :
    0 ≤ noncommutingFilteredTimeIncrementFactor β K k := by
  unfold noncommutingFilteredTimeIncrementFactor
  exact div_nonneg
    (mul_nonneg (by norm_num) (Real.exp_nonneg _)) (le_of_lt (sub_pos.mpr heta))

/-- The squared-norm elementary inequality: an increment `b` within a
relative `d` of `a` changes the squared norm by at most `d * (2 + d)` of the
original one, after any common nonnegative mass `c`. -/
private lemma abs_sq_mass_difference_le
    (a b d c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : |b - a| ≤ d * a) :
    |c * b ^ 2 - c * a ^ 2| ≤ (d * (2 + d)) * (c * a ^ 2) := by
  have hboth : -(d * a) ≤ b - a ∧ b - a ≤ d * a := abs_le.mp h
  have hble : b ≤ (1 + d) * a := by nlinarith [hboth.1, hboth.2]
  have hsum : 0 ≤ b + a := by nlinarith [ha, hb]
  have hprod : |b - a| * (b + a) ≤ d * (2 + d) * a ^ 2 := by
    have h2 : |b - a| * (b + a) ≤ (d * a) * (b + a) :=
      mul_le_mul_of_nonneg_right h hsum
    have hda : 0 ≤ d * a := le_trans (abs_nonneg _) h
    have hle : b + a ≤ (2 + d) * a := by linarith [hble]
    have h4 : (d * a) * (b + a) ≤ (d * a) * ((2 + d) * a) :=
      mul_le_mul_of_nonneg_left hle hda
    have h5 : (d * a) * ((2 + d) * a) = d * (2 + d) * a ^ 2 := by ring
    linarith
  have hsq : |b ^ 2 - a ^ 2| ≤ d * (2 + d) * a ^ 2 := by
    rw [show b ^ 2 - a ^ 2 = (b - a) * (b + a) from by ring, abs_mul,
      abs_of_nonneg hsum]
    exact hprod
  have hfac : c * b ^ 2 - c * a ^ 2 = c * (b ^ 2 - a ^ 2) := by ring
  rw [hfac, abs_mul, abs_of_nonneg hc]
  calc
    c * |b ^ 2 - a ^ 2| ≤ c * (d * (2 + d) * a ^ 2) :=
      mul_le_mul_of_nonneg_left hsq hc
    _ = (d * (2 + d)) * (c * a ^ 2) := by ring

variable {n : ℕ} {ι : Type*} [Fintype ι]

set_option maxHeartbeats 400000 in
/-- The actual complete filtered proposal time increment of the original
local-Pauli family, with baseline zero at `t = 0`:

`‖D_((U_t Q - Q)) (Y)‖ ≤ B * (Real.exp (κ * |t|) - 1) * ‖D_Q (Y)‖`.

Here `Q` is the actual `physicalFilteredProposal` of every local Pauli of the
same Gibbs state, `κ = noncommutingPauliSharpRate β K k`, and
`B = noncommutingFilteredTimeIncrementFactor β K k`. The right-hand side
vanishes at `t = 0`; no artificial factor larger than one survives at time
zero, no comparison or increment premise is supplied, and no division by the
rate is performed. -/
theorem kmsCommutatorVector_filteredLocalPauli_timeIncrement_le
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ) :
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t
            (physicalFilteredProposal (pauliProductHamiltonian w J) hH β
              (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) -
          physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ≤
      noncommutingFilteredTimeIncrementFactor β K k *
        (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ := by
  have hκ : 0 ≤ noncommutingPauliSharpRate β K k :=
    noncommutingPauliSharpRate_nonneg β K k
  have hexp1 : 0 ≤ Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hκ (abs_nonneg t)))
  have hM : 0 ≤ 2 * Real.exp (β ^ 2 * noncommutingPauliSharpRate β K k ^ 2 / 8) := by
    positivity
  have hbare : ∀ Z : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t
              (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) - Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) Z‖ ≤
      (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Z‖ :=
    fun Z => kmsCommutatorVector_localPauli_timeDifference_le w J hH β K hK0 k hk1 hk hK
      hsmall Z t
  have hgrow : ∀ s : ℝ,
      ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
          (physicalRealTimeEvolution (pauliProductHamiltonian w J) hH (-s) Y)‖ ≤
        Real.exp (noncommutingPauliSharpRate β K k * |s|) *
          ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ := by
    intro s
    have h := kmsCommutatorVector_localPauli_growth_sharp w J hH β K hK0 k hk1 hk hK hsmall Y (-s)
    simpa only [noncommutingPauliSharpRate, abs_neg] using! h
  have hscalar : ∫ s, Real.exp (noncommutingPauliSharpRate β K k * |s|)
        ∂dllProposalMeasure β ≤ 2 * Real.exp (β ^ 2 * noncommutingPauliSharpRate β K k ^ 2 / 8) :=
    integral_dllProposal_exp_abs_le β (noncommutingPauliSharpRate β K k)
  have hinc := kmsCommutatorVector_filteredProposal_timeIncrement_le
    (pauliProductHamiltonian w J) hH β t (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
    (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) - Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
    (fun p => rfl) Y
    (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1) hexp1 hbare
    (fun s => Real.exp (noncommutingPauliSharpRate β K k * |s|))
    (dllProposal_exp_abs_integrable β (noncommutingPauliSharpRate β K k)) hgrow
    (2 * Real.exp (β ^ 2 * noncommutingPauliSharpRate β K k ^ 2 / 8)) hscalar
  have hcoerce : (1 - etaCentered β (noncommutingPauliSharpRate β K k)) *
      ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ ≤
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
      (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ :=
    (kmsCommutatorVector_filteredLocalPauli_two_sided_centered w J hH β K hK0 k hk1 hk hK hsmall Y).1
  have hd : 0 < 1 - etaCentered β (noncommutingPauliSharpRate β K k) :=
    sub_pos.mpr heta
  have hP : ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ ≤
      ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ / (1 - etaCentered β (noncommutingPauliSharpRate β K k)) := by
    refine (le_div_iff₀ hd).mpr ?_
    rw [mul_comm]
    exact hcoerce
  have hcm : 0 ≤ (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1) *
      (2 * Real.exp (β ^ 2 * noncommutingPauliSharpRate β K k ^ 2 / 8)) :=
    mul_nonneg hexp1 hM
  refine le_trans hinc ?_
  have hmul := mul_le_mul_of_nonneg_left hP hcm
  calc
    (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1) *
        (2 * Real.exp (β ^ 2 * noncommutingPauliSharpRate β K k ^ 2 / 8)) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ ≤
      (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1) *
        (2 * Real.exp (β ^ 2 * noncommutingPauliSharpRate β K k ^ 2 / 8)) *
        (‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
            (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
              (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ /
          (1 - etaCentered β (noncommutingPauliSharpRate β K k))) := hmul
    _ = noncommutingFilteredTimeIncrementFactor β K k *
        (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ := by
      unfold noncommutingFilteredTimeIncrementFactor
      rw [div_eq_mul_inv]
      ring


set_option maxHeartbeats 2000000 in
/-- The complete filtered time bound with a vanishing small-time factor. The
previous complete bound carried the artificial factor
`R = (1 + η) / (1 - η) > 1` at time zero; here the factor is exactly `1` at
`t = 0` and grows only by the actual increment
`B * (Real.exp (κ * |t|) - 1)`. -/
theorem kmsCommutatorVector_filteredLocalPauli_time_le_timeIncrement
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ) :
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
        (physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y)‖ ≤
      (1 + noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1)) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ := by
  have hinc := kmsCommutatorVector_filteredLocalPauli_timeIncrement_le
    w J hH β K hK0 k hk1 hk hK hsmall heta Y (-t)
  simp only [abs_neg] at hinc
  have hsub2 : kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
      (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH (-t)
          (physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))) Y -
      kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y =
      kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH (-t)
            (physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) -
          physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y :=
    (kmsCommutatorVector_sub _ _ _ _).symm
  have hsplit : kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
      (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH (-t)
        (physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))) Y =
      kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y +
      kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH (-t)
            (physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) -
          physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y := by
    rw [← hsub2]
    abel
  have hcov : ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
        (physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y)‖ =
      ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH (-t)
          (physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))) Y‖ := by
    have h := kmsCommutatorVector_norm_evolved_family (pauliProductHamiltonian w J) hH β (-t)
      (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
      Y
    rw [neg_neg] at h
    exact h.symm
  rw [hcov, hsplit]
  have hnle := norm_add_le
    (kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
      (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y)
    (kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
      (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH (-t)
          (physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) -
        physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y)
  have hstep2 : ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ +
      ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH (-t)
            (physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) -
          physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ≤
      ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ +
      noncommutingFilteredTimeIncrementFactor β K k *
        (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ :=
    add_le_add_right hinc
      ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖
  have hstep3 : ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ +
      noncommutingFilteredTimeIncrementFactor β K k *
        (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ =
      (1 + noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1)) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ := by
    ring
  exact le_trans hnle (le_trans hstep2 (le_of_eq hstep3))

set_option maxHeartbeats 2000000 in
/-- The pointwise full DLL energy increment on every complex physical input
`X`, with the original `1 / (6 * n)` mass and `n > 0`. With
`d = noncommutingFilteredTimeIncrementFactor β K k *
  (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1)` one has
`|E_t (X) - E_0 (X)| ≤ d * (2 + d) * E_0 (X)`, from the squared-norm
elementary inequality applied to the actual filtered gradient. -/
theorem physicalDllTimePlainEnergy_abs_sub_le_timeIncrement
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (t : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β t
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X -
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      (noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1)) *
        (2 + noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1)) *
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  obtain ⟨Y, rfl⟩ := thermalSandwich_surjective
    (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef (pauliProductHamiltonian w J) hH β) X
  have hc : 0 ≤ (1 : ℝ) / (6 * (n : ℝ)) := by positivity
  have hab : |‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
        (physicalRealTimeEvolution (pauliProductHamiltonian w J) hH (-t) Y)‖ -
      ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖| ≤
      noncommutingFilteredTimeIncrementFactor β K k *
        (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ := by
    have hinc := kmsCommutatorVector_filteredLocalPauli_timeIncrement_le
      w J hH β K hK0 k hk1 hk hK hsmall heta Y t
    have hsub2 : kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t
            (physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))) Y -
        kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y =
        kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t
              (physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) -
            physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y :=
      (kmsCommutatorVector_sub _ _ _ _).symm
    have hcov : ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
          (physicalRealTimeEvolution (pauliProductHamiltonian w J) hH (-t) Y)‖ =
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t
            (physicalFilteredProposal (pauliProductHamiltonian w J) hH β
              (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))) Y‖ := by
      have h := kmsCommutatorVector_norm_evolved_family (pauliProductHamiltonian w J) hH β t
        (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y
      exact h.symm
    rw [hcov]
    have h1 : |‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t
            (physicalFilteredProposal (pauliProductHamiltonian w J) hH β
              (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))) Y‖ -
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖| ≤
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t
              (physicalFilteredProposal (pauliProductHamiltonian w J) hH β
                (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) -
            physicalFilteredProposal (pauliProductHamiltonian w J) hH β
              (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ := by
      have h0 := abs_norm_sub_norm_le
        (kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t
            (physicalFilteredProposal (pauliProductHamiltonian w J) hH β
              (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))) Y)
        (kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y)
      rw [hsub2] at h0
      exact h0
    exact le_trans h1 hinc
  have hEt : physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β t
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
      (thermalSandwich (hermGibbs (pauliProductHamiltonian w J) hH β) Y) =
      (1 / (6 * (n : ℝ))) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
          (physicalRealTimeEvolution (pauliProductHamiltonian w J) hH (-t) Y)‖ ^ 2 := by
    rw [physicalDllTimePlainEnergy_eq_filteredGradient hn (pauliProductHamiltonian w J) hH β t Y,
      physicalPauliFilteredGradient_eq_kmsCommutatorVector_norm_sq]
  have hE0 : physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
      (thermalSandwich (hermGibbs (pauliProductHamiltonian w J) hH β) Y) =
      (1 / (6 * (n : ℝ))) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ^ 2 := by
    rw [physicalDllPlainEnergy_eq_filteredGradient hn (pauliProductHamiltonian w J) hH β Y,
      physicalPauliFilteredGradient_eq_kmsCommutatorVector_norm_sq]
  rw [hEt, hE0]
  exact abs_sq_mass_difference_le _ _ _ _ (norm_nonneg _) (norm_nonneg _) hc hab

end QuantumAlgorithmResearch.GibbsParentHamiltonian
