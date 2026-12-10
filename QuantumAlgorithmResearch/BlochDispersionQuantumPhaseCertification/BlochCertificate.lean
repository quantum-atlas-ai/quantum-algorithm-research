module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochModes
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochSchur
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochSearch

import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Uniform selected-band certificate for the single-exchange family
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

/-- The actual separated positive-mode frequency of the tangential profile. -/
@[expose] public noncomputable def modeKappa (j : ℕ) : ℝ := 2 * Real.pi * j

/-- The normalized tangential coefficient includes its parity sign. -/
@[expose] public noncomputable def modeFactor (j : ℕ) : ℝ :=
  2 * Real.sqrt (4097 / 8193) * Real.sin (modeKappa j / 4)

/-- The two coefficients of the separated normal source after simplifying
the tangential normalization for s = 4097/4096. -/
@[expose] public noncomputable def modeAlpha (j : ℕ) : ℝ :=
  (8 / 8193) * modeFactor j / modeKappa j

/-- The constant part of the separated normal source. -/
@[expose] public noncomputable def modeBeta (j : ℕ) : ℝ :=
  (6 / 8193) * modeFactor j / modeKappa j

/-- The sup majorant of the affine source on conductivity values in [1,2]. -/
@[expose] public noncomputable def sourceMajorant (j : ℕ) : ℝ :=
  2 * |modeAlpha j| + |modeBeta j|

/-- The positive frequencies grow at least linearly with mode number. -/
public theorem kappa_lower (j : ℕ) : 6 * (j : ℝ) ≤ modeKappa j := by
  unfold modeKappa
  have h : 6 ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

/-- The concrete modal source satisfies the inverse-frequency bound. -/
public theorem sourceMajorant_bound (j : ℕ) (hj : 0 < j) :
    sourceMajorant j ≤ 76 * (1 / 4096) / modeKappa j := by
  have hk : 0 < modeKappa j := lt_of_lt_of_le
    (by positivity : (0 : ℝ) < 6 * (j : ℝ)) (kappa_lower j)
  have hroot : Real.sqrt (4097 / 8193 : ℝ) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hf : |modeFactor j| ≤ 2 := by
    unfold modeFactor
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have h := mul_le_mul hroot (Real.abs_sin_le_one (modeKappa j / 4)) (abs_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith only [h]
  unfold sourceMajorant modeAlpha modeBeta
  rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_pos hk,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 8193),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 8193)]
  have h₁ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf
    (by norm_num : (0 : ℝ) ≤ 8 / 8193)) hk.le
  have h₂ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf
    (by norm_num : (0 : ℝ) ≤ 6 / 8193)) hk.le
  have h₃ : (2 * ((8 / 8193 : ℝ) * 2) + (6 / 8193) * 2) / modeKappa j ≤
      76 * (1 / 4096) / modeKappa j := div_le_div_of_nonneg_right (by norm_num) hk.le
  rw [add_div, mul_div_assoc] at h₃
  linarith only [h₁, h₂, h₃]

/-- A periodic one-dimensional energy test. The derivative is tied to
the value by its absolutely continuous representative on a whole period. -/
public structure PeriodicLineField (𝕜 : Type*) [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜] where
  value : ℝ → 𝕜
  derivative : ℝ → 𝕜
  valueL2 : MemLp value 2 cellMeasure
  derivativeL2 : MemLp derivative 2 cellMeasure
  primitive : ∀ y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
    value y = value (-(1 / 2)) + ∫ t in (-(1 / 2 : ℝ))..y, derivative t
  seam : value (-(1 / 2)) = value (1 / 2)

/-- The normal weak equation on every periodic energy test. -/
@[expose] public noncomputable def NormalModeEquation {M : ℕ} (label : Option (Fin M))
    (j : ℕ) (v : PeriodicLineField ℝ) : Prop :=
  ∀ test : PeriodicLineField ℝ,
    modeEnergy (modeAlpha j) (modeBeta j) (normalProfile label) test.value =
      ∫ y, normalProfile label y * modeCross (modeKappa j)
        v.value test.value v.derivative test.derivative y ∂cellMeasure

/-- Continuous normal-mode witnesses for the concrete pair of material profiles.
Their cross tests are the two opposite weak equations on the period. -/
public structure SeparatedMode {M : ℕ} (i : Fin M) (j : ℕ) where
  empty : ℝ → ℝ
  marked : ℝ → ℝ
  emptyDerivative : ℝ → ℝ
  markedDerivative : ℝ → ℝ
  emptyPeriodic : PeriodicLineField ℝ
  markedPeriodic : PeriodicLineField ℝ
  empty_value : emptyPeriodic.value = empty
  marked_value : markedPeriodic.value = marked
  empty_derivative : emptyPeriodic.derivative = emptyDerivative
  marked_derivative : markedPeriodic.derivative = markedDerivative
  emptyWeak : NormalModeEquation (none : Option (Fin M)) j emptyPeriodic
  markedWeak : NormalModeEquation (some i) j markedPeriodic
  integrableSource :
    ∀ (q v : ℝ → ℝ), (q = normalProfile (none : Option (Fin M)) ∨ q = normalProfile (some i)) →
      (v = empty ∨ v = marked) → Integrable (fun y => modeSource (modeAlpha j) (modeBeta j) q y * v y) cellMeasure
  integrableEmptyCross : Integrable (fun y => normalProfile (none : Option (Fin M)) y *
    modeCross (modeKappa j) empty marked emptyDerivative markedDerivative y) cellMeasure
  integrableMarkedCross : Integrable (fun y => normalProfile (some i) y *
    modeCross (modeKappa j) empty marked emptyDerivative markedDerivative y) cellMeasure
  valueBound : ∀ y, |empty y| ≤ sourceMajorant j / (modeKappa j)^2 ∧
    |marked y| ≤ sourceMajorant j / (modeKappa j)^2
  derivativeBound : ∀ y, |emptyDerivative y| ≤ 7 * sourceMajorant j / modeKappa j ∧
    |markedDerivative y| ≤ 7 * sourceMajorant j / modeKappa j


/-- Test the empty material's actual weak equation with the marked solution. -/
public theorem SeparatedMode.emptyTest {M : ℕ} {i : Fin M} {j : ℕ} (S : SeparatedMode i j) :
    modeEnergy (modeAlpha j) (modeBeta j) (normalProfile (none : Option (Fin M))) S.marked =
      ∫ y, normalProfile (none : Option (Fin M)) y *
        modeCross (modeKappa j) S.empty S.marked S.emptyDerivative S.markedDerivative y ∂cellMeasure := by
  simpa only [S.empty_value, S.marked_value, S.empty_derivative, S.marked_derivative] using
    S.emptyWeak S.markedPeriodic

/-- Test the marked material's actual weak equation with the empty solution. -/
public theorem SeparatedMode.markedTest {M : ℕ} {i : Fin M} {j : ℕ} (S : SeparatedMode i j) :
    modeEnergy (modeAlpha j) (modeBeta j) (normalProfile (some i)) S.empty =
      ∫ y, normalProfile (some i) y *
        modeCross (modeKappa j) S.empty S.marked S.emptyDerivative S.markedDerivative y ∂cellMeasure := by
  have h := S.markedWeak S.emptyPeriodic
  simp only [S.empty_value, S.marked_value, S.empty_derivative, S.marked_derivative] at h
  rw [h]
  congr 1
  funext y
  unfold modeCross
  ring

/-- The actual continuous zero-mode contribution has a one-dimensional
primitive on the half-cell and its reflected contribution. -/
@[expose] public noncomputable def zeroModeEnergy {M : ℕ} (label : Option (Fin M)) : ℝ :=
  (2 * (8194 / 8193 : ℝ)^2 / (8193 / 8192)) *
    ∫ y in (0 : ℝ)..1 / 2,
      (∫ t in (0 : ℝ)..y, normalProfile label t - 3 / 2)^2 / normalProfile label y

/-- The term at index j is the difference of two actual mode pairings; the
zero index instead uses the continuous corrector primitive. -/
@[expose] public noncomputable def modeDifference {M : ℕ} (i : Fin M)
    (modes : ∀ j : ℕ, 0 < j → SeparatedMode i j) (j : ℕ) : ℝ :=
  if hj : 0 < j then
    modeEnergy (modeAlpha j) (modeBeta j) (normalProfile (some i)) (modes j hj).marked -
      modeEnergy (modeAlpha j) (modeBeta j) (normalProfile (none : Option (Fin M))) (modes j hj).empty
  else zeroModeEnergy (some i) - zeroModeEnergy (none : Option (Fin M))

/-- The true positive-mode difference has the quartic tail envelope. -/
public theorem separatedMode_quartic {M : ℕ} (i : Fin M)
    (modes : ∀ j : ℕ, 0 < j → SeparatedMode i j) (j : ℕ) (hj : 0 < j) :
    |modeDifference i modes j| ≤ 912 * exchangeWidth M * (1 / 4096 : ℝ)^2 / (j : ℝ)^4 := by
  let m := modes j hj
  have hk : 0 < modeKappa j := lt_of_lt_of_le
    (by positivity : (0 : ℝ) < 6 * (j : ℝ)) (kappa_lower j)
  have hG : 0 ≤ sourceMajorant j := by unfold sourceMajorant; positivity
  have hα : |modeAlpha j| ≤ sourceMajorant j / 2 := by
    unfold sourceMajorant
    linarith only [abs_nonneg (modeBeta j)]
  obtain ⟨hInt, hmass⟩ := normalProfile_mark_mass i
  have hh : 0 ≤ exchangeWidth M := by unfold exchangeWidth; positivity
  have hc := modeEnergy_envelope (modeAlpha j) (modeBeta j) (modeKappa j) (sourceMajorant j)
    (4 * exchangeWidth M) (normalProfile (none : Option (Fin M))) (normalProfile (some i))
    m.empty m.marked m.emptyDerivative m.markedDerivative hk hG hα hInt hmass
    m.valueBound m.derivativeBound m.integrableSource m.integrableEmptyCross m.integrableMarkedCross
    m.emptyTest m.markedTest
  rw [modeDifference, dite_eq_left hj]
  exact modal_quartic_from_cross j _ _ _ _ _ hj (kappa_lower j) hh hG (sourceMajorant_bound j hj) hc

/-- Computing modes 0 through 4 suffices for the stated per-label tail budget.
The cutoff does not depend on the labeling or its mode values. -/
public theorem separatedMode_fixed_cutoff {M : ℕ} (i : Fin M)
    (modes : ∀ j : ℕ, 0 < j → SeparatedMode i j) :
    |(∑' j, modeDifference i modes j) - ∑ j ∈ Finset.range 5, modeDifference i modes j| ≤
      exchangeWidth M / 1048576 := by
  have hh : 0 ≤ exchangeWidth M := by unfold exchangeWidth; positivity
  have h := marked_series_truncation (modeDifference i modes)
    (912 * exchangeWidth M * (1 / 4096 : ℝ)^2) (by positivity) 4 (by decide)
    (separatedMode_quartic i modes)
  refine h.trans ?_
  norm_num
  linarith only [hh]

/-- Algebraic input for the Schur remainder estimate at a specified scalar
energy. The material application fixes that scalar by a variational definition. -/
public structure LowestSchur {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c θ eig energyZero : ℝ) where
  K : H →L[ℝ] H
  L : H →L[ℝ] H
  Ainv : H →L[ℝ] H
  Vplus : H →L[ℝ] H
  Vminus : H →L[ℝ] H
  source : H
  lower : θ^2 ≤ eig
  upper : eig ≤ 3 * θ^2
  Knorm : ‖K‖ ≤ 4 / 3
  Lnorm : ‖L‖ ≤ 8 / 36
  Anorm : ‖Ainv‖ ≤ 1 / 36
  sourceNorm : ‖source‖^2 ≤ 2
  invPlus : (1 + (θ • K + (θ^2 • L - eig • Ainv))) * Vplus = 1
  invMinus : (1 + (-(θ • K) + (θ^2 • L - eig • Ainv))) * Vminus = 1
  evenPairing : ⟪Vplus source, source⟫_ℝ = ⟪Vminus source, source⟫_ℝ
  zeroPairing : ⟪source, source⟫_ℝ = energyZero
  eliminated : eig = c^2 * θ^2 - θ^4 * ⟪Vplus source, source⟫_ℝ

/-- A genuine preconditioned Schur block supplies the fifth-order estimate. -/
public theorem LowestSchur.frequency_error {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {c θ eig energyZero : ℝ} (S : LowestSchur (H := H) c θ eig energyZero)
    (hc : 1 ≤ c) (hθ : 0 ≤ θ) (hmax : θ ≤ 1 / 4) :
    |Real.sqrt eig - (c * θ - energyZero / (2 * c) * θ^3)| ≤ 8 * θ^5 := by
  obtain ⟨hE, hd⟩ := symmetric_schur_energy_bounds S.K S.L S.Ainv S.Vplus S.Vminus S.source θ eig
    hθ hmax ((sq_nonneg θ).trans S.lower) S.upper S.Knorm S.Lnorm S.Anorm S.sourceNorm
    S.invPlus S.invMinus S.evenPairing
  rw [S.zeroPairing] at hd
  exact sqrt_schur_fifth c θ eig _ energyZero hc hθ S.lower S.eliminated hE hd

/-- The selected-band budget is valid at every frequency and every allowed
propagation time, with the correct c, eta and time normalization. -/
public theorem selected_band_phase (c η T₀ kmax eps γ : ℝ)
    (eigenvalue : ℝ → ℝ) (d dHat : ℝ)
    (hη : 0 < η) (hT : 0 ≤ T₀) (hkmax : 0 ≤ kmax) (hγ : 0 ≤ γ)
    (hscale : (η * kmax)^2 ≤ γ / 256)
    (heps : T₀ * kmax^3 * γ / 8 ≤ eps)
    (hf : ∀ θ, 0 ≤ θ → θ ≤ η * kmax →
       |Real.sqrt (eigenvalue θ) - (c * θ + d * θ^3)| ≤ 8 * θ^5)
    (hd : |d - dHat| ≤ γ / 32) :
    ∀ k t : ℝ, 0 ≤ k → k ≤ kmax → 0 ≤ t → t ≤ T₀ / η^2 →
      t * |Real.sqrt (eigenvalue (η*k)) / η - (c * k + η^2 * dHat * k^3)| ≤ eps := by
  intro k t hk hkk ht htt
  have hθ : 0 ≤ η * k := mul_nonneg hη.le hk
  have hθmax : η * k ≤ η * kmax := mul_le_mul_of_nonneg_left hkk hη.le
  have hpow : (η * k)^2 ≤ γ / 256 := (pow_le_pow_left₀ hθ hθmax 2).trans hscale
  have htime : t * η^2 ≤ T₀ := (le_div_iff₀ (by positivity)).mp htt
  have hfreq : k^3 ≤ kmax^3 := pow_le_pow_left₀ hk hkk 3
  have htot : γ / 32 + 8 * (η * k)^2 ≤ γ / 16 := by linarith only [hpow]
  have core := cubic_phase_bound c η k t (Real.sqrt (eigenvalue (η * k))) d dHat
    (γ / 32) hη hk ht (hf _ hθ hθmax) hd
  calc
    _ ≤ _ := core
    _ = (t * η^2) * k^3 * (γ / 32 + 8 * (η * k)^2) := by ring
    _ ≤ (T₀ * kmax^3) * (γ / 16) :=
      mul_le_mul (mul_le_mul htime hfreq (by positivity) hT) htot (by positivity) (by positivity)
    _ ≤ eps := by
      have hn : 0 ≤ T₀ * kmax^3 * γ := by positivity
      linarith only [hn, heps]

/-- The proven modal representation of the label's zero-angle Schur energy. -/
@[expose] public noncomputable def labeledEnergy {M : ℕ} (emptyEnergy : ℝ)
    (modes : ∀ (i : Fin M) (j : ℕ), 0 < j → SeparatedMode i j) :
    Option (Fin M) → ℝ
  | none => emptyEnergy
  | some i => emptyEnergy + ∑' j, modeDifference i (modes i) j

/-- The evaluator only needs a public empty baseline, the exact zero-mode
change, and the positive modes up to four. -/
@[expose] public noncomputable def labeledCutoff {M : ℕ} (emptyEnergy : ℝ)
    (modes : ∀ (i : Fin M) (j : ℕ), 0 < j → SeparatedMode i j) :
    Option (Fin M) → ℝ
  | none => emptyEnergy
  | some i => emptyEnergy + ∑ j ∈ Finset.range 5, modeDifference i (modes i) j

/-- The same tail radius is valid before the label is known. -/
public theorem labeledCutoff_error {M : ℕ} (emptyEnergy : ℝ)
    (modes : ∀ (i : Fin M) (j : ℕ), 0 < j → SeparatedMode i j) (label : Option (Fin M)) :
    |labeledEnergy emptyEnergy modes label - labeledCutoff emptyEnergy modes label| ≤
      exchangeWidth M / 1048576 := by
  cases label with
  | none => simp only [labeledEnergy, labeledCutoff, sub_self, abs_zero]; unfold exchangeWidth; positivity
  | some i =>
    simp only [labeledEnergy, labeledCutoff, add_sub_add_left_eq_sub]
    exact separatedMode_fixed_cutoff i (modes i)

/-- Combine actual modal truncation, finite evaluator accuracy and rational
rounding to certify the returned coefficient for the whole promise family. -/
public theorem labeled_dispersion_error {M : ℕ} (emptyEnergy : ℝ)
    (modes : ∀ (i : Fin M) (j : ℕ), 0 < j → SeparatedMode i j)
    (label : Option (Fin M)) (c : ℝ) (hc : 1 ≤ c) (approxEnergy dHat : ℚ)
    (hEval : |labeledCutoff emptyEnergy modes label - (approxEnergy : ℝ)| ≤
      exchangeWidth M / 1048576)
    (hRound : |(dHat : ℝ) + (approxEnergy : ℝ) / (2 * c)| ≤ exchangeWidth M / 32768) :
    |- (labeledEnergy emptyEnergy modes label / (2 * c)) - (dHat : ℝ)| ≤
      (exchangeWidth M / 512) / 32 := by
  let E := labeledEnergy emptyEnergy modes label
  let h := exchangeWidth M
  have hh : 0 ≤ h := by unfold h exchangeWidth; positivity
  have hc₂ : 0 < 2 * c := by linarith only [hc]
  have hApprox : |E - (approxEnergy : ℝ)| ≤ h / 524288 := by
    have he := (abs_sub_le E (labeledCutoff emptyEnergy modes label) (approxEnergy : ℝ)).trans
      (add_le_add (labeledCutoff_error emptyEnergy modes label) hEval)
    change |E - (approxEnergy : ℝ)| ≤ h / 1048576 + h / 1048576 at he
    linarith only [he]
  have hs :
      - (E / (2 * c)) - (dHat : ℝ) =
        - ((E - (approxEnergy : ℝ)) / (2 * c)) -
          ((dHat : ℝ) + (approxEnergy : ℝ) / (2 * c)) := by
    ring
  rw [hs]
  have ht := abs_sub_le (-((E - (approxEnergy : ℝ)) / (2 * c))) 0
    ((dHat : ℝ) + (approxEnergy : ℝ) / (2 * c))
  rw [sub_zero, zero_sub, abs_neg, abs_neg, abs_div, abs_of_pos hc₂] at ht
  have hdiv : |E - (approxEnergy : ℝ)| / (2 * c) ≤ h / 1048576 := by
    apply (div_le_iff₀ hc₂).mpr
    have hm := mul_le_mul_of_nonneg_left hc (show 0 ≤ h / 524288 by positivity)
    nlinarith only [hm, hApprox]
  change _ ≤ (h / 512) / 32
  change _ ≤ h / 32768 at hRound
  linarith only [ht, hdiv, hRound, hh]

/-- The original algebraic phase budget with an externally supplied spectral
branch. Physical certification uses the material-indexed variational objects
and the executed tape in BlochSeparation. -/
public theorem single_exchange_band_certificate {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (m : ℕ) (hM : 16 ≤ 2^m) (emptyEnergy : ℝ)
    (modes : ∀ (i : Fin (2^m)) (j : ℕ), 0 < j → SeparatedMode i j)
    (eig : Option (Fin (2^m)) → ℝ → ℝ)
    (branch : ∀ label θ, 0 ≤ θ → θ ≤ 1 / 4 →
       LowestSchur (H := H) (Real.sqrt (4097 / 2731)) θ (eig label θ) (labeledEnergy emptyEnergy modes label))
    (approxEnergy dHat : Option (Fin (2^m)) → ℚ)
    (hEval : ∀ label, |labeledCutoff emptyEnergy modes label - (approxEnergy label : ℝ)| ≤
      exchangeWidth (2^m) / 1048576)
    (hRound : ∀ label, |(dHat label : ℝ) + (approxEnergy label : ℝ) / (2 * Real.sqrt (4097 / 2731))| ≤
      exchangeWidth (2^m) / 32768)
    (η T₀ kmax eps : ℝ)
    (hη : 0 < η) (hT : 0 ≤ T₀) (hK : 0 ≤ kmax) (hband : η * kmax ≤ 1 / 4)
    (hscale : (η * kmax)^2 ≤ (exchangeWidth (2^m) / 512) / 256)
    (heps : T₀ * kmax^3 * (exchangeWidth (2^m) / 512) / 8 ≤ eps) :
    (blochSearchIR m).countP SearchInstruction.isRaw = 2 * searchRounds (2^m) + 1 ∧
    (blochSearchIR m).length = m + searchRounds (2^m) * (6 * m + 6) + 3 ∧
    (3 / 4 ≤ (Real.sin ((2 * (searchRounds (2^m) : ℝ) + 1) *
      Real.arcsin (1 / Real.sqrt ((2^m : ℕ) : ℝ))))^2) ∧
    ∀ label, staticSpeedSquared label = 4097 / 2731 ∧
      ∀ k t : ℝ, 0 ≤ k → k ≤ kmax → 0 ≤ t → t ≤ T₀ / η^2 →
        t * |Real.sqrt (eig label (η*k)) / η -
          (Real.sqrt (4097 / 2731) * k + η^2 * (dHat label : ℝ) * k^3)| ≤ eps := by
  refine ⟨(blochSearchIR_counts m).1, (blochSearchIR_counts m).2,
    searchRounds_success (2^m) hM, fun label => ⟨staticSpeedSquared_common label, ?_⟩⟩
  let c := Real.sqrt (4097 / 2731 : ℝ)
  have hc : 1 ≤ c := by
    change 1 ≤ Real.sqrt (4097 / 2731 : ℝ)
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hf (θ : ℝ) (hθ : 0 ≤ θ) (hr : θ ≤ η * kmax) :
      |Real.sqrt (eig label θ) - (c * θ + (-(labeledEnergy emptyEnergy modes label / (2 * c))) * θ^3)| ≤
        8 * θ^5 := by
    simpa only [neg_mul, ← sub_eq_add_neg] using
      (branch label θ hθ (hr.trans hband)).frequency_error hc hθ (hr.trans hband)
  exact selected_band_phase c η T₀ kmax eps (exchangeWidth (2^m) / 512)
    (eig label) (-(labeledEnergy emptyEnergy modes label / (2 * c))) (dHat label)
    hη hT hK (by unfold exchangeWidth; positivity) hscale heps hf
    (labeled_dispersion_error emptyEnergy modes label c hc _ _ (hEval label) (hRound label))

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
