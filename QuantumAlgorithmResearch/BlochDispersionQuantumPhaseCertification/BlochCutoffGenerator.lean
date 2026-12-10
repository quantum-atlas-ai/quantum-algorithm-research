module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochLayerIntervals
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Certified assembly of the public segment evaluator
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

/-- A certificate carries transcendental enclosures and the replay result
of the rational layer calculation, indexed by the actual label and mode. -/
public structure CheckedLayerMode {M : ℕ} (label : Option (Fin M)) (j : ℕ) where
  κ : LayerInterval
  α : LayerInterval
  β : LayerInterval
  hyperbolic : List LayerHyperbolic
  energy : LayerInterval
  kappa : κ.Encloses (modeKappa j)
  alpha : α.Encloses (modeAlpha j)
  beta : β.Encloses (modeBeta j)
  layers : List.Forall₂ (fun l : ℚ × ℚ => fun b : LayerHyperbolic =>
    b.cosh.Encloses (Real.cosh (modeKappa j*l.1)) ∧ b.sinh.Encloses (Real.sinh (modeKappa j*l.1)))
    (normalRationalLayers label) hyperbolic
  checked : publicLayerModeInterval label κ α β hyperbolic = some energy

public theorem CheckedLayerMode.sound {M : ℕ} {label : Option (Fin M)} {j : ℕ}
    (h : CheckedLayerMode label j) (hj : 0 < j) : h.energy.Encloses (normalModeVariational label j) :=
  publicLayerModeInterval_sound label j hj h.κ h.α h.β h.hyperbolic h.energy
    h.kappa h.alpha h.beta h.layers h.checked

/-- Add all rational midpoints and radii of a finite certificate family. -/
@[expose] public def intervalSum {ι : Type*} (s : Finset ι) (f : ι → LayerInterval) : LayerInterval :=
  ⟨∑ i ∈ s, (f i).midpoint,∑ i ∈ s, (f i).radius⟩

private theorem intervalSum_sound {ι : Type*} (s : Finset ι) (f : ι → LayerInterval) (g : ι → ℝ)
    (h : ∀ i ∈ s, (f i).Encloses (g i)) : (intervalSum s f).Encloses (∑ i ∈ s, g i) := by
  unfold LayerInterval.Encloses intervalSum
  push_cast
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)

/-- Rational absolute tail allowance for the empty positive-mode series. -/
@[expose] public def emptyTail (K : ℕ) : ℚ := 912 * (1/4096)^2 / (3 * (K : ℚ)^3)

/-- The empty positive series uses its own public finite layer data and the
absolute quartic tail. It can be calculated once and reused by all labels. -/
private theorem emptyTail_sound {M : ℕ} (K : ℕ) (hK : 0 < K) :
    (⟨0,emptyTail K⟩ : LayerInterval).Encloses (
      (∑' j : ℕ, if 0 < j then normalModeVariational (none : Option (Fin M)) j else 0) -
        ∑ i : Fin K, normalModeVariational (none : Option (Fin M)) (i.val+1)) := by
  let f := fun j : ℕ => if 0 < j then normalModeVariational (none : Option (Fin M)) j else 0
  have ht := marked_series_truncation f (912 * (1/4096)^2) (by positivity) K hK
    (fun j hj => by simpa only [f,ite_eq_left hj] using normalModeVariational_quartic none j hj)
  rw [Finset.sum_range_succ', show f 0 = 0 from rfl,add_zero] at ht
  simp only [f, Nat.zero_lt_succ, ite_true] at ht
  rw [Finset.sum_range] at ht
  simpa [LayerInterval.Encloses,emptyTail,f] using ht

private theorem materialModalCutoff_marked {M : ℕ} (i : Fin M) :
    materialModalCutoff (some i) = zeroModeEnergy (some i) +
      (∑' j : ℕ, if 0 < j then normalModeVariational (none : Option (Fin M)) j else 0) +
        ∑ j : Fin 4, (normalModeVariational (some i) (j.val+1) - normalModeVariational (none : Option (Fin M)) (j.val+1)) := by
  change materialModalEnergy (none : Option (Fin M)) + ∑ j ∈ Finset.range (4+1), materialModeDifference i j = _
  rw [Finset.sum_range_succ', Finset.sum_range]
  simp only [materialModeDifference, Nat.zero_lt_succ,ite_true, Nat.lt_irrefl, ite_false,materialModalEnergy]
  ring

/-- The finite marked correction needs just the first four positive modes
of the marked and empty cells in addition to their exact zero-mode work. -/
public abbrev MarkLayerModes {M : ℕ} (label : Option (Fin M)) : Type :=
  match label with
  | none => Unit
  | some i => ∀ j : Fin 4, CheckedLayerMode (some i) (j.val+1) × CheckedLayerMode (none : Option (Fin M)) (j.val+1)

/-- Construct the enclosure to be consumed by the phase evaluator, with
one shared empty-cell interval and a fixed-size correction per label. -/
@[expose] public def publicCutoffInterval {M : ℕ} (K : ℕ)
    (base : ∀ j : Fin K, CheckedLayerMode (none : Option (Fin M)) (j.val+1))
    (label : Option (Fin M)) (marked : MarkLayerModes label) : LayerInterval :=
  let common := (intervalSum Finset.univ fun j => (base j).energy).add ⟨0,emptyTail K⟩
  let zero := LayerInterval.point (rationalZeroMode label)
  match label with
  | none => zero.add common
  | some _ =>
    let correction := intervalSum Finset.univ fun j : Fin 4 =>
      ((marked j).1.energy).sub (marked j).2.energy
    (zero.add common).add correction

public theorem publicCutoffInterval_sound {M : ℕ} (K : ℕ) (hK : 0 < K)
    (base : ∀ j : Fin K, CheckedLayerMode (none : Option (Fin M)) (j.val+1))
    (label : Option (Fin M)) (marked : MarkLayerModes label) :
    (publicCutoffInterval K base label marked).Encloses (materialModalCutoff label) := by
  have hbase := intervalSum_sound Finset.univ (fun j : Fin K => (base j).energy)
    (fun j => normalModeVariational (none : Option (Fin M)) (j.val+1))
    (fun j _ => (base j).sound (Nat.succ_pos _))
  have hc := LayerInterval.add_ok hbase (emptyTail_sound (M := M) K hK)
  rw [add_sub_cancel] at hc
  have hzero := LayerInterval.point_ok (rationalZeroMode label)
  rw [rationalZeroMode_correct] at hzero
  cases label with
  | none => exact LayerInterval.add_ok hzero hc
  | some i =>
    have hmark := intervalSum_sound Finset.univ (fun j : Fin 4 => ((marked j).1.energy).sub (marked j).2.energy)
      (fun j => normalModeVariational (some i) (j.val+1) - normalModeVariational (none : Option (Fin M)) (j.val+1))
      (fun j _ => LayerInterval.sub_ok ((marked j).1.sound (Nat.succ_pos _)) ((marked j).2.sound (Nat.succ_pos _)))
    rw [materialModalCutoff_marked]
    exact LayerInterval.add_ok (LayerInterval.add_ok hzero hc) hmark

/-- The output coefficient is computed by the common interval assembly.
The tolerance check bounds the computed radius and the inverse speed. -/
@[expose] public def publicVerifiedCutoff {M : ℕ} (K : ℕ) (hK : 0 < K)
    (base : ∀ j : Fin K, CheckedLayerMode (none : Option (Fin M)) (j.val+1))
    (label : Option (Fin M)) (marked : MarkLayerModes label) (invSpeed : ℚ)
    (hWidth : ((publicCutoffInterval K base label marked).radius : ℝ) ≤ exchangeWidth M / 1048576)
    (hSpeed : |((publicCutoffInterval K base label marked).midpoint : ℝ)| *
      |(invSpeed : ℝ) - (2 * blochSpeed)⁻¹| ≤ exchangeWidth M / 32768) :
    VerifiedCutoff label := by
  let I := publicCutoffInterval K base label marked
  have h := abs_le.mp (publicCutoffInterval_sound K hK base label marked)
  refine ⟨I.midpoint-I.radius,I.midpoint+I.radius,invSpeed,?_,?_,?_,?_⟩
  · push_cast
    linarith only [h.1]
  · push_cast
    linarith only [h.2]
  · push_cast
    linarith only [hWidth]
  · have he : (I.midpoint-I.radius+(I.midpoint+I.radius))/2 = I.midpoint := by ring
    rw [he]
    exact hSpeed

/-- A single generator stores the shared public baseline and checks each
label-specific correction against the same accuracy budget. -/
public structure SharedCutoffCertificate (M : ℕ) where
  cutoff : ℕ
  cutoff_pos : 0 < cutoff
  base : ∀ j : Fin cutoff, CheckedLayerMode (none : Option (Fin M)) (j.val+1)
  marked : ∀ label : Option (Fin M), MarkLayerModes label
  invSpeed : ℚ
  width : ∀ label : Option (Fin M),
    ((publicCutoffInterval cutoff base label (marked label)).radius : ℝ) ≤ exchangeWidth M / 1048576
  inverseError : ∀ label : Option (Fin M), |((publicCutoffInterval cutoff base label (marked label)).midpoint : ℝ)| *
    |(invSpeed : ℝ) - (2*blochSpeed)⁻¹| ≤ exchangeWidth M / 32768

/-- Evaluate the interval expression for the label that was returned. -/
@[expose] public def SharedCutoffCertificate.evaluate {M : ℕ} (data : SharedCutoffCertificate M)
    (label : Option (Fin M)) : VerifiedCutoff label :=
  publicVerifiedCutoff data.cutoff data.cutoff_pos data.base label (data.marked label) data.invSpeed
    (data.width label) (data.inverseError label)

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
