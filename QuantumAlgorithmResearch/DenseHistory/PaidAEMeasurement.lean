import QuantumAlgorithmResearch.DenseHistory.PaidAECommonFrame
import Qatlib.Concepts.GramQueryCore.GramRealization.GramQueryRealizationConsumers
import Qatlib.Concepts.SpectralReadout.PhaseReadout.BornPerturbation
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
open Qatlib.Concepts.BlockEncoding.EncodingCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GramQueryCore.GramRealization
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
The actual counter reader in the common physical layout, without
postselection on any other coordinate. The finite sums below specify Born
events only; they do not construct a circuit by enumerating counter labels.

The existing common frame sends its complete logical zero seed to the
complete physical zero string. On any logical vector it preserves the
probability of an arbitrary set of counter labels. An error between two
normalized full states therefore costs at most twice their Hilbert error
for the entire event, independently of the number of labels.

This module does not identify an AE reference program with the Frozen
counted circuit, or assert a BHMT law for an actual native program. All
frame identities allow h=0 and D=0; an actual program requiring r : Fin D
still needs a genuine such wire, and the BHMT theorem has its own range.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PaidAEMeasurement

open Matrix Qatlib
open scoped Classical BigOperators Matrix.Norms.L2Operator

def seed (h D : ℕ) : PaidAECommonFrame.Logical h D :=
  (ZeroStr h, (false, ZeroStr D))

theorem point_seed_zero (h D : ℕ) :
    PaidAECommonFrame.point h D (seed h D) = ZeroStr (PaidAECommonFrame.physicalWidth h D) := by
  apply PaidAECommonFrame.physical_ext h D
  · simpa only [ZeroStr] using PaidAECommonFrame.point_guard h D (seed h D)
  · simpa only [ZeroStr] using PaidAECommonFrame.point_eigen h D (seed h D)
  · intro i
    simpa only [seed, ZeroStr] using PaidAECommonFrame.point_counter h D (seed h D) i
  · simpa only [seed, ZeroStr] using PaidAECommonFrame.point_ae h D (seed h D)
  · intro i
    simpa only [seed, ZeroStr] using PaidAECommonFrame.point_data h D (seed h D) i
  · intro i
    simpa only [ZeroStr] using PaidAECommonFrame.point_ladder h D (seed h D) i
  · intro i
    simpa only [ZeroStr] using PaidAECommonFrame.point_comparison h D (seed h D) i
  · simpa only [ZeroStr] using PaidAECommonFrame.point_and h D (seed h D)

theorem frame_seed_zero (h D : ℕ) :
    PaidAECommonFrame.frame h D *ᵥ Qatlib.Foundations.PureStateMath.Ket (seed h D) = Qatlib.Foundations.PureStateMath.Ket (ZeroStr (PaidAECommonFrame.physicalWidth h D)) := by
  rw [PaidAECommonFrame.frame_ket, point_seed_zero]

/-- A finite address reader of the actual counter wires. -/
def counterRead (h D : ℕ) (z : Reg (PaidAECommonFrame.physicalWidth h D)) : Reg h :=
  fun i => z (PaidAECommonFrame.counterEmbedding h D i)

def label (h D : ℕ) (z : Reg (PaidAECommonFrame.physicalWidth h D)) : Fin (2^h) :=
  bitVecEquiv h (counterRead h D z)

theorem counterRead_point (h D : ℕ) (u : PaidAECommonFrame.Logical h D) :
    counterRead h D (PaidAECommonFrame.point h D u) = u.1 := by
  funext i
  exact PaidAECommonFrame.point_counter h D u i

theorem label_point (h D : ℕ) (u : PaidAECommonFrame.Logical h D) :
    label h D (PaidAECommonFrame.point h D u) = bitVecEquiv h u.1 := by
  unfold label
  rw [counterRead_point]

/-- No condition on AE, data, or any scratch bit occurs in this event. -/
noncomputable def physicalEvent (h D : ℕ) (good : Finset (Fin (2^h))) :
    Finset (Reg (PaidAECommonFrame.physicalWidth h D)) :=
  Finset.univ.filter (fun z => label h D z ∈ good)

noncomputable def logicalEvent (h D : ℕ) (good : Finset (Fin (2^h))) :
    Finset (PaidAECommonFrame.Logical h D) :=
  Finset.univ.filter (fun u => bitVecEquiv h u.1 ∈ good)

/-- Proof-side identification of the already existing common frame. -/
noncomputable def pointEmbedding (h D : ℕ) :
    PaidAECommonFrame.Logical h D ↪ Reg (PaidAECommonFrame.physicalWidth h D) :=
  ⟨PaidAECommonFrame.point h D, PaidAECommonFrame.point_injective h D⟩

theorem frame_eq_gram (h D : ℕ) :
    PaidAECommonFrame.frame h D = gramBasisFrame (pointEmbedding h D) := rfl

theorem frame_apply_point (h D : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (PaidAECommonFrame.Logical h D))
    (u : PaidAECommonFrame.Logical h D) :
    (PaidAECommonFrame.frame h D *ᵥ ψ) (PaidAECommonFrame.point h D u) = ψ u := by
  exact gramBasisFrame_apply_image (pointEmbedding h D) ψ u

theorem frame_apply_outside (h D : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (PaidAECommonFrame.Logical h D))
    (z : Reg (PaidAECommonFrame.physicalWidth h D))
    (hz : ¬ ∃ u, PaidAECommonFrame.point h D u = z) :
    (PaidAECommonFrame.frame h D *ᵥ ψ) z = 0 := by
  exact gramBasisFrame_apply_outside (pointEmbedding h D) ψ z hz

/-- Exact transport of the entire good-label event, for an arbitrary full
logical vector, including counter/AE/data entanglement. -/
theorem frame_measureProb (h D : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (PaidAECommonFrame.Logical h D))
    (good : Finset (Fin (2^h))) :
    Qatlib.Foundations.PureStateMath.MeasureProb (PaidAECommonFrame.frame h D *ᵥ ψ) (physicalEvent h D good) =
      Qatlib.Foundations.PureStateMath.MeasureProb ψ (logicalEvent h D good) := by
  let S := logicalEvent h D good
  let T := physicalEvent h D good
  have hsub : S.map (pointEmbedding h D) ⊆ T := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hz
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change label h D (PaidAECommonFrame.point h D u) ∈ good
    rw [label_point]
    exact (Finset.mem_filter.mp hu).2
  have hz (z : Reg (PaidAECommonFrame.physicalWidth h D)) (hz : z ∈ T)
      (hn : z ∉ S.map (pointEmbedding h D)) :
      BornProb (PaidAECommonFrame.frame h D *ᵥ ψ) z = 0 := by
    have hout : ¬ ∃ u, PaidAECommonFrame.point h D u = z := by
      rintro ⟨u, rfl⟩
      apply hn
      apply Finset.mem_map.mpr
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have hg : label h D (PaidAECommonFrame.point h D u) ∈ good :=
        (Finset.mem_filter.mp hz).2
      simpa only [label_point] using hg
    simp [BornProb, frame_apply_outside h D ψ z hout]
  change (∑ z ∈ T, BornProb (PaidAECommonFrame.frame h D *ᵥ ψ) z) = ∑ u ∈ S, BornProb ψ u
  rw [← Finset.sum_subset hsub hz, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro u _
  change BornProb (PaidAECommonFrame.frame h D *ᵥ ψ) (PaidAECommonFrame.point h D u) = BornProb ψ u
  simp only [BornProb, frame_apply_point]

theorem frame_normalized (h D : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (PaidAECommonFrame.Logical h D))
    (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) : Qatlib.Foundations.PureStateMath.Normalized (PaidAECommonFrame.frame h D *ᵥ ψ) := by
  apply (normalized_iff_norm_toEuclidean_fromVec _).mpr
  rw [isometry_mulVec_norm (PaidAECommonFrame.frame_isometry h D)]
  exact (normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ

/-- A single Born perturbation estimate for the full physical event. -/
theorem event_error (h D : ℕ) (good : Finset (Fin (2^h)))
    (Φ Ψ : Qatlib.Foundations.PureStateMath.QState (Reg (PaidAECommonFrame.physicalWidth h D)))
    (hΦ : Qatlib.Foundations.PureStateMath.Normalized Φ) (hΨ : Qatlib.Foundations.PureStateMath.Normalized Ψ) (η : ℝ)
    (herr : ‖toEuclidean_fromVec (Φ - Ψ)‖ ≤ η) :
    |Qatlib.Foundations.PureStateMath.MeasureProb Φ (physicalEvent h D good) -
      Qatlib.Foundations.PureStateMath.MeasureProb Ψ (physicalEvent h D good)| ≤ 2*η := by
  exact (measureProb_sub_le_two_mul_l2 Φ Ψ (physicalEvent h D good) hΦ hΨ).trans
    (mul_le_mul_of_nonneg_left herr (by norm_num))

/-- The complete native output may leak out of the clean frame. Its full
state error still controls the entire logical counter event. -/
theorem framed_event_error (h D : ℕ) (good : Finset (Fin (2^h)))
    (Φ : Qatlib.Foundations.PureStateMath.QState (Reg (PaidAECommonFrame.physicalWidth h D)))
    (ψ : Qatlib.Foundations.PureStateMath.QState (PaidAECommonFrame.Logical h D)) (hΦ : Qatlib.Foundations.PureStateMath.Normalized Φ) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ)
    (η : ℝ) (herr : ‖toEuclidean_fromVec (Φ - PaidAECommonFrame.frame h D *ᵥ ψ)‖ ≤ η) :
    |Qatlib.Foundations.PureStateMath.MeasureProb Φ (physicalEvent h D good) -
      Qatlib.Foundations.PureStateMath.MeasureProb ψ (logicalEvent h D good)| ≤ 2*η := by
  rw [← frame_measureProb h D ψ good]
  exact event_error h D good Φ (PaidAECommonFrame.frame h D *ᵥ ψ) hΦ
    (frame_normalized h D ψ hψ) η herr

end QuantumAlgorithmResearch.DenseHistory.PaidAEMeasurement
