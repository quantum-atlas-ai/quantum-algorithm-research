import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticLayerCone
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticLocalStepBudget
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Quantitative cone constants for a sequence of local commuting layers.
The source word, its signed scales and original occurrences are separate
from the smaller word used only to bound a conjugation series. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticResearch
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem sourceWord_mass_le_length {N : ℕ} (xs : List (TaggedStage N))
    (hs : ∀ z ∈ xs, |z.1| ≤ 1) :
    (xs.map (fun z => jointMass (taggedValue z))).sum ≤ (xs.length : ℝ)*(3/2) := by
  calc
    _ ≤ (xs.map (fun _ => (3/2 : ℝ))).sum := by
      apply List.sum_le_sum
      intro z hz
      rw [taggedValue,jointMass_smul]
      exact (mul_le_mul_of_nonneg_left (labelJoint_mass_le z.2) (abs_nonneg _)).trans
        ((mul_le_mul_of_nonneg_right (hs z hz) (by norm_num)).trans_eq (by ring))
    _ = _ := by simp [nsmul_eq_mul]

/-- At most 5B layers, at most B of them ZZ, give the conservative source
cone constants 64B² occurrences and twice the generator mass at most 192B².
The output is exact before any numerical parameter evaluation. -/
theorem localSourceLayers_bounded_cone {N : ℕ} (Ls : List (LocalSourceLayer N))
    (B lo hi : ℕ) (hB : 1 ≤ B) (horder : lo ≤ hi) (hwidth : hi-lo ≤ 2)
    (hcount : Ls.length ≤ 5*B) (hbonds : layerBondCount Ls ≤ B)
    (hs : ∀ L ∈ Ls, ∀ z ∈ L.gates, |z.1| ≤ 1)
    (a : ℝ) (F : PowerSeries (Joint (RegisterMatrix N))) (hF : SeriesSpatialSupport lo hi F) :
    ∃ (ys : List (TaggedStage N)) (lo' hi' : ℕ),
      lo' ≤ hi' ∧ hi'-lo' ≤ 2+2*B ∧ ys.length ≤ 64*B^2 ∧
      2*(ys.map (fun z => jointMass (taggedValue z))).sum ≤ 192*(B : ℝ)^2 ∧
      sourceSeriesConjList (layerGates Ls) a F = sourceSeriesConjList ys a F ∧
      SeriesSpatialSupport lo' hi' (sourceSeriesConjList ys a F) ∧
      (∀ z ∈ ys, |z.1| ≤ 1) ∧ ys.Sublist (layerGates Ls) := by
  obtain ⟨ys,l,h,_hl,_hh,hlh,hw,he,hsp,hlen,hmem,hsub⟩ :=
    localSourceLayers_cone Ls lo hi horder a F hF
  have hw' : h-l ≤ 2+2*B := by omega
  have hBsq : B ≤ B*B := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left B hB
  have hlen' : ys.length ≤ 64*B^2 := by
    calc
      _ ≤ 2*Ls.length*(hi-lo+2*layerBondCount Ls+1) := hlen
      _ ≤ 2*(5*B)*(2+2*B+1) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hcount)
        (by omega)
      _ ≤ 64*B^2 := by nlinarith
  have hys : ∀ z ∈ ys, |z.1| ≤ 1 := by
    intro z hz
    obtain ⟨L,hL,hz⟩ := hmem z hz
    exact hs L hL z hz
  have hmass := sourceWord_mass_le_length ys hys
  have hlenR : (ys.length : ℝ) ≤ 64*(B : ℝ)^2 := by exact_mod_cast hlen'
  refine ⟨ys,l,h,hlh,hw',hlen',?_,he,hsp,hys,hsub⟩
  nlinarith

#print axioms sourceWord_mass_le_length
#print axioms localSourceLayers_bounded_cone
end TrotterNonquadraticResearch
