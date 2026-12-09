import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FramedPairMarginal
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SingletHamiltonian
import Qatlib.Concepts.PauliClifford.ExactRank.PauliShadowStatistics
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.PauliClifford.ExactRank.MeasuredPauliShadows
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.ChannelTheory.Stinespring

/-!
# Draft: an actual phase-aligned matched pair and its energy

The normalization of the statement is used: `qmcEdgeTerm` is the singlet projector.
The relative phase is constructed from the two spinors. Its modulus and phase
alignment are proved, including the zero-wedge branch. The final statements
assume only that the two real Bloch vectors have squared length one.

This draft has not been compiled. Global graph assembly, numerical preparation
and the R05 cost bounds are not asserted here.
-/

open Matrix
open scoped BigOperators Matrix

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive

noncomputable section

def spinorWedge (ψ φ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) : ℂ := ψ 0 * φ 1 - ψ 1 * φ 0

/-- A total constructive choice of the relative Schmidt phase. -/
def alignedPhase (w : ℂ) : ℂ := if w = 0 then 1 else w / star w

theorem alignedPhase_norm (w : ℂ) : ‖alignedPhase w‖ = 1 := by
  by_cases hw : w = 0
  · simp [alignedPhase, hw]
  · rw [alignedPhase, if_neg hw, norm_div, norm_star]
    exact div_self (norm_ne_zero_iff.mpr hw)

theorem alignedPhase_mul_star (w : ℂ) : alignedPhase w * star w = w := by
  by_cases hw : w = 0
  · simp [alignedPhase, hw]
  · have hstar : star w ≠ 0 := by
      intro h
      apply hw
      have hh := congrArg star h
      simpa using hh
    rw [alignedPhase, if_neg hw]
    exact div_mul_cancel₀ w hstar

def matchedPairState (a b : Fin 3 → ℝ) : Qatlib.Foundations.PureStateMath.QState (Fin 2 × Fin 2) :=
  framedPairState a b (alignedPhase (spinorWedge (cartesianSpinor a) (cartesianSpinor b)))

private theorem sqrt_cast_norm_sq (t : ℝ) (ht : 0 ≤ t) :
    ‖(Real.sqrt t : ℂ)‖ ^ 2 = t := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t),
    Real.sq_sqrt ht]

/-- The trace of two actual pure-state projectors is a squared overlap.
The calculation is complex-valued until its final norm-square expression. -/
private theorem trace_outer_products_norm {I : Type*} [Fintype I] [DecidableEq I]
    (φ ψ : Qatlib.Foundations.PureStateMath.QState I) :
    Matrix.trace (outerProduct φ * outerProduct ψ) = ((‖Qatlib.Foundations.PureStateMath.Inner φ ψ‖ ^ 2 : ℝ) : ℂ) := by
  have hconj : (∑ d, φ d * star (ψ d)) =
      (starRingEnd ℂ) (∑ d, star (φ d) * ψ d) := by
    rw [map_sum (starRingEnd ℂ) (fun d => star (φ d) * ψ d) Finset.univ]
    apply Finset.sum_congr rfl
    intro d _
    rw [map_mul]
    change φ d * star (ψ d) = star (star (φ d)) * star (ψ d)
    rw [star_star]
  calc
    Matrix.trace (outerProduct φ * outerProduct ψ) =
        (∑ d, φ d * star (ψ d)) * (∑ e, star (φ e) * ψ e) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        outerProduct_apply, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro e _
      change (φ d * star (φ e)) * (ψ e * star (ψ d)) =
        (φ d * star (ψ d)) * (star (φ e) * ψ e)
      ring
    _ = (starRingEnd ℂ) (∑ d, star (φ d) * ψ d) *
        (∑ d, star (φ d) * ψ d) := by rw [hconj]
    _ = ((Complex.normSq (∑ d, star (φ d) * ψ d) : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    _ = _ := by
      rw [Complex.normSq_eq_norm_sq, inner_apply]
      rfl

private theorem singlet_inner (χ : Qatlib.Foundations.PureStateMath.QState (Fin 2 × Fin 2)) :
    Qatlib.Foundations.PureStateMath.Inner canonicalSinglet χ = (χ (0, 1) - χ (1, 0)) / (Real.sqrt 2 : ℂ) := by
  simp [inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two, canonicalSinglet]
  ring

private theorem singlet_inner_tensor (ψ φ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) :
    Qatlib.Foundations.PureStateMath.Inner canonicalSinglet (TensorState ψ φ) = spinorWedge ψ φ / (Real.sqrt 2 : ℂ) := by
  rw [singlet_inner]
  rfl

/-- The canonical conjugate-orthogonal second columns contribute the conjugate
wedge; this is checked from the actual gate action. -/
private theorem singlet_inner_framed (ψ φ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) (η : ℂ) :
    Qatlib.Foundations.PureStateMath.Inner canonicalSinglet
      (ApplyGate (TensorGate (frameFromSpinor ψ) (frameFromSpinor φ))
        (canonicalPairState η)) =
      (7 * spinorWedge ψ φ + η * star (spinorWedge ψ φ)) /
        ((Real.sqrt 50 : ℂ) * (Real.sqrt 2 : ℂ)) := by
  rw [singlet_inner]
  simp [ApplyGate, TensorGate, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_two, canonicalPairState, frameFromSpinor,
    spinorWedge, RCLike.star_def]
  ring

theorem matchedPairState_singlet_inner (a b : Fin 3 → ℝ) :
    Qatlib.Foundations.PureStateMath.Inner canonicalSinglet (matchedPairState a b) =
      (8 * spinorWedge (cartesianSpinor a) (cartesianSpinor b)) /
        ((Real.sqrt 50 : ℂ) * (Real.sqrt 2 : ℂ)) := by
  unfold matchedPairState framedPairState spinorFrame
  rw [singlet_inner_framed, alignedPhase_mul_star]
  congr 1
  ring

private theorem singlet_tensor_norm_sq (ψ φ : Qatlib.Foundations.PureStateMath.QState (Fin 2)) :
    ‖Qatlib.Foundations.PureStateMath.Inner canonicalSinglet (TensorState ψ φ)‖ ^ 2 = ‖spinorWedge ψ φ‖ ^ 2 / 2 := by
  rw [singlet_inner_tensor, norm_div, div_pow,
    sqrt_cast_norm_sq 2 (by norm_num)]

private theorem matchedPairState_singlet_norm_sq (a b : Fin 3 → ℝ) :
    ‖Qatlib.Foundations.PureStateMath.Inner canonicalSinglet (matchedPairState a b)‖ ^ 2 =
      (16 / 25 : ℝ) * ‖spinorWedge (cartesianSpinor a) (cartesianSpinor b)‖ ^ 2 := by
  have hden : ‖((Real.sqrt 50 : ℂ) * (Real.sqrt 2 : ℂ))‖ ^ 2 = (100 : ℝ) := by
    rw [norm_mul, mul_pow, sqrt_cast_norm_sq 50 (by norm_num),
      sqrt_cast_norm_sq 2 (by norm_num)]
    norm_num
  rw [matchedPairState_singlet_inner, norm_div, div_pow, hden, norm_mul, mul_pow]
  norm_num
  ring

private theorem cartesianSpinor_projector (a : Fin 3 → ℝ)
    (ha : ∑ k, (a k) ^ 2 = 1) :
    outerProduct (cartesianSpinor a) = (1 / 2 : ℂ) • pauliObservable 1 a := by
  have h := (spinorFrame_correct a ha).2
  rw [spinorFrame_column_zero] at h
  simpa only [pauliObservable, Complex.ofReal_one, one_smul] using h

private theorem cartesianSpinor_trace (a : Fin 3 → ℝ)
    (ha : ∑ k, (a k) ^ 2 = 1) : Matrix.trace (outerProduct (cartesianSpinor a)) = 1 := by
  rw [cartesianSpinor_projector a ha, Matrix.trace_smul, pauliObservable_trace]
  norm_num

private theorem cartesianSpinor_pauli_trace (a : Fin 3 → ℝ)
    (ha : ∑ k, (a k) ^ 2 = 1) (k : Fin 3) :
    Matrix.trace (pauliMatrix k * outerProduct (cartesianSpinor a)) = (a k : ℂ) := by
  rw [cartesianSpinor_projector a ha, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_mul_comm (pauliMatrix k) (pauliObservable 1 a),
    pauliObservable_mul_pauliMatrix_trace]
  simp only [smul_eq_mul]
  ring

/-- The product-state singlet energy is obtained from actual Bloch projectors
and the already proved Pauli tensor trace formula, without splitting reals of
arbitrary complex products. -/
theorem cartesian_product_singlet_trace (a b : Fin 3 → ℝ)
    (ha : ∑ k, (a k) ^ 2 = 1) (hb : ∑ k, (b k) ^ 2 = 1) :
    Matrix.trace (qmcEdgeTerm * outerProduct (TensorState (cartesianSpinor a)
      (cartesianSpinor b))) = (((1 - ∑ k : Fin 3, a k * b k) / 4 : ℝ) : ℂ) := by
  rw [outerProduct_tensorState, trace_qmcEdgeTerm_tensor,
    cartesianSpinor_trace a ha, cartesianSpinor_trace b hb]
  simp_rw [cartesianSpinor_pauli_trace a ha, cartesianSpinor_pauli_trace b hb]
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_sum, Complex.ofReal_ofNat]
  simp only [Complex.ofReal_mul, one_mul]

private theorem spinorWedge_norm_relation (a b : Fin 3 → ℝ)
    (ha : ∑ k, (a k) ^ 2 = 1) (hb : ∑ k, (b k) ^ 2 = 1) :
    ‖spinorWedge (cartesianSpinor a) (cartesianSpinor b)‖ ^ 2 / 2 =
      (1 - ∑ k : Fin 3, a k * b k) / 4 := by
  have h := cartesian_product_singlet_trace a b ha hb
  rw [qmcEdgeTerm_eq_outerProduct_singlet, trace_outer_products_norm,
    singlet_tensor_norm_sq] at h
  have hre := congrArg Complex.re h
  simpa only [Complex.ofReal_re] using hre

/-- Public quantitative wedge identity for certified numerical phase generation.
The original private declaration and all existing consumers retain their FQNs. -/
theorem spinorWedge_norm_sq (a b : Fin 3 → ℝ)
    (ha : ∑ k, (a k) ^ 2 = 1) (hb : ∑ k, (b k) ^ 2 = 1) :
    ‖spinorWedge (cartesianSpinor a) (cartesianSpinor b)‖ ^ 2 =
      (1 - ∑ k : Fin 3, a k * b k) / 2 := by
  have h := spinorWedge_norm_relation a b ha hb
  linarith

/-- Exact statement-normalized energy of the explicitly phase-aligned pair. -/
theorem matchedPairState_energy (a b : Fin 3 → ℝ)
    (ha : ∑ k, (a k) ^ 2 = 1) (hb : ∑ k, (b k) ^ 2 = 1) :
    (Matrix.trace (qmcEdgeTerm * outerProduct (matchedPairState a b))).re =
      (8 / 25 : ℝ) * (1 - ∑ k : Fin 3, a k * b k) := by
  rw [qmcEdgeTerm_eq_outerProduct_singlet, trace_outer_products_norm,
    Complex.ofReal_re, matchedPairState_singlet_norm_sq]
  have h := spinorWedge_norm_relation a b ha hb
  nlinarith only [h]

theorem matchedPairState_normalized (a b : Fin 3 → ℝ)
    (ha : ∑ k, (a k) ^ 2 = 1) (hb : ∑ k, (b k) ^ 2 = 1) :
    Qatlib.Foundations.PureStateMath.Normalized (matchedPairState a b) :=
  framedPairState_normalized a b _ ha hb (alignedPhase_norm _)

theorem matchedPairState_left_marginal (a b : Fin 3 → ℝ)
    (ha : ∑ k, (a k) ^ 2 = 1) (hb : ∑ k, (b k) ^ 2 = 1) :
    PartialTrace (outerProduct (matchedPairState a b)) =
      (1 / 2 : ℂ) • (1 + ∑ k : Fin 3,
        (((24 / 25 : ℝ) * a k : ℝ) : ℂ) • pauliMatrix k) :=
  framedPairState_left_marginal a b _ ha hb (alignedPhase_norm _)

theorem matchedPairState_right_marginal (a b : Fin 3 → ℝ)
    (ha : ∑ k, (a k) ^ 2 = 1) (hb : ∑ k, (b k) ^ 2 = 1) :
    PartialTrace (fun p q : Fin 2 × Fin 2 =>
      outerProduct (matchedPairState a b) (Prod.swap p) (Prod.swap q)) =
      (1 / 2 : ℂ) • (1 + ∑ k : Fin 3,
        (((24 / 25 : ℝ) * b k : ℝ) : ℂ) • pauliMatrix k) :=
  framedPairState_right_marginal a b _ ha hb (alignedPhase_norm _)

/-- An explicit state with the matched energy, normalization, and both actual
marginals, under only the two unit Bloch-vector hypotheses. -/
theorem matchedPairState_correct (a b : Fin 3 → ℝ)
    (ha : ∑ k, (a k) ^ 2 = 1) (hb : ∑ k, (b k) ^ 2 = 1) :
    Qatlib.Foundations.PureStateMath.Normalized (matchedPairState a b) ∧
      PartialTrace (outerProduct (matchedPairState a b)) =
        (1 / 2 : ℂ) • (1 + ∑ k : Fin 3,
          (((24 / 25 : ℝ) * a k : ℝ) : ℂ) • pauliMatrix k) ∧
      PartialTrace (fun p q : Fin 2 × Fin 2 =>
        outerProduct (matchedPairState a b) (Prod.swap p) (Prod.swap q)) =
        (1 / 2 : ℂ) • (1 + ∑ k : Fin 3,
          (((24 / 25 : ℝ) * b k : ℝ) : ℂ) • pauliMatrix k) ∧
      (Matrix.trace (qmcEdgeTerm * outerProduct (matchedPairState a b))).re =
        (8 / 25 : ℝ) * (1 - ∑ k : Fin 3, a k * b k) :=
  ⟨matchedPairState_normalized a b ha hb,
    matchedPairState_left_marginal a b ha hb,
    matchedPairState_right_marginal a b ha hb,
    matchedPairState_energy a b ha hb⟩

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive
