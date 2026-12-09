import QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchedPairEnergy
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianSameLawMoments
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ConvexSelection
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.PauliClifford.ExactRank.MeasuredPauliShadows
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.ChannelTheory.Stinespring

/-!
# Whole-graph edge energy decomposition and hybrid Gaussian expectation bridge

This module connects the two-qubit state and spinor-frame construction
(`PairState`, `SpinorFrame`, `SingletHamiltonian`, `FramedPairMarginal`,
`MatchedPairEnergy`) to:

1. The uniform single-qubit Bloch marginal `uniformBlochMarginal a` of length `24/25`,
   its physical density-matrix legality via the `(49/50, 1/50)` local antipodal pure-state
   coin mixture, and the invariance of both single-qubit marginals under positive-part
   filtering (`filteredPairDensity`);
2. The exact statement-normalized quantum energy decomposition on unmatched/cross-block edges
   (`cardBaselineEnergy`) and filtered matched edges
   (`cardBaselineEnergy + cardPositiveGain`);
3. The whole-graph edge energy sum for any finite edge set `E` and candidate matching
   family `I`, together with sample-dependent maximum-weight matching selector domination
   over any fractional matching convex combination (`ConvexSelection`);
4. The unconditional per-edge expected hybrid energy lower bounds under the actual
   three-dimensional correlated Gaussian pair law `correlatedLaw` (`GaussianSameLawMoments`),
   plus concrete small-graph consumers (`K₂`, `δ = 0` threshold, `K₃` triangle, and
   four-vertex matching switch).

Global SDP feasibility over the matching polytope and finite-precision gate compilation
remain separate obligations.
-/

open Matrix MeasureTheory
open scoped BigOperators Matrix ComplexOrder

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.WholeGraphMatchingEnergy

open GaussianPairModel GaussianIndependentTail GaussianSameLawMoments

noncomputable section

/-- The uniform single-qubit Bloch marginal `(I + (24/25) a · σ) / 2` shared by
both endpoints of `matchedPairState a b` and by every unmatched vertex. -/
def uniformBlochMarginal (a : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + ∑ k : Fin 3, (((24 / 25 : ℝ) * a k : ℝ) : ℂ) • pauliMatrix k)

/--Euclidean dot product of two three-component Bloch vectors. -/
def blochInner (a b : Fin 3 → ℝ) : ℝ := ∑ k : Fin 3, a k * b k

/-- Statement-normalized baseline energy `(1 - (24/25)^2 t) / 4` of any cross-block
or unmatched edge with endpoint Bloch inner product `t`. -/
def cardBaselineEnergy (t : ℝ) : ℝ := (1 - (24 / 25) ^ 2 * t) / 4

/-- Statement-normalized signed excess energy `(7/25) (1 - (32/25) t) / 4` gained by
matching an edge with endpoint Bloch inner product `t`. -/
def cardExcessGain (t : ℝ) : ℝ := (7 / 25 : ℝ) / 4 * (1 - (32 / 25) * t)

/-- Statement-normalized positive-part excess energy `max (cardExcessGain t) 0` retained
after discarding non-positive matched edges. -/
def cardPositiveGain (t : ℝ) : ℝ := max (cardExcessGain t) 0

theorem uniformBlochMarginal_eq_pauliObservable (a : Fin 3 → ℝ) :
    uniformBlochMarginal a =
      (1 / 2 : ℂ) • pauliObservable 1 (fun k => (24 / 25 : ℝ) * a k) := by
  simp [uniformBlochMarginal, pauliObservable]

theorem uniformBlochMarginal_trace (a : Fin 3 → ℝ) :
    Matrix.trace (uniformBlochMarginal a) = 1 := by
  rw [uniformBlochMarginal_eq_pauliObservable, Matrix.trace_smul, pauliObservable_trace]
  norm_num

theorem uniformBlochMarginal_pauli_trace (a : Fin 3 → ℝ) (k : Fin 3) :
    Matrix.trace (pauliMatrix k * uniformBlochMarginal a) =
      (((24 / 25 : ℝ) * a k : ℝ) : ℂ) := by
  rw [uniformBlochMarginal_eq_pauliObservable, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_mul_comm (pauliMatrix k), pauliObservable_mul_pauliMatrix_trace]
  simp only [smul_eq_mul]
  ring

/-- Local pure-state coin realization: for a unit Bloch vector `a`, the uniform
marginal `(I + (24/25) a · σ) / 2` is the `(49/50, 1/50)` convex mixture of the
antipodal pure spinor projectors `cartesianSpinor a` and `cartesianSpinor (-a)`. -/
theorem uniformBlochMarginal_eq_coin_mixture (a : Fin 3 → ℝ)
    (ha : ∑ k, (a k) ^ 2 = 1) :
    uniformBlochMarginal a =
      (49 / 50 : ℂ) • outerProduct (cartesianSpinor a) +
        (1 / 50 : ℂ) • outerProduct (cartesianSpinor (fun k => -a k)) := by
  have ha_neg : ∑ k : Fin 3, (-a k) ^ 2 = 1 := by
    simpa only [neg_sq] using ha
  have hpos := (spinorFrame_correct a ha).2
  rw [spinorFrame_column_zero] at hpos
  have hneg := (spinorFrame_correct (fun k => -a k) ha_neg).2
  rw [spinorFrame_column_zero] at hneg
  rw [hpos, hneg]
  unfold uniformBlochMarginal
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Fin.sum_univ_three,
    smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  ring

/-- Physical legality of the uniform single-qubit Bloch marginal for any unit
Bloch vector `a`. -/
theorem uniformBlochMarginal_density (a : Fin 3 → ℝ)
    (ha : ∑ k, (a k) ^ 2 = 1) :
    (uniformBlochMarginal a).PosSemidef ∧ Matrix.trace (uniformBlochMarginal a) = 1 := by
  refine ⟨?_, uniformBlochMarginal_trace a⟩
  have hframe := (spinorFrame_correct a ha).1
  have hpair := canonicalPairState_density 1 norm_one
  have hred := isDensityOperator_partialTrace hpair.1 hpair.2
  rw [canonicalPairState_partialTrace 1 norm_one] at hred
  have hconj : uniformBlochMarginal a =
      spinorFrame a * canonicalPairMarginal * (spinorFrame a).conjTranspose :=
    (spinorFrame_canonicalPairMarginal a ha).symm
  rw [hconj]
  exact hred.1.mul_mul_conjTranspose_same (spinorFrame a)

theorem matchedPairState_left_eq_uniformBlochMarginal (a b : Fin 3 → ℝ)
    (ha : ∑ k, (a k) ^ 2 = 1) (hb : ∑ k, (b k) ^ 2 = 1) :
    PartialTrace (outerProduct (matchedPairState a b)) = uniformBlochMarginal a :=
  matchedPairState_left_marginal a b ha hb

theorem matchedPairState_right_eq_uniformBlochMarginal (a b : Fin 3 → ℝ)
    (ha : ∑ k, (a k) ^ 2 = 1) (hb : ∑ k, (b k) ^ 2 = 1) :
    PartialTrace (fun p q : Fin 2 × Fin 2 =>
      outerProduct (matchedPairState a b) (Prod.swap p) (Prod.swap q)) =
      uniformBlochMarginal b :=
  matchedPairState_right_marginal a b ha hb

/-- Exact complex trace of `qmcEdgeTerm` against the product of two uniform
single-qubit Bloch marginals. -/
theorem upm_unmatched_edge_trace (a b : Fin 3 → ℝ) :
    Matrix.trace (qmcEdgeTerm *
      TensorGate (uniformBlochMarginal a) (uniformBlochMarginal b)) =
      ((cardBaselineEnergy (blochInner a b) : ℝ) : ℂ) := by
  rw [trace_qmcEdgeTerm_tensor, uniformBlochMarginal_trace a, uniformBlochMarginal_trace b]
  simp_rw [uniformBlochMarginal_pauli_trace]
  unfold cardBaselineEnergy blochInner
  simp only [Fin.sum_univ_three]
  push_cast
  ring

/-- Every unmatched or cross-block edge with two-qubit reduced state
`TensorGate (uniformBlochMarginal a) (uniformBlochMarginal b)` has exact
statement-normalized energy `cardBaselineEnergy (blochInner a b)`. -/
theorem upm_unmatched_edge_energy (a b : Fin 3 → ℝ) :
    (Matrix.trace (qmcEdgeTerm *
      TensorGate (uniformBlochMarginal a) (uniformBlochMarginal b))).re =
      cardBaselineEnergy (blochInner a b) := by
  rw [upm_unmatched_edge_trace, Complex.ofReal_re]

/-- Every matched pair `matchedPairState a b` has statement-normalized energy equal to
the unmatched baseline `cardBaselineEnergy (blochInner a b)` plus the signed
excess gain `cardExcessGain (blochInner a b)`. -/
theorem upm_matched_edge_energy_decomposition (a b : Fin 3 → ℝ)
    (ha : ∑ k, (a k) ^ 2 = 1) (hb : ∑ k, (b k) ^ 2 = 1) :
    (Matrix.trace (qmcEdgeTerm * outerProduct (matchedPairState a b))).re =
      cardBaselineEnergy (blochInner a b) + cardExcessGain (blochInner a b) := by
  rw [matchedPairState_energy a b ha hb]
  unfold cardBaselineEnergy cardExcessGain blochInner
  ring

/-- Filtered two-qubit state on a candidate matched edge: retains the entangled
pair `outerProduct (matchedPairState a b)` when `0 ≤ cardExcessGain (blochInner a b)`
and otherwise falls back to the product marginal
`TensorGate (uniformBlochMarginal a) (uniformBlochMarginal b)`. -/
def filteredPairDensity (a b : Fin 3 → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  if 0 ≤ cardExcessGain (blochInner a b) then
    outerProduct (matchedPairState a b)
  else
    TensorGate (uniformBlochMarginal a) (uniformBlochMarginal b)

/-- Positive-part filtering achieves `cardBaselineEnergy + cardPositiveGain` on
every candidate matched edge, including at the `δ = 0` threshold. -/
theorem filteredPairDensity_energy (a b : Fin 3 → ℝ)
    (ha : ∑ k, (a k) ^ 2 = 1) (hb : ∑ k, (b k) ^ 2 = 1) :
    (Matrix.trace (qmcEdgeTerm * filteredPairDensity a b)).re =
      cardBaselineEnergy (blochInner a b) + cardPositiveGain (blochInner a b) := by
  unfold filteredPairDensity cardPositiveGain
  by_cases h : 0 ≤ cardExcessGain (blochInner a b)
  · rw [if_pos h, max_eq_left h, upm_matched_edge_energy_decomposition a b ha hb]
  · rw [if_neg h, max_eq_right (le_of_not_ge h), add_zero, upm_unmatched_edge_energy]

/-- Positive-part filtering preserves the exact left single-qubit marginal
`uniformBlochMarginal a` in both branches. -/
theorem filteredPairDensity_left_marginal (a b : Fin 3 → ℝ)
    (ha : ∑ k, (a k) ^ 2 = 1) (hb : ∑ k, (b k) ^ 2 = 1) :
    PartialTrace (filteredPairDensity a b) = uniformBlochMarginal a := by
  unfold filteredPairDensity
  split_ifs
  · exact matchedPairState_left_eq_uniformBlochMarginal a b ha hb
  · rw [partialTrace_tensorGate, uniformBlochMarginal_trace b, one_smul]

/-- Positive-part filtering also preserves the exact right single-qubit marginal
`uniformBlochMarginal b` in both branches. -/
theorem filteredPairDensity_right_marginal (a b : Fin 3 → ℝ)
    (ha : ∑ k, (a k) ^ 2 = 1) (hb : ∑ k, (b k) ^ 2 = 1) :
    PartialTrace (fun p q : Fin 2 × Fin 2 =>
      filteredPairDensity a b (Prod.swap p) (Prod.swap q)) =
      uniformBlochMarginal b := by
  unfold filteredPairDensity
  split_ifs
  · exact matchedPairState_right_eq_uniformBlochMarginal a b ha hb
  · have hswap : (fun p q : Fin 2 × Fin 2 =>
        TensorGate (uniformBlochMarginal a) (uniformBlochMarginal b)
          (Prod.swap p) (Prod.swap q)) =
        TensorGate (uniformBlochMarginal b) (uniformBlochMarginal a) := by
      ext ⟨i, j⟩ ⟨k, l⟩
      simp only [TensorGate, Matrix.kronecker_apply, Prod.swap_prod_mk]
      ring
    rw [hswap, partialTrace_tensorGate, uniformBlochMarginal_trace a, one_smul]

/-- Cross-block marginal identity: any unmatched edge connecting the left endpoint
of a filtered matched pair `(a, a')` and the left endpoint of another filtered
matched pair `(b, b')` has reduced two-qubit energy `cardBaselineEnergy (blochInner a b)`. -/
theorem crossBlock_pair_pair_energy (a a' b b' : Fin 3 → ℝ)
    (ha : ∑ k, (a k) ^ 2 = 1) (ha' : ∑ k, (a' k) ^ 2 = 1)
    (hb : ∑ k, (b k) ^ 2 = 1) (hb' : ∑ k, (b' k) ^ 2 = 1) :
    (Matrix.trace (qmcEdgeTerm *
      TensorGate (PartialTrace (filteredPairDensity a a'))
        (PartialTrace (filteredPairDensity b b')))).re =
      cardBaselineEnergy (blochInner a b) := by
  rw [filteredPairDensity_left_marginal a a' ha ha',
    filteredPairDensity_left_marginal b b' hb hb',
    upm_unmatched_edge_energy]

/-! ## Whole-graph edge energy decomposition and matching selector domination -/

/-- Two-qubit reduced state on edge `e` under candidate matching `i`, where
`m i e = true` indicates `e ∈ M_i` and `m i e = false` indicates a cross-block
unmatched edge. -/
def edgeReducedState {I E : Type*} (a b : E → Fin 3 → ℝ) (m : I → E → Bool)
    (i : I) (e : E) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  if m i e then
    filteredPairDensity (a e) (b e)
  else
    TensorGate (uniformBlochMarginal (a e)) (uniformBlochMarginal (b e))

theorem edgeReducedState_energy {I E : Type*} (a b : E → Fin 3 → ℝ)
    (ha : ∀ e, ∑ k, (a e k) ^ 2 = 1) (hb : ∀ e, ∑ k, (b e k) ^ 2 = 1)
    (m : I → E → Bool) (i : I) (e : E) :
    (Matrix.trace (qmcEdgeTerm * edgeReducedState a b m i e)).re =
      cardBaselineEnergy (blochInner (a e) (b e)) +
        (if m i e then 1 else 0) * cardPositiveGain (blochInner (a e) (b e)) := by
  unfold edgeReducedState
  cases h : m i e
  · simp [upm_unmatched_edge_energy]
  · simp [filteredPairDensity_energy (a e) (b e) (ha e) (hb e)]

/-- Whole-graph UPM energy decomposition across all edges `e ∈ E` for a fixed
matching `i ∈ I`. -/
theorem wholeGraph_upm_energy_decomposition {I E : Type*} [Fintype E]
    (w : E → ℝ) (a b : E → Fin 3 → ℝ)
    (ha : ∀ e, ∑ k, (a e k) ^ 2 = 1) (hb : ∀ e, ∑ k, (b e k) ^ 2 = 1)
    (m : I → E → Bool) (i : I) :
    ∑ e, w e * (Matrix.trace (qmcEdgeTerm * edgeReducedState a b m i e)).re =
      ∑ e, w e * cardBaselineEnergy (blochInner (a e) (b e)) +
        ∑ e, w e * ((if m i e then 1 else 0) *
          cardPositiveGain (blochInner (a e) (b e))) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [edgeReducedState_energy a b ha hb m i e]
  ring

/-- Sample-wise maximum-weight matching selection dominates any fractional
matching convex combination `p ω` on the whole-graph quantum energy. -/
theorem wholeGraph_upm_selector_dominates_convex {Ω I E : Type*}
    [Fintype Ω] [Fintype I] [Fintype E]
    (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω)
    (p : Ω → I → ℝ) (hp : ∀ ω i, 0 ≤ p ω i) (hsum : ∀ ω, ∑ i, p ω i = 1)
    (w : Ω → E → ℝ)
    (a b : Ω → E → Fin 3 → ℝ)
    (ha : ∀ ω e, ∑ k, (a ω e k) ^ 2 = 1)
    (hb : ∀ ω e, ∑ k, (b ω e k) ^ 2 = 1)
    (m : I → E → Bool) (select : Ω → I)
    (hselect : ∀ ω i,
      ∑ e, w ω e * ((if m i e then 1 else 0) *
        cardPositiveGain (blochInner (a ω e) (b ω e))) ≤
      ∑ e, w ω e * ((if m (select ω) e then 1 else 0) *
        cardPositiveGain (blochInner (a ω e) (b ω e)))) :
    ∑ ω, q ω * (∑ e, w ω e *
        (cardBaselineEnergy (blochInner (a ω e) (b ω e)) +
          (∑ i, p ω i * (if m i e then 1 else 0)) *
            cardPositiveGain (blochInner (a ω e) (b ω e)))) ≤
      ∑ ω, q ω * (∑ e, w ω e *
        (Matrix.trace (qmcEdgeTerm *
          edgeReducedState (a ω) (b ω) m (select ω) e)).re) := by
  let v : Ω → I → E → ℝ := fun ω i e =>
    cardBaselineEnergy (blochInner (a ω e) (b ω e)) +
      (if m i e then 1 else 0) * cardPositiveGain (blochInner (a ω e) (b ω e))
  have hv_sel : ∀ ω i, ∑ e, w ω e * v ω i e ≤ ∑ e, w ω e * v ω (select ω) e := by
    intro ω i
    have hsplit (j : I) : ∑ e, w ω e * v ω j e =
        ∑ e, w ω e * cardBaselineEnergy (blochInner (a ω e) (b ω e)) +
          ∑ e, w ω e * ((if m j e then 1 else 0) *
            cardPositiveGain (blochInner (a ω e) (b ω e))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp [v]
      ring
    rw [hsplit i, hsplit (select ω)]
    linarith [hselect ω i]
  have hdom := sample_convex_score_le_selector_score q hq p hp hsum v w select hv_sel
  have hL : (∑ ω, q ω * (∑ e, w ω e *
        (cardBaselineEnergy (blochInner (a ω e) (b ω e)) +
          (∑ i, p ω i * (if m i e then 1 else 0)) *
            cardPositiveGain (blochInner (a ω e) (b ω e))))) =
      ∑ ω, q ω * (∑ e, w ω e * (∑ i, p ω i * v ω i e)) := by
    refine Finset.sum_congr rfl fun ω _ => congrArg (q ω * ·) ?_
    refine Finset.sum_congr rfl fun e _ => congrArg (w ω e * ·) ?_
    have h1 : (∑ i, p ω i * v ω i e) =
        (∑ i, p ω i) * cardBaselineEnergy (blochInner (a ω e) (b ω e)) +
          (∑ i, p ω i * (if m i e then 1 else 0)) *
            cardPositiveGain (blochInner (a ω e) (b ω e)) := by
      simp only [v, mul_add, Finset.sum_add_distrib]
      simp_rw [← mul_assoc]
      simp only [← Finset.sum_mul]
    rw [h1, hsum ω, one_mul]
  have hR : (∑ ω, q ω * (∑ e, w ω e * v ω (select ω) e)) =
      ∑ ω, q ω * (∑ e, w ω e *
        (Matrix.trace (qmcEdgeTerm *
          edgeReducedState (a ω) (b ω) m (select ω) e)).re) := by
    refine Finset.sum_congr rfl fun ω _ => congrArg (q ω * ·) ?_
    refine Finset.sum_congr rfl fun e _ => congrArg (w ω e * ·) ?_
    exact (edgeReducedState_energy (a ω) (b ω) (ha ω) (hb ω) m (select ω) e).symm
  rw [hL, ← hR]
  exact hdom

/-! ## Singlet-matching (MATCH) branch and hybrid Gaussian expectation bounds -/

/-- The maximally mixed single-qubit state `I / 2`. -/
def maximallyMixedQubit : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • 1

theorem singlet_matched_edge_energy :
    (Matrix.trace (qmcEdgeTerm * outerProduct canonicalSinglet)).re = 1 := by
  rw [← qmcEdgeTerm_eq_outerProduct_singlet]
  have h : qmcEdgeTerm * qmcEdgeTerm = qmcEdgeTerm := by
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
      norm_num [qmcEdgeTerm, TensorGate, Matrix.kronecker_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, pauliX, pauliY, pauliZ, Matrix.one_apply]
  rw [h, qmcEdgeTerm_density.2, Complex.one_re]

theorem singlet_unmatched_edge_energy :
    (Matrix.trace (qmcEdgeTerm *
      TensorGate maximallyMixedQubit maximallyMixedQubit)).re = 1 / 4 := by
  rw [trace_qmcEdgeTerm_tensor]
  have htr : Matrix.trace maximallyMixedQubit = 1 := by
    simp [maximallyMixedQubit]
  have hpauli (k : Fin 3) : Matrix.trace (pauliMatrix k * maximallyMixedQubit) = 0 := by
    simp [maximallyMixedQubit, trace_pauliMatrix]
  simp_rw [htr, hpauli]
  norm_num

/-- Pointwise relation between `cardPositiveGain (directionInner p)` and
`independentTailKernel (7 / 25) p` via `max d 0 = d + max (-d) 0`. -/
theorem cardPositiveGain_eq_excess_add_tailKernel (p : E × E) :
    cardPositiveGain (directionInner p) =
      cardExcessGain (directionInner p) +
        (1 / 2 : ℝ) * independentTailKernel (7 / 25) p := by
  unfold cardPositiveGain
  rw [max_zero_eq_add_max_neg_zero (cardExcessGain (directionInner p))]
  congr 1
  have h : -cardExcessGain (directionInner p) =
      (1 / 2 : ℝ) * ((7 / 25 : ℝ) / 2 * ((1 + 7 / 25) * directionInner p - 1)) := by
    unfold cardExcessGain
    ring
  rw [h, independentTailKernel, mul_max_of_nonneg _ 0 (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_zero]

theorem integral_cardBaselineEnergy_correlatedLaw (s : ℝ) :
    (∫ p, cardBaselineEnergy (directionInner p) ∂correlatedLaw s) =
      (1 - (24 / 25) ^ 2 * directionCorrelation s) / 4 := by
  have hint : Integrable directionInner (correlatedLaw s) :=
    integrable_directionInner_correlatedLaw s
  have hfun : (fun p : E × E => cardBaselineEnergy (directionInner p)) =
      fun p => (1 / 4 : ℝ) - ((24 / 25 : ℝ) ^ 2 / 4) * directionInner p := by
    funext p
    unfold cardBaselineEnergy
    ring
  rw [hfun, integral_sub (integrable_const _) (hint.const_mul _),
    integral_const, integral_const_mul, probReal_univ, one_smul]
  unfold directionCorrelation
  ring

theorem integral_cardBaselineEnergy_correlatedLaw_neg (r : ℝ) :
    (∫ p, cardBaselineEnergy (directionInner p) ∂correlatedLaw (-r)) =
      (1 + (24 / 25) ^ 2 * actualMean r) / 4 := by
  rw [integral_cardBaselineEnergy_correlatedLaw (-r)]
  unfold actualMean
  ring

theorem integral_cardPositiveGain_correlatedLaw_neg (r : ℝ) :
    (∫ p, cardPositiveGain (directionInner p) ∂correlatedLaw (-r)) =
      ((7 / 25) * (1 + (1 + 7 / 25) * actualMean r) +
        2 * actualRouteTailMoment r) / 4 := by
  have hint_inner : Integrable directionInner (correlatedLaw (-r)) :=
    integrable_directionInner_correlatedLaw (-r)
  have hint_ex : Integrable (fun p => cardExcessGain (directionInner p))
      (correlatedLaw (-r)) := by
    have hfun : (fun p : E × E => cardExcessGain (directionInner p)) =
        fun p => (7 / 100 : ℝ) - (56 / 625 : ℝ) * directionInner p := by
      funext p
      unfold cardExcessGain
      ring
    rw [hfun]
    exact (integrable_const _).sub (hint_inner.const_mul _)
  have hint_tail : Integrable (fun p => (1 / 2 : ℝ) * independentTailKernel (7 / 25) p)
      (correlatedLaw (-r)) :=
    (integrable_independentTailKernel_correlatedLaw (7 / 25) (by norm_num) (-r)).const_mul _
  simp_rw [cardPositiveGain_eq_excess_add_tailKernel]
  rw [integral_add hint_ex hint_tail, integral_const_mul]
  have hex_val : (∫ p, cardExcessGain (directionInner p) ∂correlatedLaw (-r)) =
      (7 / 25 : ℝ) / 4 * (1 + (1 + 7 / 25) * actualMean r) := by
    have hfun : (fun p : E × E => cardExcessGain (directionInner p)) =
        fun p => (7 / 100 : ℝ) - (56 / 625 : ℝ) * directionInner p := by
      funext p
      unfold cardExcessGain
      ring
    rw [hfun, integral_sub (integrable_const _) (hint_inner.const_mul _),
      integral_const, integral_const_mul, probReal_univ, one_smul]
    unfold actualMean directionCorrelation
    ring
  rw [hex_val]
  unfold actualRouteTailMoment actualTailMoment
  ring

/-- Unconditional negative-correlation hybrid edge energy bound under the actual
Gaussian pair law `correlatedLaw (-r)` for all `0 ≤ r ≤ 1`. -/
theorem hybrid_negativeCorrelation_edge_energy_bound (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    idealRatio * ((1 + 3 * r) / 4) ≤
      (22 / 25) *
        ((∫ p, cardBaselineEnergy (directionInner p) ∂correlatedLaw (-r)) +
          positiveExcess r *
            (∫ p, cardPositiveGain (directionInner p) ∂correlatedLaw (-r))) +
      (1 - 22 / 25) * ((1 + 3 * positiveExcess r) / 4) := by
  rw [integral_cardBaselineEnergy_correlatedLaw_neg r,
    integral_cardPositiveGain_correlatedLaw_neg r]
  have hmix := sameLaw_negativeCorrelation_mixture_bound r hr0 hr1
  have hid : (22 / 25 : ℝ) *
      ((1 + (24 / 25) ^ 2 * actualMean r) / 4 +
        positiveExcess r *
          (((7 / 25) * (1 + (1 + 7 / 25) * actualMean r) +
            2 * actualRouteTailMoment r) / 4)) +
      (1 - 22 / 25) * ((1 + 3 * positiveExcess r) / 4) =
      mixtureNumerator r (actualMean r) (actualRouteTailMoment r) / 4 := by
    unfold mixtureNumerator
    ring
  rw [hid]
  linarith

/-- Unconditional nonnegative-correlation hybrid edge energy bound under the
actual Gaussian pair law `correlatedLaw s` for all `0 ≤ s ≤ 1 / 3`. -/
theorem hybrid_nonnegativeCorrelation_edge_energy_bound (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 3) :
    idealRatio * ((1 - 3 * s) / 4) ≤
      (22 / 25) *
        (∫ p, cardBaselineEnergy (directionInner p) ∂correlatedLaw s) +
      (1 - 22 / 25) * (1 / 4) := by
  rw [integral_cardBaselineEnergy_correlatedLaw s]
  have hmix := sameLaw_nonnegativeCorrelation_mixture_bound s hs0 hs1
  linarith

/-! ## Concrete small-graph and threshold consumers (`proof-plan.md` Item 3) -/

/-- Canonical north-pole unit Bloch vector `(0, 0, 1)`. -/
def northBloch : Fin 3 → ℝ := ![0, 0, 1]

/-- Canonical south-pole unit Bloch vector `(0, 0, -1)`. -/
def southBloch : Fin 3 → ℝ := ![0, 0, -1]

theorem northBloch_unit : ∑ k : Fin 3, (northBloch k) ^ 2 = 1 := by
  simp [northBloch, Fin.sum_univ_three]

theorem southBloch_unit : ∑ k : Fin 3, (southBloch k) ^ 2 = 1 := by
  simp [southBloch, Fin.sum_univ_three]

/-- Single-edge (`K₂`) antiparallel consumer: `northBloch` and `southBloch` give
baseline energy `1201 / 2500`, positive gain `399 / 2500`, and total filtered
pair energy `16 / 25`. -/
theorem singleEdge_antiparallel_energy :
    cardBaselineEnergy (blochInner northBloch southBloch) = 1201 / 2500 ∧
      cardPositiveGain (blochInner northBloch southBloch) = 399 / 2500 ∧
      (Matrix.trace (qmcEdgeTerm * filteredPairDensity northBloch southBloch)).re =
        16 / 25 := by
  have hb : blochInner northBloch southBloch = -1 := by
    simp [blochInner, northBloch, southBloch, Fin.sum_univ_three]
  rw [filteredPairDensity_energy northBloch southBloch northBloch_unit southBloch_unit, hb]
  norm_num [cardBaselineEnergy, cardPositiveGain, cardExcessGain]

/-- Zero-excess threshold (`δ = 0`) consumer: at `t = 25 / 32`, `cardExcessGain t = 0`
and `cardPositiveGain t = 0`. -/
theorem zeroExcess_threshold_values :
    cardExcessGain (25 / 32) = 0 ∧
      cardPositiveGain (25 / 32) = 0 ∧
      cardBaselineEnergy (25 / 32) = 7 / 100 := by
  norm_num [cardExcessGain, cardPositiveGain, cardBaselineEnergy]

/-- Triangle (`K₃`, `E = Fin 3`) consumer: for three candidate single-edge
matchings `m i e = decide (i = e)` with antiparallel spinors on edge `0` and
parallel spinors on edges `1, 2`, selecting matching `0` achieves total quantum
energy `16 / 25 + 2 * (49 / 2500) = 849 / 1250`, strictly exceeding matchings `1` and `2`. -/
theorem triangle_matching_switch_energy :
    let a : Fin 3 → Fin 3 → ℝ := ![northBloch, northBloch, northBloch]
    let b : Fin 3 → Fin 3 → ℝ := ![southBloch, northBloch, northBloch]
    let m : Fin 3 → Fin 3 → Bool := fun i e => decide (i = e)
    (∑ e : Fin 3, (Matrix.trace (qmcEdgeTerm * edgeReducedState a b m 0 e)).re) =
        849 / 1250 ∧
      (∑ e : Fin 3, (Matrix.trace (qmcEdgeTerm * edgeReducedState a b m 1 e)).re) =
        1299 / 2500 ∧
      (∑ e : Fin 3, (Matrix.trace (qmcEdgeTerm * edgeReducedState a b m 1 e)).re) <
        (∑ e : Fin 3, (Matrix.trace (qmcEdgeTerm * edgeReducedState a b m 0 e)).re) := by
  intro a b m
  have ha : ∀ e : Fin 3, ∑ k : Fin 3, (a e k) ^ 2 = 1 := by
    intro e
    fin_cases e <;> exact northBloch_unit
  have hb : ∀ e : Fin 3, ∑ k : Fin 3, (b e k) ^ 2 = 1 := by
    intro e
    fin_cases e
    · exact southBloch_unit
    · exact northBloch_unit
    · exact northBloch_unit
  have h01 : blochInner northBloch southBloch = -1 := by
    simp [blochInner, northBloch, southBloch, Fin.sum_univ_three]
  have h00 : blochInner northBloch northBloch = 1 := by
    simp [blochInner, northBloch, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, edgeReducedState_energy a b ha hb m]
  dsimp [a, b, m]
  rw [h01, h00]
  norm_num [cardBaselineEnergy, cardPositiveGain, cardExcessGain]

/-- Four-vertex graph consumer with an unmatched vertex (`P₄` / star on 4 vertices,
`E = Fin 3`) and matching switch: comparing a 2-edge matching `i = 0` (`e = 0, 2`)
against a 1-edge matching `i = 1` (`e = 1`, leaving two vertices unmatched) when
only edge `1` has antiparallel spinors (`t = -1`) and edges `0, 2` have parallel
spinors (`t = 1`, where `cardPositiveGain 1 = 0` is filtered out). -/
theorem fourVertex_unmatched_and_switch_energy :
    let a : Fin 3 → Fin 3 → ℝ := ![northBloch, northBloch, northBloch]
    let b : Fin 3 → Fin 3 → ℝ := ![northBloch, southBloch, northBloch]
    let m : Fin 2 → Fin 3 → Bool := fun i e =>
      if i = 0 then decide (e = 0 ∨ e = 2) else decide (e = 1)
    (∑ e : Fin 3, (Matrix.trace (qmcEdgeTerm * edgeReducedState a b m 0 e)).re) =
        1299 / 2500 ∧
      (∑ e : Fin 3, (Matrix.trace (qmcEdgeTerm * edgeReducedState a b m 1 e)).re) =
        849 / 1250 ∧
      (∑ e : Fin 3, (Matrix.trace (qmcEdgeTerm * edgeReducedState a b m 0 e)).re) <
        (∑ e : Fin 3, (Matrix.trace (qmcEdgeTerm * edgeReducedState a b m 1 e)).re) := by
  intro a b m
  have ha : ∀ e : Fin 3, ∑ k : Fin 3, (a e k) ^ 2 = 1 := by
    intro e
    fin_cases e <;> exact northBloch_unit
  have hb : ∀ e : Fin 3, ∑ k : Fin 3, (b e k) ^ 2 = 1 := by
    intro e
    fin_cases e
    · exact northBloch_unit
    · exact southBloch_unit
    · exact northBloch_unit
  have h01 : blochInner northBloch southBloch = -1 := by
    simp [blochInner, northBloch, southBloch, Fin.sum_univ_three]
  have h00 : blochInner northBloch northBloch = 1 := by
    simp [blochInner, northBloch, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, edgeReducedState_energy a b ha hb m]
  dsimp [a, b, m]
  rw [h01, h00]
  norm_num [cardBaselineEnergy, cardPositiveGain, cardExcessGain]

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.WholeGraphMatchingEnergy
