import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GeneralGraphStateRounding
import Mathlib.Analysis.Matrix.Order
set_option backward.isDefEq.respectTransparency false
/-!
# Exact matching relaxation data and vertex-dimensional rounding

The input consists of a real vertex-by-vertex correlation matrix `C` and one
real excess variable per edge `x`. Feasibility explicitly includes every
nonnegative matching-support comparison against the canonical matching family.
These are constraints on `|V|² + |E|` real scalars, not an implemented separation
oracle or an optimizer.

The positive square root of `C` supplies Gram vectors in `EuclideanSpace ℝ V`.
Rounding these vectors uses the existing actual quantum-state selectors and
their expectation theorem. The finite matching family can be exponentially
large; no polynomial running time or finite-precision circuit is asserted.
-/

set_option autoImplicit false

open MeasureTheory Matrix
open scoped BigOperators MatrixOrder ComplexOrder RealInnerProductSpace
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open PhysicalGlobalState MatchingAugmentedSDP StarBoundsAndGramRounding
open EndToEndQuantumApproximation IndependentMatchingBridge
open SupportFunctionRounding GeneralGraphStateRounding

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchingRelaxationRounding

noncomputable section

/-- Exact feasible data for the correlation-and-matching relaxation. The full
nonnegative support comparison is an explicit constraint. -/
structure MatchingRelaxationFeasible
    {V E : Type*} [DecidableEq V] [Fintype E]
    (src dst : E → V) (C : Matrix V V ℝ) (x : E → ℝ) : Prop where
  gram_posSemidef : C.PosSemidef
  diagonal_one : ∀ v : V, C v v = 1
  edge_upper : ∀ e : E, C (src e) (dst e) ≤ 1 / 3
  excess_lower : ∀ e : E, sdpEdgeExcess (C (src e) (dst e)) ≤ x e
  matching_support : HasNonnegativeMatchingSupport src dst
    (graphMatchingCandidate src dst) x

/-- The `/4`-normalized linear objective, depending only on the supplied real
correlation matrix and edge weights. -/
def matchingRelaxationObjective
    {V E : Type*} [Fintype E] (w : E → ℝ) (src dst : E → V)
    (C : Matrix V V ℝ) : ℝ :=
  ∑ e : E, w e * cardEdgeVal (C (src e) (dst e))

/-- Columns of the real positive square root give one coordinate per vertex.
The definition has no reference-state or exponentially large Gram index. -/
def relaxationGramVec {V : Type*} [Fintype V] [DecidableEq V]
    (C : Matrix V V ℝ) (v : V) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (fun i => CFC.sqrt C i v)

/-- Exact Gram realization of a real PSD matrix in the vertex coordinate space. -/
theorem relaxationGramVec_inner
    {V : Type*} [Fintype V] [DecidableEq V]
    {C : Matrix V V ℝ} (hC : C.PosSemidef) (u v : V) :
    ⟪relaxationGramVec C u, relaxationGramVec C v⟫ = C u v := by
  have hsqrt : (CFC.sqrt C).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).isHermitian
  have hfactor : (CFC.sqrt C)ᴴ * CFC.sqrt C = C := by
    rw [hsqrt.eq]
    exact CFC.sqrt_mul_sqrt_self C hC.nonneg
  calc
    ⟪relaxationGramVec C u, relaxationGramVec C v⟫ =
        ((CFC.sqrt C)ᴴ * CFC.sqrt C) u v := by
      simp only [relaxationGramVec, EuclideanSpace.inner_toLp_toLp,
        Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct,
        Pi.star_apply, star_trivial]
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _
    _ = C u v := congrArg (fun A => A u v) hfactor

/-- A unit diagonal gives unit Euclidean Gram vectors. -/
theorem relaxationGramVec_norm
    {V : Type*} [Fintype V] [DecidableEq V]
    {C : Matrix V V ℝ} (hC : C.PosSemidef)
    (hdiag : ∀ v : V, C v v = 1) (v : V) :
    ‖relaxationGramVec C v‖ = 1 := by
  have hsq : ‖relaxationGramVec C v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, relaxationGramVec_inner hC, hdiag]
  nlinarith [norm_nonneg (relaxationGramVec C v)]

/-- Every real PSD unit-diagonal matrix has entries in `[-1,1]`. -/
theorem correlation_entry_bounds
    {V : Type*} [Fintype V] [DecidableEq V]
    {C : Matrix V V ℝ} (hC : C.PosSemidef)
    (hdiag : ∀ v : V, C v v = 1) (u v : V) :
    -1 ≤ C u v ∧ C u v ≤ 1 := by
  have h := abs_real_inner_le_norm (relaxationGramVec C u) (relaxationGramVec C v)
  rw [relaxationGramVec_inner hC, relaxationGramVec_norm hC hdiag,
    relaxationGramVec_norm hC hdiag, one_mul] at h
  exact abs_le.mp h

/-- Convert the already proved Pauli quadratic-form bound to the actual
`Matrix.PosSemidef` predicate without introducing reference-state Gram indices. -/
theorem statePauliGram_posSemidef
    {V : Type*} [DecidableEq V] [Fintype V]
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hρ : ρ.PosSemidef) :
    Matrix.PosSemidef (statePauliGram ρ : Matrix V V ℝ) := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext u v
    simp only [Matrix.conjTranspose_apply, star_trivial]
    exact statePauliGram_symm ρ v u
  · intro c
    have heq : star c ⬝ᵥ ((statePauliGram ρ : Matrix V V ℝ) *ᵥ c) =
        ∑ u : V, ∑ v : V, c u * c v * statePauliGram ρ u v := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      ring
    rw [heq]
    exact statePauliGram_quadratic_nonneg hρ c

/-- Every physical density matrix supplies a feasible relaxation point on a
finite simple graph. Matching support follows from the general spectral bound. -/
theorem physical_matchingRelaxation_feasible
    {V E : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    MatchingRelaxationFeasible src dst (statePauliGram ρ)
      (fun e => sdpEdgeExcess (statePauliGram ρ (src e) (dst e))) := by
  refine ⟨statePauliGram_posSemidef hρ, statePauliGram_diag htr, ?_,
    fun _ => le_rfl, ?_⟩
  · intro e
    exact (statePauliGram_box_bounds hρ htr (src e) (dst e) (hne e)).1.2
  · exact physical_excess_has_matching_support src dst hne hsimple ρ hρ htr

/-- At a physical feasible point, the relaxation objective is exactly the
actual statement-normalized Hamiltonian energy. -/
theorem matchingRelaxationObjective_physical_eq
    {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
    (w : E → ℝ) (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ) (htr : Matrix.trace ρ = 1) :
    matchingRelaxationObjective w src dst (statePauliGram ρ) =
      (Matrix.trace (globalGraphHamiltonian w src dst * ρ)).re := by
  unfold matchingRelaxationObjective globalGraphHamiltonian
  rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    statePauliGram_edge_energy htr (src e) (dst e) (hne e)]

/-- The lower excess constraint and full support comparisons automatically
bound every excess variable between zero and one. -/
theorem MatchingRelaxationFeasible.excess_bounds
    {V E : Type*} [DecidableEq V] [Fintype E]
    {src dst : E → V} {C : Matrix V V ℝ} {x : E → ℝ}
    (h : MatchingRelaxationFeasible src dst C x) (e : E) :
    0 ≤ x e ∧ x e ≤ 1 := by
  classical
  constructor
  · exact (le_max_right _ 0).trans (h.excess_lower e)
  · obtain ⟨j, hj⟩ := h.matching_support
      (fun f => if f = e then 1 else 0) (by intro f; split_ifs <;> norm_num)
    have he : x e ≤
        if (src e, dst e) ∈ graphMatchingCandidate src dst j then 1 else 0 := by
      simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] using hj
    apply he.trans
    split_ifs <;> norm_num

/-- All feasible correlation entries remain in a fixed compact scalar range. -/
theorem MatchingRelaxationFeasible.correlation_bounds
    {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
    {src dst : E → V} {C : Matrix V V ℝ} {x : E → ℝ}
    (h : MatchingRelaxationFeasible src dst C x) (u v : V) :
    -1 ≤ C u v ∧ C u v ≤ 1 :=
  correlation_entry_bounds h.gram_posSemidef h.diagonal_one u v

/-- Feasible statement-normalized edge objectives lie in `[0,1]`. -/
theorem MatchingRelaxationFeasible.edge_value_bounds
    {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
    {src dst : E → V} {C : Matrix V V ℝ} {x : E → ℝ}
    (h : MatchingRelaxationFeasible src dst C x) (e : E) :
    0 ≤ cardEdgeVal (C (src e) (dst e)) ∧
      cardEdgeVal (C (src e) (dst e)) ≤ 1 := by
  have hlow := (h.correlation_bounds (src e) (dst e)).1
  have hupp := h.edge_upper e
  unfold cardEdgeVal
  constructor <;> linarith

/-- The exact feasible objective is bounded by the total nonnegative weight. -/
theorem MatchingRelaxationFeasible.objective_bounds
    {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
    {src dst : E → V} {C : Matrix V V ℝ} {x : E → ℝ}
    (h : MatchingRelaxationFeasible src dst C x)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    0 ≤ matchingRelaxationObjective w src dst C ∧
      matchingRelaxationObjective w src dst C ≤ ∑ e : E, w e := by
  constructor
  · exact Finset.sum_nonneg fun e _ => mul_nonneg (hw e) (h.edge_value_bounds e).1
  · apply Finset.sum_le_sum
    intro e _
    exact (mul_le_mul_of_nonneg_left (h.edge_value_bounds e).2 (hw e)).trans_eq (mul_one _)

/-- Every feasible relaxation point gives the actual selector state and an
`idealRatio` expectation guarantee using only vertex-dimensional Gram vectors.
The matching support constraint is consumed explicitly; no optimizer is built. -/
theorem matchingRelaxation_idealRatio
    {V E : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (C : Matrix V V ℝ) (x : E → ℝ)
    (h : MatchingRelaxationFeasible src dst C x) :
    let cand := graphMatchingCandidate src dst
    let j₀ := emptyGraphMatchingIndex src dst
    let gVec := relaxationGramVec C
    (∀ Z : Fin 3 → EuclideanSpace ℝ V,
      (sampleGlobalHybridDensity w src dst cand j₀ gVec Z).PosSemidef ∧
        Matrix.trace (sampleGlobalHybridDensity w src dst cand j₀ gVec Z) = 1) ∧
    Measurable (sampleQuantumHybridEnergy w src dst cand j₀ gVec) ∧
    Integrable (sampleQuantumHybridEnergy w src dst cand j₀ gVec) (threeRowLaw V) ∧
    idealRatio * matchingRelaxationObjective w src dst C ≤
      ∫ Z : Fin 3 → EuclideanSpace ℝ V,
        sampleQuantumHybridEnergy w src dst cand j₀ gVec Z ∂(threeRowLaw V) := by
  dsimp only
  have hunit : ∀ v : V, ‖relaxationGramVec C v‖ = 1 :=
    relaxationGramVec_norm h.gram_posSemidef h.diagonal_one
  have hupper : ∀ e : E,
      ⟪relaxationGramVec C (src e), relaxationGramVec C (dst e)⟫ ≤ 1 / 3 := by
    intro e
    rw [relaxationGramVec_inner h.gram_posSemidef]
    exact h.edge_upper e
  have hx : ∀ e : E,
      sdpEdgeExcess ⟪relaxationGramVec C (src e), relaxationGramVec C (dst e)⟫ ≤ x e := by
    intro e
    rw [relaxationGramVec_inner h.gram_posSemidef]
    exact h.excess_lower e
  obtain ⟨hstate, hmeas, hint, hideal⟩ :=
    sampleQuantumHybridEnergy_expectation_ge_idealRatio_of_support w hw src dst hne
      (relaxationGramVec C) hunit hupper (graphMatchingCandidate src dst)
      (emptyGraphMatchingIndex src dst) (graphMatchingCandidate_isValid src dst hne)
      (fun j e => reverse_not_mem_edgeSetMatching src dst hne hsimple j.val e)
      x hx h.matching_support
  refine ⟨fun Z => (hstate Z).1, hmeas, hint, ?_⟩
  simpa only [relaxationGramVec_inner h.gram_posSemidef, matchingRelaxationObjective]
    using hideal

/-- Physical reference states can use the same vertex-dimensional rounding.
The output depends on the reference only through its real Pauli correlation
matrix; the reference's exponentially indexed Gram construction is not used. -/
theorem physical_matchingRelaxation_idealRatio
    {V E : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    let cand := graphMatchingCandidate src dst
    let j₀ := emptyGraphMatchingIndex src dst
    let gVec := relaxationGramVec (statePauliGram ρ)
    (∀ Z : Fin 3 → EuclideanSpace ℝ V,
      (sampleGlobalHybridDensity w src dst cand j₀ gVec Z).PosSemidef ∧
        Matrix.trace (sampleGlobalHybridDensity w src dst cand j₀ gVec Z) = 1) ∧
    Measurable (sampleQuantumHybridEnergy w src dst cand j₀ gVec) ∧
    Integrable (sampleQuantumHybridEnergy w src dst cand j₀ gVec) (threeRowLaw V) ∧
    idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ)).re ≤
      ∫ Z : Fin 3 → EuclideanSpace ℝ V,
        sampleQuantumHybridEnergy w src dst cand j₀ gVec Z ∂(threeRowLaw V) := by
  have h := matchingRelaxation_idealRatio w hw src dst hne hsimple
    (statePauliGram ρ) (fun e => sdpEdgeExcess (statePauliGram ρ (src e) (dst e)))
    (physical_matchingRelaxation_feasible src dst hne hsimple ρ hρ htr)
  simpa only [matchingRelaxationObjective_physical_eq w src dst hne ρ htr] using h

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchingRelaxationRounding
