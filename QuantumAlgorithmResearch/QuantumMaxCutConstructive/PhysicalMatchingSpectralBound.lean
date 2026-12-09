import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SimpleGraphProjectorGeometry
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.WeightedProjectorMatchingBound
import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
import Mathlib.Data.Finset.Max
set_option backward.isDefEq.respectTransparency false
/-!
# General physical matching bounds for simple graphs

Specialize the finite-projector induction to actual singlet edge operators,
then bound the positive SDP excess against every nonnegative test weight.
The finite maximum here supplies a mathematical matching witness; it does not
assert a polynomial-time matching implementation or a graph-input algorithm.
-/

set_option autoImplicit false

open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open PhysicalGlobalState TriangleSpectralBound MatchingAugmentedSDP
open SimpleGraphProjectorGeometry WeightedProjectorMatchingBound

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PhysicalMatchingSpectralBound

private theorem density_trace_le_euclidean_norm
    {I : Type*} [Fintype I] [DecidableEq I]
    (A ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1) :
    (Matrix.trace (A * ρ)).re ≤
      ‖Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) A‖ := by
  have htn : Matrix.traceNorm ρ = 1 := by
    simpa only [ht, RCLike.ofReal_re, RCLike.one_re] using
      congrArg (RCLike.re (K := ℂ)) (Matrix.PosSemidef.traceNorm_eq_trace hρ)
  rw [Matrix.l2_opNorm_toEuclideanCLM]
  calc
    _ ≤ |(Matrix.trace (A * ρ)).re| := le_abs_self _
    _ ≤ ‖Matrix.trace (A * ρ)‖ := Complex.abs_re_le_norm _
    _ ≤ Matrix.traceNorm (A * ρ) := Matrix.abs_trace_le_traceNorm _
    _ ≤ ‖A‖ * Matrix.traceNorm ρ := Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
    _ = ‖A‖ := by rw [htn, mul_one]

/-- The matching spectral bound on an arbitrary finite subset of simple
physical edges. All qubits, including spectator vertices, remain in the space. -/
theorem weighted_singlet_norm_le_matching_bound
    {E V : Type*} [DecidableEq E] [DecidableEq V] [Fintype V]
    (F : Finset E) (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (w : E → ℝ) (hw : ∀ e ∈ F, 0 ≤ w e) (B : ℝ)
    (hB : ∀ M : Finset E, M ⊆ F →
      (↑M : Set E).Pairwise (fun e f => ¬ EdgeAdjacent src dst e f) →
      (∑ e ∈ M, w e) ≤ B) :
    ‖Matrix.toEuclideanCLM (n := V → Fin 2) (𝕜 := ℂ)
      (∑ e ∈ F, (w e : ℂ) • embedTwoQubit (src e) (dst e) qmcEdgeTerm)‖ ≤
      ((∑ e ∈ F, w e) + B) / 2 := by
  exact weighted_projector_matching_norm_bound F (EdgeAdjacent src dst)
    (edgeAdjacent_symm src dst) (edgeAdjacent_irrefl src dst)
    (fun e => embedTwoQubit (src e) (dst e) qmcEdgeTerm)
    (fun e _ => singletProjector_posSemidef _ _ (hne e))
    (fun e _ => embedTwoQubit_qmcEdgeTerm_idem _ _ (hne e))
    (fun e _ f _ h => adjacentSingletProjectors_compress src dst hne hsimple e f h)
    (fun e _ f _ hef h => nonadjacentSingletProjectors_commute src dst hne e f hef h)
    w hw B hB

/-- A density matrix satisfies the same weighted matching energy bound. -/
theorem weighted_singlet_density_le_matching_bound
    {E V : Type*} [DecidableEq E] [DecidableEq V] [Fintype V]
    (F : Finset E) (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (w : E → ℝ) (hw : ∀ e ∈ F, 0 ≤ w e) (B : ℝ)
    (hB : ∀ M : Finset E, M ⊆ F →
      (↑M : Set E).Pairwise (fun e f => ¬ EdgeAdjacent src dst e f) →
      (∑ e ∈ M, w e) ≤ B)
    (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1) :
    (∑ e ∈ F, w e * cardEdgeVal (statePauliGram ρ (src e) (dst e))) ≤
      ((∑ e ∈ F, w e) + B) / 2 := by
  have hn := weighted_singlet_norm_le_matching_bound F src dst hne hsimple w hw B hB
  have hd := density_trace_le_euclidean_norm
    (∑ e ∈ F, (w e : ℂ) • embedTwoQubit (src e) (dst e) qmcEdgeTerm) ρ hρ ht
  have heq : (Matrix.trace
      ((∑ e ∈ F, (w e : ℂ) • embedTwoQubit (src e) (dst e) qmcEdgeTerm) * ρ)).re =
      ∑ e ∈ F, w e * cardEdgeVal (statePauliGram ρ (src e) (dst e)) := by
    simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    apply Finset.sum_congr rfl
    intro e _
    rw [statePauliGram_edge_energy ht _ _ (hne e)]
  rw [heq] at hd
  exact hd.trans hn

/-- Every nonnegative test-weight comparison for physical positive excess
reduces to the maximum weight of an ordinary matching. -/
theorem positive_excess_weight_le_matching_bound
    {E V : Type*} [DecidableEq E] [DecidableEq V] [Fintype V]
    (F : Finset E) (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (c : E → ℝ) (hc : ∀ e ∈ F, 0 ≤ c e) (B : ℝ)
    (hB : ∀ M : Finset E, M ⊆ F →
      (↑M : Set E).Pairwise (fun e f => ¬ EdgeAdjacent src dst e f) →
      (∑ e ∈ M, c e) ≤ B)
    (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1) :
    (∑ e ∈ F, c e * sdpEdgeExcess (statePauliGram ρ (src e) (dst e))) ≤ B := by
  classical
  let w : E → ℝ := fun e =>
    if 1 < sdpEdgeVal (statePauliGram ρ (src e) (dst e)) then c e else 0
  have hw : ∀ e ∈ F, 0 ≤ w e := by
    intro e he
    dsimp [w]
    split_ifs
    · exact hc e he
    · exact le_rfl
  have hwB : ∀ M : Finset E, M ⊆ F →
      (↑M : Set E).Pairwise (fun e f => ¬ EdgeAdjacent src dst e f) →
      (∑ e ∈ M, w e) ≤ B := by
    intro M hMF hM
    apply le_trans (b := ∑ e ∈ M, c e) _ (hB M hMF hM)
    apply Finset.sum_le_sum
    intro e he
    dsimp [w]
    split_ifs
    · exact le_rfl
    · exact hc e (hMF he)
  have henergy := weighted_singlet_density_le_matching_bound
    F src dst hne hsimple w hw B hwB ρ hρ ht
  have hid : (∑ e ∈ F, c e * sdpEdgeExcess (statePauliGram ρ (src e) (dst e))) =
      2 * (∑ e ∈ F, w e * cardEdgeVal (statePauliGram ρ (src e) (dst e))) -
        ∑ e ∈ F, w e := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [sdpEdgeExcess_eq_ite]
    dsimp [w]
    split_ifs
    · rw [sdpEdgeVal_eq_two_mul_cardEdgeVal]
      ring
    · ring
  rw [hid]
  linarith

/-- A finite simple graph admits an actual independent edge-set witness for
every nonnegative positive-excess support comparison. No matching or spectral
comparison is supplied as an external premise. -/
theorem exists_matching_dominating_positive_excess
    {E V : Type*} [DecidableEq E] [DecidableEq V] [Fintype V]
    (F : Finset E) (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (c : E → ℝ) (hc : ∀ e ∈ F, 0 ≤ c e)
    (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1) :
    ∃ M : Finset E, M ⊆ F ∧
      (↑M : Set E).Pairwise (fun e f => ¬ EdgeAdjacent src dst e f) ∧
      (∑ e ∈ F, c e * sdpEdgeExcess (statePauliGram ρ (src e) (dst e))) ≤
        ∑ e ∈ M, c e := by
  classical
  let family : Finset (Finset E) := F.powerset.filter
    (fun M : Finset E => (↑M : Set E).Pairwise (fun e f => ¬ EdgeAdjacent src dst e f))
  have hempty : (∅ : Finset E) ∈ family := by simp [family]
  obtain ⟨M, hM, hmax⟩ := family.exists_max_image
    (fun N => ∑ e ∈ N, c e) ⟨∅, hempty⟩
  have hM' : M ⊆ F ∧
      (↑M : Set E).Pairwise (fun e f => ¬ EdgeAdjacent src dst e f) := by
    simpa only [family, Finset.mem_filter, Finset.mem_powerset] using hM
  refine ⟨M, hM'.1, hM'.2, ?_⟩
  apply positive_excess_weight_le_matching_bound F src dst hne hsimple c hc
    (∑ e ∈ M, c e) _ ρ hρ ht
  intro N hNF hN
  exact hmax N (by simpa only [family, Finset.mem_filter, Finset.mem_powerset] using ⟨hNF, hN⟩)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PhysicalMatchingSpectralBound
