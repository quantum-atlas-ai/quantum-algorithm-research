module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.TreeVoltageReadout
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!

# Instantiate the electrical flow compared with the executed solver
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators InnerProductSpace

@[expose] public section

variable {E V : Type} [Fintype E]

/-- Map a flow to the coordinates in which the resistance inner product is
the ordinary Euclidean inner product. -/
noncomputable def flowCoordinates (r : E → ℝ) : (E → ℝ) →ₗ[ℝ] EuclideanSpace ℝ E where
  toFun f := WithLp.toLp 2 (fun e => Real.sqrt (r e) * f e)
  map_add' f g := by
    ext e
    simp [Pi.add_apply, mul_add]
  map_smul' c f := by
    ext e
    simp only [Pi.smul_apply, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-- The ordinary pairing of transformed flows is their weighted pairing. -/
theorem flowCoordinates_inner (r f z : E → ℝ) (hr : ∀ e, 0 ≤ r e) :
    ⟪flowCoordinates r f, flowCoordinates r z⟫_ℝ = cycleResidual r f z := by
  simp only [flowCoordinates, cycleResidual, PiLp.inner_apply, LinearMap.coe_mk, AddHom.coe_mk,
    RCLike.inner_apply, conj_trivial]
  refine sum_congr rfl fun e _ => ?_
  have hh := Real.sq_sqrt (hr e)
  linear_combination (z e * f e) * hh

/-- A feasible demand has an orthogonal, minimum-energy flow. The
circulation space here is derived from the actual divergence. -/
theorem electricalFlow_exists (D : (E → ℝ) →ₗ[ℝ] (V → ℝ)) (r initial : E → ℝ) (hr : ∀ e, 0 ≤ r e) :
    ∃ opt, D opt = D initial ∧ (∀ z, D z = 0 → cycleResidual r opt z = 0) := by
  let A := flowCoordinates r
  let C := Submodule.map A D.ker
  obtain ⟨δ, hδ, hMap⟩ := Submodule.mem_map.mp (C.starProjection_apply_mem (A initial))
  have hDelta : D δ = 0 := LinearMap.mem_ker.mp hδ
  refine ⟨initial - δ, by rw [map_sub, hDelta, sub_zero], ?_⟩
  intro z hz
  have hZ : A z ∈ C := Submodule.mem_map.mpr ⟨z, LinearMap.mem_ker.mpr hz, rfl⟩
  have hOrth : A (initial - δ) ∈ Cᗮ := by
    rw [map_sub, hMap]
    exact C.sub_starProjection_mem_orthogonal (A initial)
  exact (flowCoordinates_inner r (initial - δ) z hr).symm.trans
    (Submodule.inner_left_of_mem_orthogonal hZ hOrth)

/-- Effective resistance specified by the minimum energy of a feasible
unit flow. The infimum is attained when a feasible flow is available. -/
noncomputable def flowResistance (D : (E → ℝ) →ₗ[ℝ] (V → ℝ)) (r : E → ℝ) (demand : V → ℝ) : ℝ :=
  sInf {value | ∃ f, D f = demand ∧ flowEnergy r f = value}

/-- Orthogonality to every circulation gives an attained minimum on the
affine feasible set, including the zero-demand case. -/
theorem flowResistance_eq (D : (E → ℝ) →ₗ[ℝ] (V → ℝ)) (r opt : E → ℝ) (hr : ∀ e, 0 ≤ r e)
    (hOpt : ∀ z, D z = 0 → cycleResidual r opt z = 0) :
    flowResistance D r (D opt) = flowEnergy r opt := by
  apply IsLeast.csInf_eq
  refine ⟨⟨opt, rfl, rfl⟩, ?_⟩
  rintro value ⟨f, hf, rfl⟩
  have hz : D (f - opt) = 0 := by rw [map_sub, hf, sub_self]
  have hGap := flow_gap_eq r f opt (hOpt _ hz)
  exact sub_nonneg.mp (hGap ▸ flowEnergy_nonneg r (f - opt) hr)

/-- A unit demand at distinct endpoints has positive minimum energy when
every resistance is strictly positive. -/
theorem dipole_energy_pos [DecidableEq V] (D : (E → ℝ) →ₗ[ℝ] (V → ℝ))
    (r opt : E → ℝ) (hr : ∀ e, 0 < r e) (s t : V) (hst : s ≠ t)
    (hFeas : D opt = Pi.single s 1 - Pi.single t 1) : 0 < flowEnergy r opt := by
  have hnn := flowEnergy_nonneg r opt (fun e => (hr e).le)
  have hne : flowEnergy r opt ≠ 0 := by
    intro hZero
    have hFlow : opt = 0 := by
      funext e
      have hTerm := single_le_sum (f := fun i => r i * opt i ^ 2)
        (fun i _ => mul_nonneg (hr i).le (sq_nonneg _)) (mem_univ e)
      have hBound : r e * opt e ^ 2 ≤ 0 := hTerm.trans_eq hZero
      have hSq : opt e ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hBound (hr e)
      exact eq_zero_of_pow_eq_zero (le_antisymm hSq (sq_nonneg _))
    rw [hFlow, map_zero] at hFeas
    have he := congrFun hFeas s
    simp [hst] at he
  exact lt_of_le_of_ne hnn hne.symm

variable [DecidableEq V] [DecidableEq E] [Fintype V] {height m : ℕ}

/-- The literal rooted-tree initialization provides the required feasible
flow. The executed integer solver has a relative readout bound against
the variational resistance, with no externally supplied optimizer. -/
theorem rootedSolve_readout (T : RootedEdgeTree V E height) (r : E → ℕ)
    (hr : ∀ e, 0 < r e) (chord : Fin m ↪ E)
    (hPartition : ∀ e, e ∈ Set.range chord ↔ ∀ v, v ≠ T.ground → T.parentEdge v ≠ e)
    (hm : 0 < m) (scale : ℕ) (hs : 0 < scale) (s t : V) (hst : s ≠ t)
    (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    let G := T.integerCycles r hr chord hPartition
    let start := T.initialTreeFlow scale s t
    let R := flowResistance T.divergence G.weight (Pi.single s 1 - Pi.single t 1)
    seedChance (fun seed : Fin d → Fin G.scores.sum =>
      |(G.readoutNumerator (G.solve start seed) : ℝ) / (scale : ℝ) ^ 2 - R| > ε * R) ≤
      (G.contraction ^ d * flowEnergy G.weight (decodeFlow scale start) +
        G.rounding scale * (G.scores.sum : ℝ)) / (ε * R) := by
  let G := T.integerCycles r hr chord hPartition
  let start := T.initialTreeFlow scale s t
  have hR (e : E) : 0 < G.weight e := by
    change (0 : ℝ) < (r e : ℝ)
    exact_mod_cast hr e
  obtain ⟨opt, hFeas, hOpt⟩ := electricalFlow_exists T.divergence G.weight (decodeFlow scale start)
    (fun e => (hR e).le)
  have hDemand : T.divergence opt = Pi.single s 1 - Pi.single t 1 :=
    hFeas.trans (T.initialTreeFlow_feasible scale hs s t)
  have hPos := dipole_energy_pos T.divergence G.weight opt hR s t hst hDemand
  have hResistance := flowResistance_eq T.divergence G.weight opt (fun e => (hR e).le) hOpt
  rw [hDemand] at hResistance
  dsimp only
  rw [hResistance]
  refine (G.readout_relative_failure hm scale hs start opt hFeas.symm hOpt hPos d ε hε).trans ?_
  apply div_le_div_of_nonneg_right _ (mul_nonneg hε.le hPos.le)
  have hGap : G.gap scale opt start = flowEnergy G.weight (decodeFlow scale start) - flowEnergy G.weight opt :=
    (flow_gap_eq G.weight _ _ (hOpt _ (by rw [map_sub, hFeas, sub_self]))).symm
  have hCont : 0 ≤ G.contraction := by
    have hOne : (1 : ℝ) ≤ (G.scores.sum : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (G.sum_scores_pos hm))
    have hPos : (0 : ℝ) < G.scores.sum := by exact_mod_cast G.sum_scores_pos hm
    exact sub_nonneg.mpr ((div_le_one hPos).mpr hOne)
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (hGap.trans_le (sub_le_self _ hPos.le)) (pow_nonneg hCont _)) _

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
