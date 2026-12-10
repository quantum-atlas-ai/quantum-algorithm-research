module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.GroundedResistance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.BitVec
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Grounded energy and the exact resistance embedding
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

variable {V E : Type} [Fintype E] {w : ℕ}

/-- One input edge record. The stored conductance is decoded from its finite word. -/
structure ConductanceEdge (V : Type) (w : ℕ) where
  source : V
  target : V
  word : BitVec w

/-- Decode a positive integer conductance at the common input scale. -/
def ConductanceEdge.weight (e : ConductanceEdge V w) : ℝ := e.word.toNat

theorem ConductanceEdge.weight_nonneg (e : ConductanceEdge V w) : 0 ≤ e.weight := by
  unfold ConductanceEdge.weight
  positivity

/-- Weighted bilinear energy on a literal edge table, with multiplicity of parallel edges. -/
def edgeBilinear (edges : E → ConductanceEdge V w) (x y : V → ℝ) : ℝ :=
  ∑ i, (edges i).weight * (x (edges i).source - x (edges i).target) *
    (y (edges i).source - y (edges i).target)

/-- The same edge table's weighted square energy. -/
def edgeEnergy (edges : E → ConductanceEdge V w) (x : V → ℝ) : ℝ :=
  ∑ i, (edges i).weight * (x (edges i).source - x (edges i).target) ^ 2

theorem edgeEnergy_nonneg (edges : E → ConductanceEdge V w) (x : V → ℝ) :
    0 ≤ edgeEnergy edges x :=
  sum_nonneg fun i _ => mul_nonneg (edges i).weight_nonneg (sq_nonneg _)

/-- An adjacent pair is witnessed by a literal positive-conductance table entry. -/
def WordAdjacent (edges : E → ConductanceEdge V w) (x y : V) : Prop :=
  ∃ i : E, 1 ≤ (edges i).weight ∧
    ((edges i).source = x ∧ (edges i).target = y ∨ (edges i).source = y ∧ (edges i).target = x)

/-- An explicit edge walk with its length (either orientation of an edge can be used). -/
inductive GroundRoute (edges : E → ConductanceEdge V w) : V → V → ℕ → Prop
  | here (v : V) : GroundRoute edges v v 0
  | next {a b c : V} {n : ℕ} : GroundRoute edges a b n → WordAdjacent edges b c →
      GroundRoute edges a c (n + 1)

/-- A single edge voltage drop at conductance at least one is bounded by the energy norm. -/
theorem voltageDrop_le (edges : E → ConductanceEdge V w) (x : V → ℝ) {u v : V}
    (h : WordAdjacent edges u v) : |x u - x v| ≤ Real.sqrt (edgeEnergy edges x) := by
  classical
  obtain ⟨i, hw, hEnds⟩ := h
  have hs := single_le_sum (f := fun i => (edges i).weight *
    (x (edges i).source - x (edges i).target) ^ 2)
    (fun j _ => mul_nonneg (edges j).weight_nonneg (sq_nonneg _)) (mem_univ i)
  have hLower := mul_le_mul_of_nonneg_right hw (sq_nonneg (x (edges i).source - x (edges i).target))
  rw [one_mul] at hLower
  have hBound : (x u - x v) ^ 2 ≤ edgeEnergy edges x := by
    rcases hEnds with ⟨hs', ht'⟩ | ⟨hs', ht'⟩
    · simpa only [edgeEnergy, hs', ht'] using hLower.trans hs
    · have hn : (x v - x u) ^ 2 = (x u - x v) ^ 2 := by ring
      simpa only [edgeEnergy, hs', ht', hn] using hLower.trans hs
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  simpa only [sq_abs, Real.sq_sqrt (edgeEnergy_nonneg edges x)] using hBound

/-- The absolute voltage drop along an entire route is bounded by its actual length. -/
theorem GroundRoute.voltage_le {edges : E → ConductanceEdge V w} {u v : V} {n : ℕ}
    (route : GroundRoute edges u v n) (x : V → ℝ) :
    |x u - x v| ≤ (n : ℝ) * Real.sqrt (edgeEnergy edges x) := by
  induction route with
  | here => simp
  | @next b c l _ adjacent ih =>
    have hStep := voltageDrop_le edges x adjacent
    calc
      |x u - x c| = |(x u - x b) + (x b - x c)| := by ring_nf
      _ ≤ |x u - x b| + |x b - x c| := abs_add_le _ _
      _ ≤ ((l + 1 : ℕ) : ℝ) * Real.sqrt (edgeEnergy edges x) := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact add_le_add ih hStep

/-- Routes of length at most `L` certify an explicit polynomial lower bound on the
grounded quadratic form. The proof applies to the finite-word input itself. -/
theorem grounded_energy_coercive [Fintype V] (edges : E → ConductanceEdge V w) (ground : V) (L : ℕ)
    (hRoutes : ∀ v, ∃ n ≤ L, GroundRoute edges ground v n) (x : V → ℝ) (hx : x ground = 0) :
    ∑ v, x v ^ 2 ≤ (Fintype.card V : ℝ) * (L : ℝ) ^ 2 * edgeEnergy edges x := by
  have hv (v : V) : x v ^ 2 ≤ (L : ℝ) ^ 2 * edgeEnergy edges x := by
    obtain ⟨n, hn, route⟩ := hRoutes v
    have h := route.voltage_le x
    rw [hx, zero_sub, abs_neg] at h
    have hcast : (n : ℝ) ≤ (L : ℝ) := by exact_mod_cast hn
    have he := h.trans (mul_le_mul_of_nonneg_right hcast (Real.sqrt_nonneg _))
    have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
    simpa only [sq_abs, mul_pow, Real.sq_sqrt (edgeEnergy_nonneg edges x)] using hs
  calc
    _ ≤ ∑ _ : V, (L : ℝ) ^ 2 * edgeEnergy edges x := sum_le_sum fun v _ => hv v
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]

/-- Embed the voltages in edge space with the square-root conductance factors. -/
noncomputable def edgeEmbedding (edges : E → ConductanceEdge V w) (x : V → ℝ) :
    EuclideanSpace ℝ E :=
  WithLp.toLp 2 fun i => Real.sqrt (edges i).weight *
    (x (edges i).source - x (edges i).target)

/-- Euclidean energy in edge space agrees exactly with the graph bilinear form. -/
theorem edgeEmbedding_dist_sq (edges : E → ConductanceEdge V w) (x y : V → ℝ) :
    ‖edgeEmbedding edges x - edgeEmbedding edges y‖ ^ 2 = edgeEnergy edges (x - y) := by
  rw [EuclideanSpace.norm_sq_eq, edgeEnergy]
  refine sum_congr rfl fun i _ => ?_
  change ‖Real.sqrt (edges i).weight * (x (edges i).source - x (edges i).target) -
    Real.sqrt (edges i).weight * (y (edges i).source - y (edges i).target)‖ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs, ← mul_sub, mul_pow, Real.sq_sqrt (edges i).weight_nonneg]
  change _ = (edges i).weight *
    ((x (edges i).source - y (edges i).source) - (x (edges i).target - y (edges i).target)) ^ 2
  ring

/-- The embedding of grounded Green potentials preserves all pair resistances. Each
right-hand side is a vertex evaluation, on the common grounded subspace. -/
theorem grounded_green_embedding (edges : E → ConductanceEdge V w) (g : V)
    (green : V → V → ℝ) (hGround : ∀ v, green v g = 0)
    (hSolve : ∀ v f, f g = 0 → edgeBilinear edges (green v) f = f v)
    (s t : V) :
    ‖edgeEmbedding edges (green s) - edgeEmbedding edges (green t)‖ ^ 2 =
      (green s s - green t s) - (green s t - green t t) := by
  let f := green s - green t
  have hf : f g = 0 := by simp [f, hGround]
  have hd : edgeEnergy edges f = edgeBilinear edges (green s) f - edgeBilinear edges (green t) f := by
    unfold edgeEnergy edgeBilinear
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [f, Pi.sub_apply]
    ring
  rw [edgeEmbedding_dist_sq]
  change edgeEnergy edges f = _
  rw [hd, hSolve s f hf, hSolve t f hf]
  rfl

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
