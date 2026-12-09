import QuantumAlgorithmResearch.CouplingCPCharacterization.GibbsEdgeCore
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelStructureKraus
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring

/-!
# The actual five-state heat-bath source and its four physical Kraus operators

Coupling and Kraus data remain the independent frozen definitions. The operator
identity below holds for every complex matrix, including free/blocked cross
blocks. No physical-program/source identification is asserted here.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GibbsEdge

set_option autoImplicit false
set_option maxHeartbeats 4000000

open Matrix

open scoped BigOperators

private theorem sum_five {M : Type*} [AddCommMonoid M] (f : Fin 5 → M) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + f 4))) = _
  ac_rfl

private theorem sum_four {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change f 0 + (f 1 + (f 2 + f 3)) = _
  ac_rfl

/-- The Gibbs law has full support. -/
theorem stationary_pos (x : State) : 0 < stationary x := by
  unfold stationary
  split_ifs <;> norm_num

/-- The five configuration weights sum to one. -/
theorem stationary_sum : (∑ x : State, stationary x) = 1 := by
  rw [sum_five]
  norm_num [stationary, Fin.ext_iff]

/-- Both literal heat-bath matrices are column stochastic. -/
theorem kernel_column_sum (site : Bool) (x : State) :
    (∑ a : State, kernel site a x) = 1 := by
  rw [sum_five]
  cases site <;> fin_cases x <;>
    dsimp [kernel, atSite, swapSite, baseKernel, freeProbability] <;> norm_num

/-- The same Gibbs law is stationary for each selected-site heat bath. -/
theorem kernel_stationary (site : Bool) (a : State) :
    (∑ x : State, kernel site a x * stationary x) = stationary a := by
  rw [sum_five]
  cases site <;> fin_cases a <;>
    dsimp [kernel, atSite, swapSite, baseKernel, freeProbability, stationary] <;> norm_num

private theorem baseCoupling_nonneg (a b x y : State) :
    0 ≤ baseCoupling a b x y := by
  unfold baseCoupling freeCoupling freeProbability
  split_ifs <;> norm_num

private theorem baseCoupling_swap (a b x y : State) :
    baseCoupling a b x y = baseCoupling b a y x := by
  by_cases hx : x < 3 <;> by_cases hy : y < 3 <;>
    simp [baseCoupling, freeCoupling, hx, hy, and_comm, eq_comm]

/-- Exchange symmetry of the actual independently defined source coupling. -/
theorem coupling_swap (site : Bool) (a b x y : State) :
    coupling site a b x y = coupling site b a y x :=
  baseCoupling_swap _ _ _ _

/-- The first marginal is the independently defined conditional heat bath. -/
theorem coupling_left_marginal (site : Bool) (a x y : State) :
    (∑ b : State, coupling site a b x y) = kernel site a x := by
  rw [sum_five]
  cases site <;> fin_cases a <;> fin_cases x <;> fin_cases y <;>
    dsimp [coupling, kernel, atSite, swapSite, baseCoupling, freeCoupling,
      baseKernel, freeProbability] <;> norm_num

/-- The second marginal follows from actual exchange symmetry. -/
theorem coupling_right_marginal (site : Bool) (b x y : State) :
    (∑ a : State, coupling site a b x y) = kernel site b y := by
  calc
    _ = ∑ a : State, coupling site b a y x := by
      apply Finset.sum_congr rfl
      intro a _
      exact coupling_swap site a b x y
    _ = _ := coupling_left_marginal site b y x

/-- Coincident inputs remain coincident under the literal coupling. -/
theorem coupling_diagonal (site : Bool) (a b x : State) :
    coupling site a b x x = if a = b then kernel site a x else 0 := by
  cases site <;> fin_cases a <;> fin_cases b <;> fin_cases x <;>
    dsimp [coupling, kernel, atSite, swapSite, baseCoupling, freeCoupling,
      baseKernel, freeProbability] <;> norm_num

/-- Every classical coupling requirement is verified for each selected site. -/
theorem coupling_legal (site : Bool) : IsLegal site := by
  refine ⟨?_, coupling_left_marginal site, coupling_right_marginal site,
    coupling_diagonal site, coupling_swap site⟩
  intro a b x y
  exact baseCoupling_nonneg _ _ _ _

/-- The unnormalized amplitudes are strictly positive. -/
theorem rootWeight_pos (x : State) : 0 < rootWeight x := by
  unfold rootWeight
  split_ifs <;> positivity

/-- Squared unnormalized amplitudes retain the literal partition function three. -/
theorem rootWeight_sq (x : State) : rootWeight x ^ 2 = 3 * stationary x := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold rootWeight stationary
  split_ifs <;> nlinarith

/-- The normalized square roots agree with the unnormalized source weights. -/
theorem sqrt_stationary (x : State) :
    Real.sqrt (stationary x) = rootWeight x / Real.sqrt 3 := by
  have hx : stationary x = rootWeight x ^ 2 / 3 := by rw [rootWeight_sq]; ring
  rw [hx, Real.sqrt_div (sq_nonneg (rootWeight x)), Real.sqrt_sq_eq_abs,
    abs_of_pos (rootWeight_pos x)]

/-- The common partition normalization cancels in every four-index source ratio. -/
theorem stationary_ratio (x y a b : State) :
    Real.sqrt (stationary x) * Real.sqrt (stationary y) /
        (Real.sqrt (stationary a) * Real.sqrt (stationary b)) =
      rootWeight x * rootWeight y / (rootWeight a * rootWeight b) := by
  rw [sqrt_stationary, sqrt_stationary, sqrt_stationary, sqrt_stationary]
  have h3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have ha := ne_of_gt (rootWeight_pos a)
  have hb := ne_of_gt (rootWeight_pos b)
  field_simp

/-- The original literal sqrt-pi lift equals the normalization-cancelled source
on the entire complex operator space. -/
theorem weightedLift_eq_sourceLift (site : Bool) (A : Operator 5) :
    weightedLift site A = sourceLift site A := by
  ext x y
  simp only [weightedLift, sourceLift, stationary_ratio]

private theorem rootWeight_inv (x : State) :
    (rootWeight x)⁻¹ = if x = 0 then 1 else Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  unfold rootWeight
  split_ifs
  · norm_num
  · apply inv_eq_of_mul_eq_one_left
    nlinarith

private theorem complex_sqrt_two_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private theorem complex_sqrt_two_cube : (Real.sqrt 2 : ℂ) ^ 3 = 2 * (Real.sqrt 2 : ℂ) := by
  rw [pow_succ, complex_sqrt_two_sq]

private theorem complex_sqrt_two_fourth : (Real.sqrt 2 : ℂ) ^ 4 = 4 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, complex_sqrt_two_sq]
  norm_num

private theorem complex_sqrt_three_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

/-- The independent sparse physical Kraus data reproduce the literal source on
EVERY complex matrix, including all cross-context matrix units. -/
theorem source_krausForm (site : Bool) : KrausForm (sourceMap site) (kraus site) := by
  intro A
  ext x y
  change sourceLift site A x y = _
  simp only [sourceLift, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp only [sum_four, sum_five, div_eq_mul_inv, _root_.mul_inv_rev, rootWeight_inv]
  cases site <;> fin_cases x <;> fin_cases y <;>
    dsimp [coupling, atSite, swapSite, baseCoupling, freeCoupling, freeProbability,
      rootWeight, kraus, baseKraus, small, psi, planeOne, planeTwo, minus] <;>
    norm_num <;> ring_nf <;>
    norm_num [map_ofNat, complex_sqrt_two_sq, complex_sqrt_two_cube, complex_sqrt_two_fourth,
      complex_sqrt_three_sq] <;> ring

/-- All four physical coordinates together satisfy exact Kraus completeness. -/
theorem source_krausComplete (site : Bool) : KrausComplete (kraus site) := by
  unfold KrausComplete
  ext a b
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, sum_four, sum_five]
  cases site <;> fin_cases a <;> fin_cases b <;>
    dsimp [kraus, atSite, swapSite, baseKraus, small, psi, planeOne, planeTwo, minus] <;>
    norm_num [Matrix.one_apply] <;> ring_nf <;>
    norm_num [map_ofNat, complex_sqrt_two_sq, complex_sqrt_two_cube, complex_sqrt_two_fourth,
      complex_sqrt_three_sq]

/-- Complete positivity is a conclusion about the actual source map. -/
theorem source_completelyPositive (site : Bool) : CompletelyPositive (sourceMap site) :=
  completelyPositive_of_krausForm (source_krausForm site)

/-- Trace preservation is a conclusion about the actual source map. -/
theorem source_tracePreserving (site : Bool) : TracePreserving (sourceMap site) :=
  tracePreserving_of_krausComplete (source_krausForm site) (source_krausComplete site)

/-- Explicit nonzero mixed-context entries forbid a flag-dephasing substitute. -/
theorem source_cross_context :
    sourceLift false (matrixUnit 0 3) 0 3 = (1 / 2 : ℂ) ∧
    sourceLift false (matrixUnit 0 3) 1 3 = (Real.sqrt 2 : ℂ) / 4 := by
  constructor <;>
    simp only [sourceLift, sum_five, div_eq_mul_inv, _root_.mul_inv_rev, rootWeight_inv] <;>
    dsimp [coupling, atSite, baseCoupling, freeCoupling, freeProbability, rootWeight,
      matrixUnit, Matrix.single] <;>
    norm_num <;> ring_nf <;>
    norm_num [complex_sqrt_two_sq, complex_sqrt_two_cube]
  ring

/-- Full frozen source endpoint, with no research-contract import. -/
theorem source_endpoint :
    (∀ x : State, 0 < stationary x) ∧
    (∑ x : State, stationary x) = 1 ∧
    (∀ site : Bool,
      (∀ x : State, ∑ a : State, kernel site a x = 1) ∧
      (∀ a : State, ∑ x : State, kernel site a x * stationary x = stationary a) ∧
      IsLegal site) ∧
    (∀ (site : Bool) (A : Operator 5), weightedLift site A = sourceLift site A) ∧
    (∀ site : Bool,
      KrausForm (sourceMap site) (kraus site) ∧
      KrausComplete (kraus site) ∧
      CompletelyPositive (sourceMap site) ∧ TracePreserving (sourceMap site)) ∧
    (sourceLift false (matrixUnit 0 3) 0 3 = (1 / 2 : ℂ) ∧
      sourceLift false (matrixUnit 0 3) 1 3 = (Real.sqrt 2 : ℂ) / 4) := by
  exact ⟨stationary_pos, stationary_sum,
    fun site => ⟨kernel_column_sum site, kernel_stationary site, coupling_legal site⟩,
    weightedLift_eq_sourceLift,
    fun site => ⟨source_krausForm site, source_krausComplete site,
      source_completelyPositive site, source_tracePreserving site⟩,
    source_cross_context⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.GibbsEdge
