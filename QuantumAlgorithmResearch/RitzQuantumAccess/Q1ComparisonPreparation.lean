import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComparisonCorner
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.BlockEncoding.LinearCombination
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

/-!
# Uniform preparation by the actual sample-wire Hadamard program

Every threshold, work and dummy wire retains its original value. Complete
support and input injectivity identify the exact uniform sum over sample
registers, including the empty register; no preparation oracle is assumed.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
open scoped BigOperators

private theorem q1_u_membership (b : ℕ) (w : Fin (Q1ComparisonWires b)) :
    w ∈ (List.finRange b).map (q1ComparisonUWire b) ↔ b ≤ w.val ∧ w.val < 2*b := by
  constructor
  · intro hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    dsimp [q1ComparisonUWire]
    have := i.isLt
    omega
  · rintro ⟨hlo,hhi⟩
    refine List.mem_map.mpr ⟨⟨w.val-b, by omega⟩, by simp, ?_⟩
    apply Fin.ext
    dsimp [q1ComparisonUWire]
    omega

private theorem q1_input_off_u (b : ℕ) (m u : Reg b)
    (w : Fin (Q1ComparisonWires b))
    (hw : w ∉ (List.finRange b).map (q1ComparisonUWire b)) :
    q1ComparisonInput b m u false w = q1ComparisonInput b m (ZeroStr b) false w := by
  have hn : ¬ (b ≤ w.val ∧ w.val < 2*b) := by
    intro h
    exact hw ((q1_u_membership b w).mpr h)
  by_cases h₀ : w.val < b
  · simp [q1ComparisonInput, h₀]
  · have h₁ : ¬ w.val < 2*b := by omega
    simp [q1ComparisonInput, h₀, h₁]

private theorem q1_support_input (b : ℕ) (m : Reg b)
    (x : Reg (Q1ComparisonWires b))
    (hx : ∀ w : Fin (Q1ComparisonWires b),
      w ∉ (List.finRange b).map (q1ComparisonUWire b) →
      x w = q1ComparisonInput b m (ZeroStr b) false w) :
    x = q1ComparisonInput b m (fun i => x (q1ComparisonUWire b i)) false := by
  funext w
  by_cases hw : w ∈ (List.finRange b).map (q1ComparisonUWire b)
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    simp
  · rw [hx w hw]
    exact (q1_input_off_u b m _ w hw).symm

private theorem q1_input_sample_eq_iff (b : ℕ) (m : Reg b) (u v : Reg b) :
    q1ComparisonInput b m u false = q1ComparisonInput b m v false ↔ u = v := by
  constructor
  · intro h
    funext i
    have hi := congrFun h (q1ComparisonUWire b i)
    simpa using hi
  · rintro rfl
    rfl

/-- The real physical u-wire Hadamards prepare the full uniform sample register,
with all threshold/work/dummy wires untouched, including width zero. -/
theorem q1_comparison_hadamard_prepare (b : ℕ) (m : Reg b) :
    Run (1 : Matrix (Reg (Q1ComparisonWires b)) (Reg (Q1ComparisonWires b)) ℂ)
      (reflectionCompile (q1ComparisonHadamardSteps b))
      (Qatlib.Foundations.PureStateMath.Ket (q1ComparisonInput b m (ZeroStr b) false)) =
      ((Real.sqrt 2 : ℂ)⁻¹)^b •
        ∑ u : Reg b, Qatlib.Foundations.PureStateMath.Ket (q1ComparisonInput b m u false) := by
  classical
  rw [run_reflectionCompile]
  funext x
  change (reflectionProgramMatrix (q1ComparisonHadamardSteps b) *ᵥ
    Qatlib.Foundations.PureStateMath.Ket (q1ComparisonInput b m (ZeroStr b) false)) x = _
  rw [mulVec_ket_apply, q1_comparison_hadamard_matrix]
  have hprod : (((List.finRange b).map (q1ComparisonUWire b)).map
      fun w => Hadamard (x w) (q1ComparisonInput b m (ZeroStr b) false w)).prod =
      ((Real.sqrt 2 : ℂ)⁻¹)^b := by
    simp [List.map_map, Function.comp_def, Hadamard, ZeroStr]
  rw [hprod]
  by_cases hx : ∀ w : Fin (Q1ComparisonWires b),
      w ∉ (List.finRange b).map (q1ComparisonUWire b) →
      x w = q1ComparisonInput b m (ZeroStr b) false w
  · rw [if_pos hx]
    obtain h := q1_support_input b m x hx
    let u : Reg b := fun i => x (q1ComparisonUWire b i)
    have hxu : x = q1ComparisonInput b m u false := h
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Qatlib.Foundations.PureStateMath.Ket]
    rw [hxu]
    simp [q1_input_sample_eq_iff]
  · rw [if_neg hx]
    have hn (u : Reg b) : x ≠ q1ComparisonInput b m u false := by
      intro hxu
      apply hx
      intro w hw
      rw [hxu]
      exact q1_input_off_u b m u w hw
    simp [Pi.smul_apply, Finset.sum_apply, Qatlib.Foundations.PureStateMath.Ket, hn]


end QuantumAlgorithmResearch.RitzQuantumAccess
