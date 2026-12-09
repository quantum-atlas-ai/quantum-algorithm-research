import QuantumAlgorithmResearch.QuasistaticQSP.Optimal
import Lean.Util.CollectAxioms

/-! # Strict consumer for first-order operator-robust QSP -/

set_option autoImplicit false
set_option warningAsError true

open scoped Matrix.Norms.L2Operator
open QuasistaticQSP

namespace QuasistaticQSPConsumer

/-- A hardware implementation preserves the entire nominal matrix and cancels its derivative. -/
def HardwareImplements (w : Word) (a : ℝ) (tail : List ℝ) : Prop :=
  ∀ x ∈ Set.Icc (-1 : ℝ) 1,
    w.hardwareEval (Real.arccos x) 0 = (nominalWord a tail).eval (Real.arccos x) 0 ∧
    HasDerivAt (w.hardwareEval (Real.arccos x)) 0 0

/-- Relate the independently stated physical contract to the proven word semantics. -/
theorem hardware_implements_iff (w : Word) (a : ℝ) (tail : List ℝ) :
    HardwareImplements w a tail ↔ Implements w (nominalWord a tail) := by
  unfold HardwareImplements Implements
  simp only [show ∀ θ, w.hardwareEval θ = w.eval θ from
    fun θ => funext (w.hardware_correct θ)]

/-- Exercise the exact single-block error on the physical signal interval. -/
theorem single_block_operator_error (a b x e : ℝ) :
    ‖block a b (Real.arccos x) e - phase a * query x * phase b‖ =
      2 * |Real.sin (2 * Real.arccos x)| * Real.sin e ^ 2 := by
  exact block_error a b (Real.arccos x) e

/-- Consume the compiler with arbitrary angles, physical pulse counts, and a matrix derivative. -/
theorem arbitrary_odd_query_compiler (a : ℝ) (as : List ℝ) (h : as.length % 2 = 1) :
    ∃ w : Word, w.queries = 2 * as.length + 1 ∧ w.pulses = 2 * as.length + 2 ∧
      w.xGates = 2 * as.length + 2 ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        w.hardwareEval (Real.arccos x) 0 = (nominalWord a as).eval (Real.arccos x) 0 ∧
        HasDerivAt (w.hardwareEval (Real.arccos x)) 0 0 ∧
        ∀ e : ℝ, ‖w.hardwareEval (Real.arccos x) e -
          (nominalWord a as).eval (Real.arccos x) 0‖ ≤
          min 2 ((as.length + 1 : ℕ) * |Real.sin (2 * Real.arccos x)| * Real.sin e ^ 2) :=
  reconstruct a as h

/-- A compiled phase word must satisfy the two signal point obstruction. -/
theorem physical_word_query_mod_four (w : Word)
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (w.hardwareEval (Real.arccos x)) 0 0) :
    w.queries % 4 = 3 := by
  apply physical_query_congruence w
  intro x hx
  simpa only [show w.hardwareEval (Real.arccos x) = w.eval (Real.arccos x) from
    funext (w.hardware_correct (Real.arccos x))] using h x hx

/-- Consume the one-query target optimum with explicit nominal and derivative obligations. -/
theorem one_query_needs_and_admits_three (a b : ℝ) :
    (∃ w : Word, w.queries = 3 ∧ HardwareImplements w a [b]) ∧
    (∀ w : Word, HardwareImplements w a [b] → 3 ≤ w.queries) := by
  simpa only [hardware_implements_iff] using oneQuery_optimal a b

/-- Consume the optimum for a three-query phase table with nonzero interior cosines. -/
theorem three_queries_need_and_admit_seven (a b c d : ℝ)
    (hb : Real.cos b ≠ 0) (hc : Real.cos c ≠ 0) :
    (∃ w : Word, w.queries = 7 ∧ HardwareImplements w a [b, c, d]) ∧
    (∀ w : Word, HardwareImplements w a [b, c, d] → 7 ≤ w.queries) := by
  simp only [hardware_implements_iff]
  apply threeQuery_optimal
  apply (fullDegree_iff_internal_cos _ [⟨b, false⟩, ⟨c, false⟩] ⟨d, false⟩ rfl).2
  intro p hp
  simp at hp
  rcases hp with rfl | rfl
  · exact hb
  · exact hc

/-- Consume the optimum for a five-query phase table with nonzero interior cosines. -/
theorem five_queries_need_and_admit_eleven (a b c d f g : ℝ)
    (hb : Real.cos b ≠ 0) (hc : Real.cos c ≠ 0) (hd : Real.cos d ≠ 0) (hf : Real.cos f ≠ 0) :
    (∃ w : Word, w.queries = 11 ∧ HardwareImplements w a [b, c, d, f, g]) ∧
    (∀ w : Word, HardwareImplements w a [b, c, d, f, g] → 11 ≤ w.queries) := by
  simp only [hardware_implements_iff]
  apply fiveQuery_optimal
  apply (fullDegree_iff_internal_cos _
    [⟨b, false⟩, ⟨c, false⟩, ⟨d, false⟩, ⟨f, false⟩] ⟨g, false⟩ rfl).2
  intro p hp
  simp at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact hb
  · exact hc
  · exact hd
  · exact hf

#print axioms single_block_operator_error
#print axioms arbitrary_odd_query_compiler
#print axioms QuasistaticQSP.compile_quadratic
#print axioms physical_word_query_mod_four
#print axioms one_query_needs_and_admits_three
#print axioms three_queries_need_and_admit_seven
#print axioms five_queries_need_and_admit_eleven
#print axioms QuasistaticQSP.fullDegree_robust_gap
#print axioms QuasistaticQSP.adjacent_zero_collapse
#print axioms hardware_implements_iff

end QuasistaticQSPConsumer

open Lean Elab Command in
run_cmd liftCoreM do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let proofRoot := `QuantumAlgorithmResearch.QuasistaticQSP
  let consumerRoot := `QuasistaticQSPConsumer
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    let source := (env.getModuleIdxFor? name).map fun i => env.header.modules[i.toNat]!.module
    unless source.any (proofRoot.isPrefixOf ·) || consumerRoot.isPrefixOf name do continue
    checked := checked + 1
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "Disallowed axiom {dependency} in {name}"
  if checked == 0 then throwError "No declarations audited"
  logInfo m!"AXIOM_AUDIT_OK declarations={checked}"
