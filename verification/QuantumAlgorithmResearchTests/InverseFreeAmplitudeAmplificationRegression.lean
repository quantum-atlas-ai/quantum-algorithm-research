module

public import QuantumAlgorithmResearch.InverseFreeAmplitudeAmplification.Feedback
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum

/-! Independent type bindings for G31, revision 230da7826a50bd7f6a44ea956b287a8e1e96bdd2f7e220857ca64d5a414fcd07. -/

set_option autoImplicit false
set_option warningAsError true

namespace G31Consumer

public section

open QuantumAlgorithmResearch.InverseFreeAmplitudeAmplification

/-- G31 with literal quantifiers, exact first column, and trace distance on the success bit. -/
theorem lower {d : ℕ} (W E : Type) [Fintype W] [Fintype E]
    (x0 : Fin d) (a : ℝ) (ha : 0 < a) (hsmall : a ^ 2 ≤ 1 / 8)
    (hd : ⌊(1 : ℝ) / a ^ 2⌋₊ ≤ d) (D : Circuit (Fin d) W E)
    (hD : ∀ (U : Gate (Fin d × Bool) (Fin d × Bool)) (g b : Fin d → ℂ),
      (mass g = 1 ∧ mass b = 1 ∧
        (∀ x f, U.map (ket (x0, false)) (x, f) =
          if f then (Real.sqrt (1 - a ^ 2) : ℂ) * b x else (a : ℂ) * g x)) →
      (2 / 3 : ℝ) ≤ success (D.eval U) ∧
        Matrix.traceNorm (conditional (D.eval U) - projector g) / 2 ≤ (1 / 100 : ℝ)) :
    (33 / 100 : ℝ) / a ^ 2 ≤ (D.slots.length : ℝ) :=
  g31 x0 a ha hsmall hd D hD

/-- The finite G31 constant rules out budgets below 65 at amplitude 1/10 and dimension 100. -/
theorem oneTenth (W E : Type) [Fintype W] [Fintype E]
    (D : Circuit (Fin 100) W E) (h : Guarantees D 0 (1 / 10) (2 / 3) (1 / 100)) :
    65 ≤ D.slots.length := by
  have he : dimensionThreshold (1 / 10) = 100 := by
    have hh : (1 : ℝ) / (1 / 10 : ℝ) ^ 2 = ((100 : ℕ) : ℝ) := by norm_num
    rw [dimensionThreshold, hh, Nat.floor_natCast]
  have hb := g31_finite 0 (1 / 10) (by norm_num) (by norm_num) (by rw [he]) D h
  rw [he] at hb
  norm_num at hb
  have hl : (65 : ℝ) ≤ D.slots.length := by linarith
  exact_mod_cast hl

/-- The upper bound binds to a single ordinary-query budget and the exact successful block. -/
theorem upper {d : ℕ} (x0 : Fin d) (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    (⌈(2 : ℝ) / a ^ 2⌉₊ : ℕ) ≤ (3 : ℝ) / a ^ 2 ∧
      ∀ (U : Gate (Fin d × Bool) (Fin d × Bool)) (g b : Fin d → ℂ),
        Promised U x0 a g b →
        ∃ s : ℝ, (2 / 3 : ℝ) ≤ s ∧
          repeatBlock U x0 ⌈(2 : ℝ) / a ^ 2⌉₊ = s • projector g :=
  g31_upper x0 a ha ha1

/-- The adaptive bound uses the measured program's own successful block and path budget. -/
theorem feedbackLower {d : ℕ} (W E : Type) [Fintype W] [Fintype E]
    (P : Feedback (Fin d) W E) (x0 : Fin d) (v : Work (Fin d) W → ℂ) (hv : mass v = 1)
    (a : ℝ) (ha : 0 < a) (hsmall : a ^ 2 ≤ 1 / 8)
    (hd : ⌊(1 : ℝ) / a ^ 2⌋₊ ≤ d)
    (hP : ∀ (U : Gate (Fin d × Bool) (Fin d × Bool)) (g b : Fin d → ℂ),
      (mass g = 1 ∧ mass b = 1 ∧
        (∀ x f, U.map (ket (x0, false)) (x, f) =
          if f then (Real.sqrt (1 - a ^ 2) : ℂ) * b x else (a : ℂ) * g x)) →
        (2 / 3 : ℝ) ≤ (P.block U v).trace.re ∧
        Matrix.traceNorm (((P.block U v).trace.re)⁻¹ • P.block U v - projector g) / 2 ≤
          (1 / 100 : ℝ)) :
    (33 / 100 : ℝ) / a ^ 2 ≤ (P.queryDepth : ℝ) :=
  P.g31_feedback x0 v hv a ha hsmall hd hP

/-- Two measurements with heterogeneous branches charge two slots, even though there are
zero-query and one-query leaves. This checks every entry of the unnormalized output block. -/
theorem twoMeasurements {X W E : Type} [Fintype X] [Fintype W] [Fintype E]
    (x : X) (v : Work X W → ℂ) (hv : mass v = 1)
    (K L : Fin 2 → (Work X W → ℂ) →ₗ[ℂ] (Work X W → ℂ))
    (hK : ∀ v, ∑ i, mass (K i v) = mass v) (hL : ∀ v, ∑ i, mass (L i v) = mass v)
    (F G H : Gate (Work X W) (Output X E)) :
    ∃ (M R : Type) (_ : Fintype M) (_ : Fintype R) (C : Circuit X M R),
      C.slots.length = 2 ∧ ∀ (U : Gate (X × Bool) (X × Bool)) i j,
        (∑ r, C.eval U (i, (true, r)) * star (C.eval U (j, (true, r)))) =
        (∑ e, F.map (K 0 v) (i, (true, e)) * star (F.map (K 0 v) (j, (true, e)))) +
          (∑ e, G.map (L 0 ((controlled U).map (K 1 v))) (i, (true, e)) *
            star (G.map (L 0 ((controlled U).map (K 1 v))) (j, (true, e)))) +
          (∑ e, H.map ((controlled U).map (L 1 ((controlled U).map (K 1 v)))) (i, (true, e)) *
            star (H.map ((controlled U).map (L 1 ((controlled U).map (K 1 v)))) (j, (true, e)))) := by
  let next : Feedback X W E :=
    .measure 2 L hL fun i => if i = 0 then .halt G else .query (.halt H)
  let P : Feedback X W E :=
    .measure 2 K hK fun i => if i = 0 then .halt F else .query next
  obtain ⟨M, R, _, _, C, hcost, heq⟩ := P.exists_circuit x v hv
  have hdepth : P.queryDepth = 2 := by
    simp [P, next, Feedback.queryDepth, Finset.univ_fin2]
  refine ⟨M, R, inferInstance, inferInstance, C, hcost.trans hdepth, fun U i j => ?_⟩
  have h := congrFun (congrFun (heq U) i) j
  simpa [P, next, Feedback.block, Fin.sum_univ_two, successBlock, add_assoc] using h

#print axioms Gate.bijective
#print axioms singleMark_promised
#print axioms parseval
#print axioms recordRun_noHit
#print axioms finiteFamilyOverlapBound
#print axioms exactAmplitudeLower
#print axioms g31
#print axioms g31_obstruction
#print axioms g31_upper
#print axioms Gate.exists_transport
#print axioms Feedback.exists_circuit
#print axioms Feedback.g31_feedback
#print axioms G31Consumer.lower
#print axioms G31Consumer.oneTenth
#print axioms G31Consumer.upper
#print axioms G31Consumer.feedbackLower
#print axioms G31Consumer.twoMeasurements

end
end G31Consumer
