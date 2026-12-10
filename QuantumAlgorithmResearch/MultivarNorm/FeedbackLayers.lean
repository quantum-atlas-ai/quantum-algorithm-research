module

public import QuantumAlgorithmResearch.MultivarNorm.FeedbackNode
public import QuantumAlgorithmResearch.MultivarNorm.FeedbackLayersData

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit

/-! # Ordered feedback closes every active layer

Each known-frame feedback word swaps an active frame with its image under the
same unknown unitary. Ordered zero corners make an earlier swap preserve later
images and later swaps preserve earlier active frames. Saved identity banks stay
fixed throughout. The ledger counts the actual emitted oracle instructions.
-/

namespace QuantumAlgorithmResearch.MultivarNorm

open Matrix

variable {H : Type} [Fintype H] [DecidableEq H]

omit [DecidableEq H] in
private theorem feedback_reverse_orthogonality {R S : Type}
    {a : Matrix H R ℂ} {b : Matrix H S ℂ} (hab : aᴴ * b = 0) :
    bᴴ * a = 0 := by
  have h := congrArg Matrix.conjTranspose hab
  simpa using h

private theorem feedback_images_inner {R S : Type} (U : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (a : Matrix H R ℂ) (b : Matrix H S ℂ) :
    (U * a)ᴴ * (U * b) = aᴴ * b := by
  have hUdagU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  calc
    (U * a)ᴴ * (U * b) = aᴴ * (Uᴴ * U) * b := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = aᴴ * b := by rw [hUdagU, Matrix.mul_one]

private theorem feedback_adjoint_fixed {R : Type} (U : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (s : Matrix H R ℂ) (hUs : U * s = s) :
    Uᴴ * s = s := by
  have hUdagU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  calc
    Uᴴ * s = Uᴴ * (U * s) := by rw [hUs]
    _ = (Uᴴ * U) * s := by rw [Matrix.mul_assoc]
    _ = s := by rw [hUdagU, Matrix.one_mul]

private theorem feedbackFrameSwap_fix {R S : Type} [Fintype R]
    (a b : Matrix H R ℂ) (x : Matrix H S ℂ)
    (hax : aᴴ * x = 0) (hbx : bᴴ * x = 0) :
    feedbackFrameSwap a b * x = x := by
  simp [feedbackFrameSwap, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc, hax, hbx]

omit [DecidableEq H] in
private theorem orderedFeedbackPorts_tail {U : Matrix H H ℂ}
    {p : FeedbackPort H} {ps : List (FeedbackPort H)}
    (hps : OrderedFeedbackPorts U (p :: ps)) : OrderedFeedbackPorts U ps := by
  exact ⟨fun q hq => hps.1 q (List.mem_cons_of_mem p hq),
    (List.pairwise_cons.mp hps.2).2⟩

/-- The layer word fixes any frame orthogonal to every swapped pair. -/
private theorem feedbackLayersWord_fix {S : Type} (U : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (ps : List (FeedbackPort H))
    (hps : OrderedFeedbackPorts U ps) (x : Matrix H S ℂ)
    (hfix : ∀ p ∈ ps, p.activeᴴ * x = 0 ∧ (U * p.active)ᴴ * x = 0) :
    evaluate U (feedbackLayersWord ps) * x = x := by
  revert hps hfix
  induction ps with
  | nil =>
      intro _hps _hfix
      simp [feedbackLayersWord, evaluate]
  | cons p ps ih =>
      intro hps hfix
      have hp := hps.1 p (List.mem_cons_self)
      have hn := feedback_node U p.active p.saved hU hp.1 hp.2.1
        hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
      have hx := hfix p (List.mem_cons_self)
      rw [feedbackLayersWord, evaluate_append, hn.2.1, Matrix.mul_assoc,
        feedbackFrameSwap_fix p.active (U * p.active) x hx.1 hx.2]
      exact ih (orderedFeedbackPorts_tail hps)
        (fun q hq => hfix q (List.mem_cons_of_mem p hq))

private theorem feedbackLayersWord_ledger (U : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (ps : List (FeedbackPort H))
    (hps : OrderedFeedbackPorts U ps) :
    WellFormedAdjointCircuit (feedbackLayersWord ps) ∧
    adjointQueryCount (feedbackLayersWord ps) = 2 * ps.length ∧
    adjointGateCount (feedbackLayersWord ps) = 3 * ps.length := by
  revert hps
  induction ps with
  | nil =>
      intro _hps
      simp [feedbackLayersWord, adjointQueryCount, adjointGateCount]
  | cons p ps ih =>
      intro hps
      have hp := hps.1 p (List.mem_cons_self)
      have hn := feedback_node U p.active p.saved hU hp.1 hp.2.1
        hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
      have ht := ih (orderedFeedbackPorts_tail hps)
      have hw : WellFormedAdjointCircuit (feedbackStepWord p.active p.saved) := by
        simp [feedbackStepWord, hn.1]
      refine ⟨?_, ?_, ?_⟩
      · rw [feedbackLayersWord]
        exact ht.1.append hw
      · calc
          adjointQueryCount (feedbackLayersWord (p :: ps)) =
              adjointQueryCount (feedbackLayersWord ps) + 2 := by
            rw [feedbackLayersWord, adjointQueryCount_append, hn.2.2.1]
          _ = 2 * (p :: ps).length := by rw [ht.2.1]; simp [Nat.mul_add]
      · calc
          adjointGateCount (feedbackLayersWord (p :: ps)) =
              adjointGateCount (feedbackLayersWord ps) + 3 := by
            rw [feedbackLayersWord, adjointGateCount_append, hn.2.2.2]
          _ = 3 * (p :: ps).length := by rw [ht.2.2]; simp [Nat.mul_add]

private theorem feedbackCircuit_evaluate (U : Matrix H H ℂ)
    (ps : List (FeedbackPort H)) :
    evaluate U (feedbackCircuit ps) = evaluate U (feedbackLayersWord ps) * U := by
  simp only [feedbackCircuit, evaluate_append, evaluate, instructionMatrix, Matrix.mul_one]

/-- Closing layers in list order fixes every original active and saved frame. -/
private theorem feedbackCircuit_fix (U : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (ps : List (FeedbackPort H))
    (hps : OrderedFeedbackPorts U ps) :
    ∀ p ∈ ps, evaluate U (feedbackCircuit ps) * p.active = p.active ∧
      evaluate U (feedbackCircuit ps) * p.saved = p.saved := by
  revert hps
  induction ps with
  | nil =>
      intro _hps p hp
      simp at hp
  | cons p ps ih =>
      intro hps
      have ht := orderedFeedbackPorts_tail hps
      have hi := ih ht
      have hp := hps.1 p (List.mem_cons_self)
      have hn := feedback_node U p.active p.saved hU hp.1 hp.2.1
        hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
      have hrel := (List.pairwise_cons.mp hps.2).1
      have he : evaluate U (feedbackCircuit (p :: ps)) =
          evaluate U (feedbackLayersWord ps) *
            feedbackFrameSwap p.active (U * p.active) * U := by
        simp only [feedbackCircuit, feedbackLayersWord, evaluate_append, hn.2.1,
          evaluate, instructionMatrix, Matrix.mul_one]
      have hUdsp := feedback_adjoint_fixed U hU p.saved hp.2.2.2.1
      intro q hq
      rcases List.mem_cons.mp hq with heq | hq
      · subst q
        have hUa : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (U * p.active) := by
          change (U * p.active)ᴴ * (U * p.active) = 1
          rw [feedback_images_inner U hU p.active p.active]
          exact hp.1
        have haUa : p.activeᴴ * (U * p.active) = 0 := by
          simpa only [Matrix.mul_assoc] using hp.2.2.2.2
        have hfixa : evaluate U (feedbackLayersWord ps) * p.active = p.active := by
          apply feedbackLayersWord_fix U hU ps ht p.active
          intro q hq
          have hpq := hrel q hq
          refine ⟨feedback_reverse_orthogonality hpq.1, ?_⟩
          apply feedback_reverse_orthogonality
          simpa only [Matrix.mul_assoc] using hpq.2.2.2.2
        have hfixs : evaluate U (feedbackLayersWord ps) * p.saved = p.saved := by
          apply feedbackLayersWord_fix U hU ps ht p.saved
          intro q hq
          have hqs : q.activeᴴ * p.saved = 0 :=
            feedback_reverse_orthogonality (hrel q hq).2.2.2.1
          refine ⟨hqs, ?_⟩
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, hUdsp]
          exact hqs
        have hUas : (U * p.active)ᴴ * p.saved = 0 := by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, hUdsp]
          exact hp.2.2.1
        have hswaps := feedbackFrameSwap_fix p.active (U * p.active)
          p.saved hp.2.2.1 hUas
        constructor
        · calc
            evaluate U (feedbackCircuit (p :: ps)) * p.active =
                evaluate U (feedbackLayersWord ps) *
                  (feedbackFrameSwap p.active (U * p.active) * (U * p.active)) := by
              rw [he]
              simp only [Matrix.mul_assoc]
            _ = evaluate U (feedbackLayersWord ps) * p.active := by
              rw [feedbackFrameSwap_mul_right p.active (U * p.active) hp.1 hUa haUa]
            _ = p.active := hfixa
        · calc
            evaluate U (feedbackCircuit (p :: ps)) * p.saved =
                evaluate U (feedbackLayersWord ps) * p.saved := by
              rw [he]
              simp only [Matrix.mul_assoc, hp.2.2.2.1, hswaps]
            _ = p.saved := hfixs
      · have hqgeom := ht.1 q hq
        have hpq := hrel q hq
        have haUq : p.activeᴴ * (U * q.active) = 0 := by
          simpa only [Matrix.mul_assoc] using hpq.2.2.2.2
        have hUaUq : (U * p.active)ᴴ * (U * q.active) = 0 := by
          rw [feedback_images_inner U hU p.active q.active]
          exact hpq.1
        have hfixUq := feedbackFrameSwap_fix p.active (U * p.active)
          (U * q.active) haUq hUaUq
        have hUdsq := feedback_adjoint_fixed U hU q.saved hqgeom.2.2.2.1
        have hUasq : (U * p.active)ᴴ * q.saved = 0 := by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, hUdsq]
          exact hpq.2.2.1
        have hfixsq := feedbackFrameSwap_fix p.active (U * p.active)
          q.saved hpq.2.2.1 hUasq
        constructor
        · calc
            evaluate U (feedbackCircuit (p :: ps)) * q.active =
                evaluate U (feedbackCircuit ps) * q.active := by
              rw [he, feedbackCircuit_evaluate]
              simp only [Matrix.mul_assoc, hfixUq]
            _ = q.active := (hi q hq).1
        · calc
            evaluate U (feedbackCircuit (p :: ps)) * q.saved =
                evaluate U (feedbackLayersWord ps) * q.saved := by
              rw [he]
              simp only [Matrix.mul_assoc, hqgeom.2.2.2.1, hfixsq]
            _ = evaluate U (feedbackCircuit ps) * q.saved := by
              rw [feedbackCircuit_evaluate]
              simp only [Matrix.mul_assoc, hqgeom.2.2.2.1]
            _ = q.saved := (hi q hq).2

/-- An ordered feedback circuit is gatewise legal, uses exactly two queries and
three known-frame gates per layer plus the initial query, and fixes every port. -/
theorem feedback_layers (U : Matrix H H ℂ) (ps : List (FeedbackPort H))
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hps : OrderedFeedbackPorts U ps) :
    WellFormedAdjointCircuit (feedbackCircuit ps) ∧
    adjointQueryCount (feedbackCircuit ps) = 2 * ps.length + 1 ∧
    adjointGateCount (feedbackCircuit ps) = 3 * ps.length ∧
    (∀ p ∈ ps, evaluate U (feedbackCircuit ps) * p.active = p.active ∧
      evaluate U (feedbackCircuit ps) * p.saved = p.saved) := by
  have hl := feedbackLayersWord_ledger U hU ps hps
  refine ⟨?_, ?_, ?_, feedbackCircuit_fix U hU ps hps⟩
  · simpa only [feedbackCircuit, Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.append_iff,
      Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.forward_cons_iff, Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.nil,
      and_true] using hl.1
  · simp only [feedbackCircuit, adjointQueryCount_append, adjointQueryCount,
      hl.2.1, Nat.zero_add]
  · simp only [feedbackCircuit, adjointGateCount_append, adjointGateCount,
      hl.2.2, Nat.add_zero]

end QuantumAlgorithmResearch.MultivarNorm
