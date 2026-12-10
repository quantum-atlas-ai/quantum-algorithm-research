import QuantumAlgorithmResearch.MultivarNorm.WindowObstruction
import QuantumAlgorithmResearch.MultivarNorm.TriangularBoundary
import QuantumAlgorithmResearch.MultivarNorm.FeedbackNode
import QuantumAlgorithmResearch.MultivarNorm.FeedbackLayers
import QuantumAlgorithmResearch.MultivarNorm.FeedbackClosure
import QuantumAlgorithmResearch.MultivarNorm.TriangularPostselection
import Qatlib.Concepts.MatrixAccess.MatrixBackend.BlockHelpers.TriangularPolynomialContraction
import QuantumAlgorithmResearch.MultivarNorm.FeedbackMacro
import QuantumAlgorithmResearch.MultivarNorm.FeedbackPathConsumers
import QuantumAlgorithmResearch.MultivarNorm.TailGrades
import QuantumAlgorithmResearch.MultivarNorm.TailGradeFrames
import QuantumAlgorithmResearch.MultivarNorm.OneQueryConstructed
import QuantumAlgorithmResearch.MultivarNorm.ResponsePorts
import Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra.NCResponse
import QuantumAlgorithmResearch.MultivarNorm.SupportedResponse
import QuantumAlgorithmResearch.MultivarNorm.ReachableFeedback
import QuantumAlgorithmResearch.MultivarNorm.PolynomialFeedbackWord
import QuantumAlgorithmResearch.MultivarNorm.PolynomialPostselection
import Qatlib.Papers.PolyTransform26.ResidualCert.Basic
import QuantumAlgorithmResearch.MultivarNorm.ColumnDuality
import QuantumAlgorithmResearch.MultivarNorm.MatrixNormalizationError
import Qatlib.Concepts.QueryComplexity.NormObstruction.Lemma33FactorizationToAlgorithmQuan
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra.NCResponseData
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QueryComplexity.NormObstruction
open Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Papers.PolyTransform26.ResidualCert
open Qatlib.Concepts.BlockEncoding.Postselection

/-! Strict full-contract bindings and real consumers for the research helpers.
The full general-joint synthesis endpoint is deliberately not asserted here. -/
namespace Tests.MultivarNorm
open QuantumAlgorithmResearch.MultivarNorm Matrix

example : ∀ (n : ℕ) (v : ℕ → ℝ), v n = 0 →
  windowEnergy n v = 2 * (windowNormSq n v - windowCorrelation n v) := by
  intro n v hz
  exact window_energy_identity n v hz

example : ∀ (n : ℕ) (v : ℕ → ℝ), 0 < n → v n = 0 →
  windowNormSq n v = 1 →
  1 ≤ 2 * (n : ℝ) ^ 2 * (1 - windowCorrelation n v) := by
  intro n v hn hz hu
  exact window_gap n v hn hz hu

example : ∀ (n : ℕ) (v : ℕ → ℝ) (τ : ℝ), 0 < n → v n = 0 →
  windowNormSq n v = 1 → 1 - windowCorrelation n v ≤ τ →
  1 ≤ 2 * (n : ℝ) ^ 2 * τ := by
  intro n v τ hn hz hu ht
  exact window_margin_length n v τ hn hz hu ht

example : ∀ (H : Type) [Fintype H] [DecidableEq H]
    (U : Matrix H H ℂ) (cs : List (AdjointStep H)),
  evaluate U (columnDualCircuit cs) = (evaluate Uᴴ cs)ᴴ ∧
  adjointQueryCount (columnDualCircuit cs) = adjointQueryCount cs ∧
  adjointGateCount (columnDualCircuit cs) = adjointGateCount cs ∧
  (ForwardOnly cs → ForwardOnly (columnDualCircuit cs)) ∧
  (WellFormedAdjointCircuit cs → WellFormedAdjointCircuit (columnDualCircuit cs)) := by
  intro H _ _ U cs
  exact column_duality U cs

example : ∀ (H I O : Type) [Fintype H] [Fintype I] [Fintype O]
    [DecidableEq H] [DecidableEq I] [DecidableEq O]
    (U : Matrix H H ℂ) (cs : List (AdjointStep H))
    (A : Matrix O I ℂ) (L : Matrix H O ℂ) (R : Matrix H I ℂ),
  ProjectedUnitaryEncoding A (evaluate Uᴴ cs) L R →
  ProjectedUnitaryEncoding Aᴴ (evaluate U (columnDualCircuit cs)) R L := by
  intro H I O _ _ _ _ _ _ U cs A L R h
  exact column_duality_encoding U cs A L R h

example : ∀ (a δ : ℝ), 1 ≤ a → 0 ≤ δ → a ≤ 1 + δ →
  0 ≤ normalizationDefect a ∧ normalizationDefect a ≤ δ / (1 + δ) := by
  intro a δ ha hd hau
  exact normalization_defect_bound a δ ha hd hau

example : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x z : E) (a δ ε : ℝ), 1 ≤ a → 0 ≤ δ → a ≤ 1 + δ →
    ‖x‖ ≤ 1 → ‖z - a⁻¹ • x‖ ≤ ε →
    ‖z - x‖ ≤ ε + δ / (1 + δ) := by
  intro E _ _ x z a δ ε ha hd hau hx hz
  exact normalized_target_error E x z a δ ε ha hd hau hx hz

open scoped Matrix.Norms.L2Operator

example : ∀ (H I O : Type) [Fintype H] [Fintype I] [Fintype O]
    [DecidableEq H] [DecidableEq I] [DecidableEq O]
    (P : Matrix O I ℂ) (U : Matrix H H ℂ) (L : Matrix H O ℂ) (R : Matrix H I ℂ)
    (B β δ ε : ℝ), 0 < B → ‖P‖ ≤ B → B ≤ β → 0 ≤ δ → β ≤ (1 + δ) * B →
    ‖compress L U R - β⁻¹ • P‖ ≤ ε →
    ‖compress L U R - B⁻¹ • P‖ ≤ ε + δ / (1 + δ) := by
  intro H I O _ _ _ _ _ _ P U L R B β δ ε hB hP hβ hδ hu he
  exact compressed_normalized_target_error P U L R B β δ ε hB hP hβ hδ hu he

example : ∀ (R : Type) [Fintype R] [DecidableEq R]
    (M : Matrix R R ℂ), ‖M‖ ≤ 1 →
    ∃ (U : Matrix (R ⊕ R) (R ⊕ R) ℂ) (S : Matrix R R ℂ),
      U ∈ Matrix.unitaryGroup (R ⊕ R) ℂ ∧
        ∀ x : Qatlib.Foundations.PureStateMath.QState R,
          U *ᵥ (Sum.elim x 0) = Sum.elim (M *ᵥ x) (S *ᵥ x) := by
  intro R _ _ M hM
  exact Qatlib.Concepts.QueryComplexity.NormObstruction.contraction_unitary_dilation M hM

example : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (cs : List (TriStep E)) (s : TriState E),
  triEnergy (triRun triQueryBoundary0 cs s) = triEnergy s →
  triEnergy (triRun triQueryBoundaryHalf cs s) = triEnergy s →
  triRun triQueryZero cs s = triRun triQueryBoundary0 cs s := by
  intro E _ _ cs s h0 hh
  exact triangular_boundary_word_rigidity cs s h0 hh

example : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (cs : List (TriStep E)) (s : TriState E), 0 < triEnergy s →
  triRun triQueryBoundary0 cs s = s → triRun triQueryBoundaryHalf cs s = s →
  triRun triQueryZero cs s ≠ triZeroState E := by
  intro E _ _ cs s hs h0 hh
  exact triangular_boundary_no_zero cs s hs h0 hh

example : ∀ (H R : Type) [Fintype H] [Fintype R]
    [DecidableEq H] [DecidableEq R] (U : Matrix H H ℂ) (a s : Matrix H R ℂ),
  U ∈ Matrix.unitaryGroup H ℂ → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry a → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry s → aᴴ * s = 0 →
  U * s = s → aᴴ * U * a = 0 →
  feedbackFrameSwap a s ∈ Matrix.unitaryGroup H ℂ ∧
  evaluate U (feedbackStepWord a s) = feedbackFrameSwap a (U * a) ∧
  adjointQueryCount (feedbackStepWord a s) = 2 ∧
  adjointGateCount (feedbackStepWord a s) = 3 := by
  intro H R _ _ _ _ U a s hU ha hs has hUs hz
  exact feedback_node U a s hU ha hs has hUs hz

example : ∀ (H : Type) [Fintype H] [DecidableEq H]
    (U : Matrix H H ℂ) (ps : List (FeedbackPort H)),
  U ∈ Matrix.unitaryGroup H ℂ → OrderedFeedbackPorts U ps →
  WellFormedAdjointCircuit (feedbackCircuit ps) ∧
  adjointQueryCount (feedbackCircuit ps) = 2 * ps.length + 1 ∧
  adjointGateCount (feedbackCircuit ps) = 3 * ps.length ∧
  (∀ p ∈ ps, evaluate U (feedbackCircuit ps) * p.active = p.active ∧
    evaluate U (feedbackCircuit ps) * p.saved = p.saved) := by
  intro H _ _ U ps hU hps
  exact feedback_layers U ps hU hps

example : ∀ (H R : Type) [Fintype H] [Fintype R]
    [DecidableEq H] [DecidableEq R] (U : Matrix H H ℂ) (a s : Matrix H R ℂ),
  U ∈ Matrix.unitaryGroup H ℂ → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry a → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry s → aᴴ * s = 0 →
  U * s = s → aᴴ * U * a = 0 →
  evaluate U (feedbackStepWord a s ++ [.forward]) =
    a * aᴴ + (1 - a * aᴴ) * U * (1 - a * aᴴ) + U * a * aᴴ * U := by
  intro H R _ _ _ _ U a s hU ha hs has hUs hz
  exact feedback_schur_update U a s hU ha hs has hUs hz

-- Empty feedback retains the initial paid query and the complete oracle.
example (H : Type) [Fintype H] [DecidableEq H] (U : Matrix H H ℂ)
    (_hU : U ∈ Matrix.unitaryGroup H ℂ) :
    adjointQueryCount (feedbackCircuit ([] : List (FeedbackPort H))) = 1 ∧
      evaluate U (feedbackCircuit ([] : List (FeedbackPort H))) = U := by
  simp [feedbackCircuit, feedbackLayersWord, adjointQueryCount, evaluate, instructionMatrix]

-- A genuine external corner receives its direct and one internal-path amplitudes.
example {H R I O : Type} [Fintype H] [Fintype R] [Fintype I] [Fintype O]
    [DecidableEq H] [DecidableEq R] [DecidableEq I] [DecidableEq O]
    (U : Matrix H H ℂ) (a s : Matrix H R ℂ) (L : Matrix H O ℂ) (J : Matrix H I ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (ha : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry a) (hs : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry s)
    (has : aᴴ * s = 0) (hUs : U * s = s) (hz : aᴴ * U * a = 0)
    (hLa : Lᴴ * a = 0) (haJ : aᴴ * J = 0) :
    compress L (evaluate U (feedbackStepWord a s ++ [.forward])) J =
      compress L U J + (Lᴴ * U * a) * (aᴴ * U * J) :=
  feedback_schur_compress U a s L J hU ha hs has hUs hz hLa haJ

example : ∀ (H R : Type) [Fintype H] [Fintype R]
    [DecidableEq H] [DecidableEq R] (U : Matrix H H ℂ) (a b s : Matrix H R ℂ),
  U ∈ Matrix.unitaryGroup H ℂ → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry a → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry b → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry s →
  aᴴ * b = 0 → aᴴ * s = 0 → bᴴ * s = 0 → U * s = s → bᴴ * U * a = 0 →
  WellFormedAdjointCircuit (triangularFeedbackWord a b s) ∧
  adjointQueryCount (triangularFeedbackWord a b s) = 3 ∧
  adjointGateCount (triangularFeedbackWord a b s) = 2 ∧
  evaluate U (triangularFeedbackWord a b s) * b =
    U * b + (U * a - b) * (bᴴ * U * b) := by
  intro H R _ _ _ _ U a b s hU ha hb hs hab has hbs hUs hz
  exact triangular_feedback U a b s hU ha hb hs hab has hbs hUs hz

-- Real multi-operator filtering and Born probability on every supplied completion.
example {H R : Type} [Fintype H] [Fintype R] [DecidableEq H] [DecidableEq R]
    (U : Matrix H H ℂ) (a b s : Matrix H R ℂ) (A B : Matrix R R ℂ)
    (ψ : Qatlib.Foundations.PureStateMath.QState R) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (ha : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry a) (hb : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry b)
    (hs : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry s) (hab : aᴴ * b = 0) (has : aᴴ * s = 0) (hbs : bᴴ * s = 0)
    (hUs : U * s = s) (hz : bᴴ * U * a = 0)
    (hAl : aᴴ * U * a = A) (hAr : bᴴ * U * b = A) (hB : aᴴ * U * b = B) :
    let F := evaluate U (triangularFeedbackWord a b s)
    ProjectedUnitaryEncoding (B + A * A) F a b ∧
      Qatlib.Concepts.BlockEncoding.Postselection.Encoding.postselectionProbability F a b ψ =
        ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector ((B + A * A) *ᵥ ψ)‖ ^ 2 ∧
      Qatlib.Concepts.BlockEncoding.Postselection.Encoding.postselectionProbability F a b ψ ∈ Set.Icc (0 : ℝ) 1 := by
  have he := triangular_feedback_encoding U a b s A B hU ha hb hs hab has hbs hUs hz hAl hAr hB
  have hp := triangular_feedback_postselection U a b s A B ψ hU ha hb hs hab has hbs hUs hz hAl hAr hB
  exact ⟨he, hp.2.1,
    Qatlib.Concepts.BlockEncoding.Postselection.Encoding.postselectionProbability_mem_Icc he.unitary ha hb hψ⟩

example : ∀ (R : Type) [Fintype R] [DecidableEq R]
    (A B : Matrix R R ℂ),
  ‖Matrix.fromBlocks A B 0 A‖ ≤ 1 → ‖B + A * A‖ ≤ 1 := by
  intro R _ _ A B h
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.TriangularPolynomialContraction.triangular_joint_polynomial_norm_le_one A B h

-- Uniform matrix-domain bound has a genuine admissible norm-one attainer.
example : ‖Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℂ)
      (1 : Matrix (Fin 1) (Fin 1) ℂ) (0 : Matrix (Fin 1) (Fin 1) ℂ)
      (0 : Matrix (Fin 1) (Fin 1) ℂ)‖ ≤ 1 ∧
    ‖(1 : Matrix (Fin 1) (Fin 1) ℂ) + 0 * 0‖ = 1 :=
  Qatlib.Concepts.MatrixAccess.MatrixBackend.TriangularPolynomialContraction.triangular_joint_polynomial_norm_attainer

example : ∀ (H : Type) [Fintype H] [DecidableEq H]
    (U : Matrix H H ℂ) (word cs : List (AdjointStep H)),
  evaluate U (feedbackExpandWord word cs) = evaluate (evaluate U word) cs ∧
  adjointQueryCount (feedbackExpandWord word cs) =
    adjointQueryCount cs * adjointQueryCount word ∧
  adjointGateCount (feedbackExpandWord word cs) =
    adjointGateCount cs + adjointQueryCount cs * adjointGateCount word ∧
  (WellFormedAdjointCircuit word → WellFormedAdjointCircuit cs →
    WellFormedAdjointCircuit (feedbackExpandWord word cs)) := by
  intro H _ _ U word cs
  exact feedback_expand U word cs

-- Expand an actual one-original-query macro; its fixed gates remain charged.
example {H : Type} [Fintype H] [DecidableEq H]
    (U : Matrix H H ℂ) (word : List (AdjointStep H)) (ps : List (FeedbackPort H))
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hw : WellFormedAdjointCircuit word)
    (hq : adjointQueryCount word = 1) (hps : OrderedFeedbackPorts (evaluate U word) ps) :
    adjointQueryCount (feedbackExpandWord word (feedbackCircuit ps)) = 2 * ps.length + 1 ∧
    adjointGateCount (feedbackExpandWord word (feedbackCircuit ps)) =
      3 * ps.length + (2 * ps.length + 1) * adjointGateCount word := by
  have h := feedback_expanded_layers U word ps hU hw hq hps
  exact ⟨h.2.1, h.2.2.1⟩

example : ∀ (H : Type) [Fintype H] [DecidableEq H]
    (U : Matrix H H ℂ) (ps : List (FeedbackPort H)),
  U ∈ Matrix.unitaryGroup H ℂ → OrderedFeedbackPorts U ps →
  let N := feedbackActiveProjector ps
  let Q := 1 - N
  evaluate U (feedbackCircuit ps) =
    N + Q * U * Q + Q * U * N * feedbackPathSum U ps * N * U * Q := by
  intro H _ _ U ps hU hps
  exact feedback_paths U ps hU hps

-- Empty internal space keeps the actual entire original query, not T^0=0.
example {H : Type} [Fintype H] [DecidableEq H] (U : Matrix H H ℂ) :
    (feedbackActiveProjector ([] : List (FeedbackPort H)) * U *
      feedbackActiveProjector []) ^ 0 * feedbackActiveProjector [] = 0 := by
  simp [feedbackActiveProjector]

-- Combine actual macro inlining, all finite internal paths and an external corner.
example {H I O : Type} [Fintype H] [DecidableEq H]
    (U : Matrix H H ℂ) (word : List (AdjointStep H)) (ps : List (FeedbackPort H))
    (L : Matrix H O ℂ) (J : Matrix H I ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hw : WellFormedAdjointCircuit word)
    (hq : adjointQueryCount word = 1) (hps : OrderedFeedbackPorts (evaluate U word) ps)
    (hLN : Lᴴ * feedbackActiveProjector ps = 0) (hNJ : feedbackActiveProjector ps * J = 0) :
    adjointQueryCount (feedbackExpandWord word (feedbackCircuit ps)) = 2 * ps.length + 1 ∧
    compress L (evaluate U (feedbackExpandWord word (feedbackCircuit ps))) J =
      compress L (evaluate U word) J + Lᴴ * evaluate U word * feedbackActiveProjector ps *
        feedbackPathSum (evaluate U word) ps * feedbackActiveProjector ps * evaluate U word * J := by
  have h := feedback_expanded_path_compress U word ps L J hU hw hq hps hLN hNJ
  exact ⟨h.2.1, h.2.2.2⟩

-- A unit-energy selected-amplitude consumer, universally over finite word lengths.
example (cs : List (TriStep ℝ)) :
    ¬ (triRun triQueryBoundary0 cs ⟨1, 0, 0⟩ = ⟨1, 0, 0⟩ ∧
       triRun triQueryBoundaryHalf cs ⟨1, 0, 0⟩ = ⟨1, 0, 0⟩ ∧
       triRun triQueryZero cs ⟨1, 0, 0⟩ = triZeroState ℝ) := by
  rintro ⟨h0, hh, hz⟩
  exact triangular_boundary_no_zero cs ⟨1, 0, 0⟩
    (by norm_num [triEnergy]) h0 hh hz

-- Boundary consumer: no finite unit window reaches correlation one.
example (n : ℕ) (v : ℕ → ℝ) (hn : 0 < n) (hz : v n = 0)
    (hu : windowNormSq n v = 1) : windowCorrelation n v < 1 := by
  have h := window_gap n v hn hz hu
  by_contra hc
  have hpos : 0 ≤ 2 * (n : ℝ) ^ 2 := by positivity
  have hneg : 1 - windowCorrelation n v ≤ 0 := by linarith
  have hle := mul_nonpos_of_nonneg_of_nonpos hpos hneg
  linarith

-- A real, gatewise valid circuit on an arbitrary unitary oracle, with no row-compiler assumption.
example {H : Type} [Fintype H] [DecidableEq H] (U : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) :
    ProjectedUnitaryEncoding U (evaluate U (columnDualCircuit [.forward])) 1 1 := by
  have h : ProjectedUnitaryEncoding Uᴴ (evaluate Uᴴ [.forward]) 1 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [evaluate, instructionMatrix] using adjoint_unitary hU
    · simp [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry]
    · simp [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry]
    · simp [compress, evaluate, instructionMatrix]
  simpa using column_duality_encoding U [.forward] Uᴴ 1 1 h

-- Nontrivial normalization-loss consumer with exact relative ratio 3/2.
example : ‖((2/3 : ℝ) - 1)‖ ≤ (1/2 : ℝ) / (1 + 1/2) := by
  have h := normalized_target_error ℝ 1 (2/3) (3/2) (1/2) 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢

end Tests.MultivarNorm

namespace Tests.MultivarNormNewBridges
open QuantumAlgorithmResearch.MultivarNorm Matrix
open scoped Matrix.Norms.L2Operator Kronecker

-- Complete frozen G19, including all dimensions and degenerate cases.
example : ∀ (E J : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (T : J → Module.End ℂ E) (H : List J → E) (D : ℕ),
  (∀ j w, T j (H w) = H (j :: w)) →
  (∀ w, D ≤ w.length → H w = 0) →
  Antitone (responseTail H) ∧
  responseTail H D = ⊥ ∧
  (∀ j s, (responseTail H s).map (T j) ≤ responseTail H (s + 1)) ∧
  (∀ s, responseTail H (s + 1) ⊔ responseGrade H s = responseTail H s) ∧
  (∀ (s t : Fin D), s ≠ t → ∀ u ∈ responseGrade H (s : ℕ),
    ∀ v ∈ responseGrade H (t : ℕ), inner ℂ u v = 0) ∧
  (∀ j (s t : Fin D), s ≤ t → ∀ u ∈ responseGrade H (s : ℕ),
    ∀ v ∈ responseGrade H (t : ℕ), inner ℂ u (T j v) = 0) ∧
  responseTail H 0 = ⨆ s : Fin D, responseGrade H (s : ℕ) := by
  intro E J _ _ _ T H D hrec htruncate
  exact response_tail_grades T H D hrec htruncate

-- Complete frozen G20, including all dimensions and degenerate cases.
example : ∀ (X R M S : Type) [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] [Fintype M] [DecidableEq M]
    [Fintype S] [DecidableEq S]
    (J Rin : Matrix X R ℂ) (F : Matrix X M ℂ)
    (Sc Sin Sout : Matrix X S ℂ) (K : Matrix R M ℂ),
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry J → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Rin → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F →
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Sc → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Sin → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Sout →
  Jᴴ * Sc = 0 → Rinᴴ * Sin = 0 → Fᴴ * Sout = 0 → ‖K‖ ≤ 1 →
  let Cin := Rin * Jᴴ + Sin * Scᴴ
  let Cout := J * K * Fᴴ + Sc * Soutᴴ
  let cleanX := oneQueryClean (1 : Matrix X X ℂ)
  ‖Cin‖ ≤ 1 ∧ ‖Cout‖ ≤ 1 ∧
  ∃ P D : Matrix (X ⊕ X) (X ⊕ X) ℂ,
    P ∈ Matrix.unitaryGroup (X ⊕ X) ℂ ∧ D ∈ Matrix.unitaryGroup (X ⊕ X) ℂ ∧
    cleanXᴴ * P * cleanX = Cin ∧ cleanXᴴ * D * cleanX = Cout ∧
    P * oneQueryClean J = oneQueryClean Rin ∧
    P * oneQueryClean Sc = oneQueryClean Sin ∧
    D * oneQueryClean Sout = oneQueryClean Sc ∧
    (oneQueryClean J)ᴴ * D * cleanX = K * Fᴴ ∧
    ∀ U : Matrix X X ℂ, U ∈ Matrix.unitaryGroup X ℂ → U * Sin = Sout →
      WellFormedAdjointCircuit (oneQueryWord D P) ∧
      adjointQueryCount (oneQueryWord D P) = 1 ∧
      adjointGateCount (oneQueryWord D P) = 2 ∧
      ProjectedUnitaryEncoding (K * Fᴴ * U * Rin)
        (evaluate (oneQueryCopy U) (oneQueryWord D P))
        (oneQueryClean J) (oneQueryClean J) ∧
      evaluate (oneQueryCopy U) (oneQueryWord D P) * oneQueryClean Sc = oneQueryClean Sc := by
  intro X R M Z _ _ _ _ _ _ _ _ J Rin F Sc Sin Sout K hJ hRin hF hSc hSin hSout hJSc hRinSin hFSout hK
  exact one_query_macro J Rin F Sc Sin Sout K hJ hRin hF hSc hSin hSout hJSc hRinSin hFSout hK

-- Complete frozen G21, including all dimensions and degenerate cases.
example : ∀ (X R M Z S : Type) [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] [Fintype M] [DecidableEq M]
    [Fintype Z] [DecidableEq Z] [Fintype S] [DecidableEq S]
    (J Rin : Matrix X R ℂ) (F : Matrix X M ℂ)
    (Sc Sin Sout : Matrix X Z ℂ) (K : Matrix R M ℂ)
    (P D : Matrix (X ⊕ X) (X ⊕ X) ℂ),
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry J → P ∈ Matrix.unitaryGroup (X ⊕ X) ℂ →
  D ∈ Matrix.unitaryGroup (X ⊕ X) ℂ →
  P * oneQueryClean J = oneQueryClean Rin →
  P * oneQueryClean Sc = oneQueryClean Sin →
  D * oneQueryClean Sout = oneQueryClean Sc →
  (oneQueryClean J)ᴴ * D * oneQueryClean (1 : Matrix X X ℂ) = K * Fᴴ →
  ∀ U : Matrix (X × S) (X × S) ℂ, U ∈ Matrix.unitaryGroup (X × S) ℂ →
    U * (Sin ⊗ₖ (1 : Matrix S S ℂ)) = Sout ⊗ₖ (1 : Matrix S S ℂ) →
    WellFormedAdjointCircuit (oneQuerySignalWord (S := S) D P) ∧
    adjointQueryCount (oneQuerySignalWord (S := S) D P) = 1 ∧
    adjointGateCount (oneQuerySignalWord (S := S) D P) = 2 ∧
    ProjectedUnitaryEncoding
      ((K * Fᴴ) ⊗ₖ (1 : Matrix S S ℂ) * U * (Rin ⊗ₖ (1 : Matrix S S ℂ)))
      (evaluate (oneQuerySignalRaw U) (oneQuerySignalWord D P))
      (oneQuerySignalFrame J) (oneQuerySignalFrame J) ∧
    evaluate (oneQuerySignalRaw U) (oneQuerySignalWord D P) *
      oneQuerySignalFrame Sc = oneQuerySignalFrame Sc := by
  intro X R M Z S _ _ _ _ _ _ _ _ _ _ J Rin F Sc Sin Sout K P D hJ hP hD hPJ hPS hDS hrow U hU hUS
  exact one_query_signal J Rin F Sc Sin Sout K P D hJ hP hD hPJ hPS hDS hrow U hU hUS

-- Complete frozen G22, including total rank and arbitrary operator tuples.
example : ∀ (X J : Type) [Fintype X] [DecidableEq X] [Fintype J]
    (T : J → Matrix X X ℂ) (H : List J → EuclideanSpace ℂ X) (D : ℕ),
  (∀ j w, (T j).toEuclideanLin (H w) = H (j :: w)) →
  (∀ w, D ≤ w.length → H w = 0) →
  (∀ s : Fin D, Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (responseGradeFrame H (s : ℕ)) ∧
    (responseGradeFrame H (s : ℕ)).toEuclideanLin.range = responseGrade H (s : ℕ)) ∧
  (∀ (s t : Fin D), s ≠ t →
    (responseGradeFrame H (s : ℕ))ᴴ * responseGradeFrame H (t : ℕ) =
      (0 : Matrix (Fin (responseGradeRank H (s : ℕ)))
        (Fin (responseGradeRank H (t : ℕ))) ℂ)) ∧
  (∀ j (s t : Fin D), s ≤ t →
    (responseGradeFrame H (s : ℕ))ᴴ * T j * responseGradeFrame H (t : ℕ) =
      (0 : Matrix (Fin (responseGradeRank H (s : ℕ)))
        (Fin (responseGradeRank H (t : ℕ))) ℂ)) ∧
  (⨆ s : Fin D, (responseGradeFrame H (s : ℕ)).toEuclideanLin.range) = responseTail H 0 ∧
  (∑ s : Fin D, responseGradeRank H (s : ℕ)) = Module.finrank ℂ (responseTail H 0) ∧
  (∑ s : Fin D, responseGradeRank H (s : ℕ)) ≤ Fintype.card X ∧
  (∀ (S : Type) [Fintype S] [DecidableEq S] (A : J → Matrix S S ℂ)
    (s t : Fin D), s ≤ t →
    (Matrix.kronecker (responseGradeFrame H (s : ℕ)) (1 : Matrix S S ℂ))ᴴ *
      (∑ j, Matrix.kronecker (T j) (A j)) *
      Matrix.kronecker (responseGradeFrame H (t : ℕ)) (1 : Matrix S S ℂ) =
      (0 : Matrix (Fin (responseGradeRank H (s : ℕ)) × S)
        (Fin (responseGradeRank H (t : ℕ)) × S) ℂ)) := by
  intro X J _ _ _ T H D hrec htruncate
  exact response_grade_frames T H D hrec htruncate

end Tests.MultivarNormNewBridges

namespace Tests.MultivarNormConstructed
open QuantumAlgorithmResearch.MultivarNorm Matrix
open scoped Matrix.Norms.L2Operator Kronecker
variable {X R M Z : Type} [Fintype X] [DecidableEq X]
  [Fintype R] [DecidableEq R] [Fintype M] [DecidableEq M]
  [Fintype Z] [DecidableEq Z]

example (J Rin : Matrix X R ℂ) (F : Matrix X M ℂ)
    (Sc Sin Sout : Matrix X Z ℂ) (K : Matrix R M ℂ)
    (hJ : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry J) (hRin : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Rin) (hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F)
    (hSc : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Sc) (hSin : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Sin) (hSout : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Sout)
    (hJSc : Jᴴ * Sc = 0) (hRinSin : Rinᴴ * Sin = 0)
    (hFSout : Fᴴ * Sout = 0) (hK : ‖K‖ ≤ 1) :
    ∃ P D : Matrix (X ⊕ X) (X ⊕ X) ℂ,
      ∀ (S : Type) [Fintype S] [DecidableEq S]
        (U : Matrix (X × S) (X × S) ℂ),
        U ∈ Matrix.unitaryGroup (X × S) ℂ →
        (Sout ⊗ₖ (1 : Matrix S S ℂ))ᴴ * U *
          (Sin ⊗ₖ (1 : Matrix S S ℂ)) = 1 →
        WellFormedAdjointCircuit (oneQuerySignalWord (S := S) D P) ∧
        adjointQueryCount (oneQuerySignalWord (S := S) D P) = 1 ∧
        adjointGateCount (oneQuerySignalWord (S := S) D P) = 2 ∧
        ProjectedUnitaryEncoding
          ((K * Fᴴ) ⊗ₖ (1 : Matrix S S ℂ) * U * (Rin ⊗ₖ (1 : Matrix S S ℂ)))
          (evaluate (oneQuerySignalRaw U) (oneQuerySignalWord D P))
          (oneQuerySignalFrame J) (oneQuerySignalFrame J) ∧
        evaluate (oneQuerySignalRaw U) (oneQuerySignalWord D P) *
          oneQuerySignalFrame Sc = oneQuerySignalFrame Sc := by
  exact one_query_signal_macro_identity J Rin F Sc Sin Sout K hJ hRin hF hSc hSin hSout hJSc hRinSin hFSout hK

example {S : Type} [Fintype S] [DecidableEq S]
    (U : Matrix (X × S) (X × S) ℂ) (P D : Matrix (X ⊕ X) (X ⊕ X) ℂ)
    (ps : List (FeedbackPort ((X ⊕ X) × S)))
    (hU : U ∈ Matrix.unitaryGroup (X × S) ℂ)
    (hw : WellFormedAdjointCircuit (oneQuerySignalWord (S := S) D P))
    (hps : OrderedFeedbackPorts
      (evaluate (oneQuerySignalRaw U) (oneQuerySignalWord D P)) ps) :
    evaluate (oneQuerySignalRaw U)
      (feedbackExpandWord (oneQuerySignalWord D P) (feedbackCircuit ps)) =
        evaluate (evaluate (oneQuerySignalRaw U) (oneQuerySignalWord D P))
          (feedbackCircuit ps) ∧
    WellFormedAdjointCircuit
      (feedbackExpandWord (oneQuerySignalWord D P) (feedbackCircuit ps)) ∧
    adjointQueryCount
      (feedbackExpandWord (oneQuerySignalWord D P) (feedbackCircuit ps)) =
        2 * ps.length + 1 ∧
    adjointGateCount
      (feedbackExpandWord (oneQuerySignalWord D P) (feedbackCircuit ps)) =
        7 * ps.length + 2 := by
  exact one_query_signal_feedback_cost U P D ps hU hw hps

-- A zero collector after saturated preparation stays zero even when the two
-- dilations share the same copy bit. Arbitrary raw signal unitaries are allowed.
example : ∃ P D : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ,
    ∀ (S : Type) [Fintype S] [DecidableEq S]
      (U : Matrix (Fin 1 × S) (Fin 1 × S) ℂ),
      U ∈ Matrix.unitaryGroup (Fin 1 × S) ℂ →
      adjointQueryCount (oneQuerySignalWord (S := S) D P) = 1 ∧
      adjointGateCount (oneQuerySignalWord (S := S) D P) = 2 ∧
      ProjectedUnitaryEncoding (0 : Matrix (Fin 1 × S) (Fin 1 × S) ℂ)
        (evaluate (oneQuerySignalRaw U) (oneQuerySignalWord D P))
        (oneQuerySignalFrame (1 : Matrix (Fin 1) (Fin 1) ℂ))
        (oneQuerySignalFrame (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  let I : Matrix (Fin 1) (Fin 1) ℂ := 1
  let B : Matrix (Fin 1) (Fin 0) ℂ := 0
  have hI : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry I := by simp [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry, I]
  have hB : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry B := by ext i; exact Fin.elim0 i
  have hIB : Iᴴ * B = 0 := by simp [B]
  obtain ⟨P, D, h⟩ := one_query_signal_macro I I I B B B
    (0 : Matrix (Fin 1) (Fin 1) ℂ) hI hI hI hB hB hB hIB hIB hIB (by simp)
  refine ⟨P, D, ?_⟩
  intro S _ _ U hU
  have hUS : U * (B ⊗ₖ (1 : Matrix S S ℂ)) = B ⊗ₖ (1 : Matrix S S ℂ) := by
    simp [B]
  obtain ⟨_, hq, hg, he, _⟩ := h S U hU hUS
  refine ⟨hq, hg, ?_⟩
  simpa only [Matrix.zero_mul, Matrix.zero_kronecker, I] using he

end Tests.MultivarNormConstructed

namespace Tests.MultivarNormActualPaths
open QuantumAlgorithmResearch.MultivarNorm Matrix
open scoped Kronecker

-- Complete frozen G23; no nonempty or commuting signal restriction.
example : ∀ (X J Aux : Type) [Fintype X] [DecidableEq X] [Fintype J]
    [Fintype Aux] [DecidableEq Aux] (T : J → Matrix X X ℂ)
    (H : List J → EuclideanSpace ℂ X) (D : ℕ) (Jst Jsave : Matrix Aux X ℂ),
  (∀ j w, (T j).toEuclideanLin (H w) = H (j :: w)) →
  (∀ w, D ≤ w.length → H w = 0) →
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Jst →
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Jsave → Jstᴴ * Jsave = 0 →
  Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.IsOrthogonalProjector (responseGradeProjector H D) ∧
  (responseGradeProjector H D).toEuclideanLin.range = responseTail H 0 ∧
  (∀ (S : Type) [Fintype S] [DecidableEq S] (A : J → Matrix S S ℂ)
    (W : Matrix (Aux × S) (Aux × S) ℂ),
    W ∈ Matrix.unitaryGroup (Aux × S) ℂ →
    W * Matrix.kronecker Jsave (1 : Matrix S S ℂ) =
      Matrix.kronecker Jsave (1 : Matrix S S ℂ) →
    (Matrix.kronecker Jst (1 : Matrix S S ℂ))ᴴ * W *
      Matrix.kronecker Jst (1 : Matrix S S ℂ) = ∑ j, Matrix.kronecker (T j) (A j) →
    let ps := responseFeedbackPorts S Jst Jsave H D
    OrderedFeedbackPorts W ps ∧ ps.length = D ∧
    (ps.map (fun p => p.rank)).sum = Module.finrank ℂ (responseTail H 0) * Fintype.card S ∧
    feedbackActiveProjector ps =
      Matrix.kronecker (Jst * responseGradeProjector H D * Jstᴴ) (1 : Matrix S S ℂ) ∧
    (∀ s : Fin D,
      feedbackFrameSwap (responseFeedbackPort S Jst Jsave H (s : ℕ)).active
        (responseFeedbackPort S Jst Jsave H (s : ℕ)).saved =
      Matrix.kronecker
        (feedbackFrameSwap (Jst * responseGradeFrame H (s : ℕ))
          (Jsave * responseGradeFrame H (s : ℕ))) (1 : Matrix S S ℂ))) := by
  intro X J Aux _ _ _ _ _ T H D Jst Jsave hrec htruncate hJst hJsave hcross
  exact response_feedback_ports T H D Jst Jsave hrec htruncate hJst hJsave hcross

-- Complete frozen G24; no nonempty or commuting signal restriction.
example : ∀ (J X : Type) [Fintype J] [Fintype X] [DecidableEq X]
    (T : J → Matrix X X ℂ) (H : List J → EuclideanSpace ℂ X)
    (C : J → X → ℂ) (d : ℂ) (q : NCPoly J) (D : ℕ),
  (∀ j w, (T j).toEuclideanLin (H w) = H (j :: w)) →
  (∀ w, D ≤ w.length → H w = 0) →
  q [] = d → (∀ j w, q (j :: w) = ∑ x, C j x * H w x) →
  (∀ w, q w ≠ 0 → w.length ≤ D) ∧
  (∀ (S : Type) [Fintype S] [DecidableEq S] (A : J → Matrix S S ℂ),
    (ncTransition T A) ^ D * ncInjection (S := S) H = 0 ∧
    d • (1 : Matrix S S ℂ) + ncCollection C A *
      (∑ t ∈ Finset.range D, (ncTransition T A) ^ t) * ncInjection H = ncPolyEval A q) := by
  intro J X _ _ _ T H C d q D hrec htruncate hqnil hq
  exact nc_response T H C d q D hrec htruncate hqnil hq

-- Complete frozen G25; no nonempty or commuting signal restriction.
example : ∀ (R I O : Type) [Fintype R] [DecidableEq R]
    (P T : Matrix R R ℂ) (B : Matrix R I ℂ) (C : Matrix O R ℂ) (L : ℕ),
  P * P = P → P * B = B → P * T * P = T * P →
  (∀ t : ℕ, P * (P * T * P) ^ t * P * B = T ^ t * B) ∧
  C * P * (∑ t ∈ Finset.range L, (P * T * P) ^ t) * P * B =
    C * (∑ t ∈ Finset.range L, T ^ t) * B := by
  intro R I O _ _ P T B C L hP hB hT
  exact feedback_supported_series P T B C L hP hB hT

-- Complete frozen G26; no nonempty or commuting signal restriction.
example : ∀ (H R I O : Type) [Fintype H] [DecidableEq H]
    [Fintype R] [DecidableEq R] (U : Matrix H H ℂ) (ps : List (FeedbackPort H))
    (A : Matrix H R ℂ) (L : Matrix H O ℂ) (J : Matrix H I ℂ) (P : Matrix R R ℂ),
  U ∈ Matrix.unitaryGroup H ℂ → OrderedFeedbackPorts U ps → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry A →
  Lᴴ * A = 0 → Aᴴ * J = 0 → feedbackActiveProjector ps = A * P * Aᴴ →
  P * P = P → P * (Aᴴ * U * J) = Aᴴ * U * J →
  P * (Aᴴ * U * A) * P = (Aᴴ * U * A) * P →
  compress L (evaluate U (feedbackCircuit ps)) J =
    compress L U J + (Lᴴ * U * A) *
      (∑ t ∈ Finset.range ps.length, (Aᴴ * U * A) ^ t) * (Aᴴ * U * J) := by
  intro H R I O _ _ _ _ U ps A L J P hU hps hA hLA hAJ hN hP hB hT
  exact feedback_reachable_corner U ps A L J P hU hps hA hLA hAJ hN hP hB hT

-- Complete frozen G27; no nonempty or commuting signal restriction.
example : ∀ (X J : Type) [Fintype X] [DecidableEq X] [Fintype J]
    (T : J → Matrix X X ℂ) (H : List J → EuclideanSpace ℂ X) (D : ℕ),
  (∀ j w, (T j).toEuclideanLin (H w) = H (j :: w)) →
  Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.IsOrthogonalProjector (responseGradeProjector H D) →
  (responseGradeProjector H D).toEuclideanLin.range = responseTail H 0 →
  let P := responseGradeProjector H D
  (∀ w, P.toEuclideanLin (H w) = H w) ∧
  (∀ j, P * T j * P = T j * P) ∧
  (∀ (S : Type) [Fintype S] [DecidableEq S] (A : J → Matrix S S ℂ),
    let PS := Matrix.kronecker P (1 : Matrix S S ℂ)
    PS * PS = PS ∧ PS * ncInjection (S := S) H = ncInjection H ∧
    PS * ncTransition T A * PS = ncTransition T A * PS) := by
  intro X J _ _ _ T H D hrec hP hrange
  exact response_supported T H D hrec hP hrange

end Tests.MultivarNormActualPaths

namespace Tests.MultivarNormPolynomialWords
open QuantumAlgorithmResearch.MultivarNorm Matrix

-- Complete frozen G28.
example : ∀ (X J Aux : Type) [Fintype X] [DecidableEq X] [Fintype J]
    [Fintype Aux] [DecidableEq Aux] (T : J → Matrix X X ℂ)
    (H : List J → EuclideanSpace ℂ X) (C : J → X → ℂ)
    (d : ℂ) (q : NCPoly J) (D : ℕ) (Jst Jsave : Matrix Aux X ℂ),
  (∀ j w, (T j).toEuclideanLin (H w) = H (j :: w)) →
  (∀ w, D ≤ w.length → H w = 0) →
  q [] = d → (∀ j w, q (j :: w) = ∑ x, C j x * H w x) →
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Jst → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Jsave → Jstᴴ * Jsave = 0 →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : J → Matrix S S ℂ)
    (W : Matrix (Aux × S) (Aux × S) ℂ) (E : Matrix (Aux × S) S ℂ),
    W ∈ Matrix.unitaryGroup (Aux × S) ℂ → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry E →
    (Matrix.kronecker Jst (1 : Matrix S S ℂ))ᴴ * E = 0 →
    W * Matrix.kronecker Jsave (1 : Matrix S S ℂ) =
      Matrix.kronecker Jsave (1 : Matrix S S ℂ) →
    (Matrix.kronecker Jst (1 : Matrix S S ℂ))ᴴ * W *
      Matrix.kronecker Jst (1 : Matrix S S ℂ) = ncTransition T A →
    (Matrix.kronecker Jst (1 : Matrix S S ℂ))ᴴ * W * E = ncInjection H →
    Eᴴ * W * Matrix.kronecker Jst (1 : Matrix S S ℂ) = ncCollection C A →
    compress E W E = d • (1 : Matrix S S ℂ) →
    let ps := responseFeedbackPorts S Jst Jsave H D
    ProjectedUnitaryEncoding (ncPolyEval A q) (evaluate W (feedbackCircuit ps)) E E ∧
    WellFormedAdjointCircuit (feedbackCircuit ps) ∧
    adjointQueryCount (feedbackCircuit ps) = 2 * D + 1 ∧
    adjointGateCount (feedbackCircuit ps) = 3 * D := by
  intro X J Aux _ _ _ _ _ T H C d q D Jst Jsave hrec htruncate hqnil hq hJst hJsave hcross S _ _ A W E hW hE horth hfix hT hB hC hd
  exact polynomial_feedback T H C d q D Jst Jsave hrec htruncate hqnil hq hJst hJsave hcross S A W E hW hE horth hfix hT hB hC hd

-- Complete frozen G29.
example : ∀ (X J Aux : Type) [Fintype X] [DecidableEq X] [Fintype J]
    [Fintype Aux] [DecidableEq Aux] (T : J → Matrix X X ℂ)
    (H : List J → EuclideanSpace ℂ X) (C : J → X → ℂ)
    (d : ℂ) (q : NCPoly J) (D : ℕ) (Jst Jsave : Matrix Aux X ℂ),
  (∀ j w, (T j).toEuclideanLin (H w) = H (j :: w)) →
  (∀ w, D ≤ w.length → H w = 0) →
  q [] = d → (∀ j w, q (j :: w) = ∑ x, C j x * H w x) →
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Jst → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Jsave → Jstᴴ * Jsave = 0 →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : J → Matrix S S ℂ)
    (U : Matrix (Aux × S) (Aux × S) ℂ)
    (word : List (AdjointStep (Aux × S))) (E : Matrix (Aux × S) S ℂ),
    U ∈ Matrix.unitaryGroup (Aux × S) ℂ → WellFormedAdjointCircuit word →
    adjointQueryCount word = 1 → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry E →
    let W := evaluate U word

    (Matrix.kronecker Jst (1 : Matrix S S ℂ))ᴴ * E = 0 →
    W * Matrix.kronecker Jsave (1 : Matrix S S ℂ) =
      Matrix.kronecker Jsave (1 : Matrix S S ℂ) →
    (Matrix.kronecker Jst (1 : Matrix S S ℂ))ᴴ * W *
      Matrix.kronecker Jst (1 : Matrix S S ℂ) = ncTransition T A →
    (Matrix.kronecker Jst (1 : Matrix S S ℂ))ᴴ * W * E = ncInjection H →
    Eᴴ * W * Matrix.kronecker Jst (1 : Matrix S S ℂ) = ncCollection C A →
    compress E W E = d • (1 : Matrix S S ℂ) →
    let ps := responseFeedbackPorts S Jst Jsave H D
    ProjectedUnitaryEncoding (ncPolyEval A q) (evaluate U (feedbackExpandWord word (feedbackCircuit ps))) E E ∧
    WellFormedAdjointCircuit (feedbackExpandWord word (feedbackCircuit ps)) ∧
    adjointQueryCount (feedbackExpandWord word (feedbackCircuit ps)) = 2 * D + 1 ∧
    adjointGateCount (feedbackExpandWord word (feedbackCircuit ps)) =
      3 * D + (2 * D + 1) * adjointGateCount word := by
  exact polynomial_feedback_expanded

-- Real multi-operator filtering on the expanded original-query word.
example {Aux S J : Type} [Fintype Aux] [DecidableEq Aux]
    [Fintype S] [DecidableEq S]
    (U : Matrix (Aux × S) (Aux × S) ℂ) (cs : List (AdjointStep (Aux × S)))
    (E : Matrix (Aux × S) S ℂ) (A : J → Matrix S S ℂ) (q : NCPoly J)
    (ψ : Qatlib.Foundations.PureStateMath.QState S) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ)
    (henc : ProjectedUnitaryEncoding (ncPolyEval A q) (evaluate U cs) E E) :
    postselectionVector (evaluate U cs) E E ψ = (ncPolyEval A q) *ᵥ ψ ∧
      postselectionProbability (evaluate U cs) E E ψ =
        ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector ((ncPolyEval A q) *ᵥ ψ)‖ ^ 2 ∧
      postselectionProbability (evaluate U cs) E E ψ ∈ Set.Icc (0 : ℝ) 1 := by
  have hp := polynomial_word_postselection U cs E A q ψ henc
  exact ⟨hp.1, hp.2.1, polynomial_word_probability U cs E A q ψ henc hψ⟩

example {Aux S J : Type} [Fintype Aux] [DecidableEq Aux]
    [Fintype S] [DecidableEq S]
    (U : Matrix (Aux × S) (Aux × S) ℂ) (cs : List (AdjointStep (Aux × S)))
    (E : Matrix (Aux × S) S ℂ) (A : J → Matrix S S ℂ) (q : NCPoly J)
    (ψ : Qatlib.Foundations.PureStateMath.QState S)
    (henc : ProjectedUnitaryEncoding (ncPolyEval A q) (evaluate U cs) E E)
    (hker : (ncPolyEval A q) *ᵥ ψ = 0) :
    postselectionProbability (evaluate U cs) E E ψ = 0 ∧
      postselectionOutput (evaluate U cs) E E ψ = none := by
  exact polynomial_word_kernel U cs E A q ψ henc hker

end Tests.MultivarNormPolynomialWords

namespace Tests.MultivarNormResidualCert
open QuantumAlgorithmResearch.MultivarNorm Matrix

-- Complete frozen G30: residual certificate data discharge the G24 hypotheses.
example : ∀ (J : Type) [Fintype J] (r D : ℕ)
    (a0 : EuclideanSpace ℂ (Fin r)) (Ares : J → Matrix (Fin r) (Fin r) ℂ)
    (cConst : ℂ) (pRow : J → Fin r → ℂ) (q : NCPoly J),
  q [] = cConst →
  (∀ j w, q (j :: w) = ∑ t : Fin r, pRow j t * residualCoeff a0 Ares w t) →
  (∀ w : List J, w.length = D → matrixWord Ares w = 0) →
  let T : J → Matrix (Fin r) (Fin r) ℂ := Ares
  let H : List J → EuclideanSpace ℂ (Fin r) := residualCoeff a0 Ares
  let C : J → Fin r → ℂ := pRow
  (∀ j w, (T j).toEuclideanLin (H w) = H (j :: w)) ∧
  (∀ w, D ≤ w.length → H w = 0) ∧
  q [] = cConst ∧
  (∀ j w, q (j :: w) = ∑ x, C j x * H w x) := by
  intro J _ r D a0 Ares cConst pRow q hqnil hq hnil
  exact residual_certificate_response a0 Ares cConst pRow q hqnil hq hnil

-- Residual certificates instantiate the proved G24 polynomial transfer.
example : ∀ (J : Type) [Fintype J] (r D : ℕ)
    (a0 : EuclideanSpace ℂ (Fin r)) (Ares : J → Matrix (Fin r) (Fin r) ℂ)
    (cConst : ℂ) (pRow : J → Fin r → ℂ) (q : NCPoly J),
  q [] = cConst →
  (∀ j w, q (j :: w) = ∑ t : Fin r, pRow j t * residualCoeff a0 Ares w t) →
  (∀ w : List J, w.length = D → matrixWord Ares w = 0) →
  (∀ w, q w ≠ 0 → w.length ≤ D) ∧
  (∀ (S : Type) [Fintype S] [DecidableEq S] (A : J → Matrix S S ℂ),
    (ncTransition Ares A) ^ D * ncInjection (S := S) (residualCoeff a0 Ares) = 0 ∧
    cConst • (1 : Matrix S S ℂ) + ncCollection pRow A *
      (∑ t ∈ Finset.range D, (ncTransition Ares A) ^ t) *
      ncInjection (residualCoeff a0 Ares) = ncPolyEval A q) := by
  intro J _ r D a0 Ares cConst pRow q hqnil hq hnil
  exact residual_certificate_nc_response a0 Ares cConst pRow q hqnil hq hnil

end Tests.MultivarNormResidualCert
