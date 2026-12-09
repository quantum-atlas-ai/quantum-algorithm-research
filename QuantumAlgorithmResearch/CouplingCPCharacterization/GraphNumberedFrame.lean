import QuantumAlgorithmResearch.CouplingCPCharacterization.FreshContinuation
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.SchattenDiamond.DiamondNorm.FiniteDiamondNorm
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.RandCompile.ChannelBudget

/-! # Proof-only finite coordinates for the actual clean graph frame

The equivalence below transports existing finite-reference theorems. It is not
an executed ranking, enumeration, loader or input access operation.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical

noncomputable def graphNumbering {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ColouredConfig G ≃ Fin (Fintype.card (ColouredConfig G)) := Fintype.equivFin _

noncomputable def graphNumberedBasis {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (label : Fin q → Bool) : Fin (Fintype.card (ColouredConfig G)) → Reg (compilerQubits n q degree) :=
  fun s => graphEncode n q degree ((graphNumbering G).symm s).val label

noncomputable def graphNumberedReference {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X : Matrix (ColouredConfig G × Fin r) (ColouredConfig G × Fin r) ℂ) :
    Matrix (Fin (Fintype.card (ColouredConfig G)) × Fin r) (Fin (Fintype.card (ColouredConfig G)) × Fin r) ℂ :=
  Matrix.reindex ((graphNumbering G).prodCongr (Equiv.refl (Fin r)))
    ((graphNumbering G).prodCongr (Equiv.refl (Fin r))) X

theorem graphNumberedBasis_injective {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (label : Fin q → Bool) : Function.Injective (graphNumberedBasis G q degree label) := by
  intro s t h
  have hp : ((((graphNumbering G).symm s).val, label) : SpinConfig n × (Fin q → Bool)) =
      (((graphNumbering G).symm t).val, label) := graphEncode_injective n q degree h
  have hv := congrArg Prod.fst hp
  apply (graphNumbering G).symm.injective
  exact Subtype.ext hv

/-- The actual clean output has zero label, flag and every reserved work bit.
These are derived facts, not premises supplied by the caller of retry. -/
theorem graphNumberedBasis_clean {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) :
    (∀ s i, graphNumberedBasis G q degree (fun _ => false) s (compilerLabelWire n q degree i) = false) ∧
    (∀ s, graphNumberedBasis G q degree (fun _ => false) s (compilerFlag n q degree) = false) ∧
    (∀ s w, w ∈ compilerWork n q degree → graphNumberedBasis G q degree (fun _ => false) s w = false) := by
  refine ⟨fun s i => graphEncode_label n q degree _ _ i, ?_, ?_⟩
  · intro s
    apply graphEncode_aux <;> dsimp [compilerFlag, graphLabelStart] <;> omega
  · intro s w hw
    exact graphEncode_work_clean n q degree _ _ w hw

theorem graphRawFrame_numbered {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (label : Fin q → Bool)
    (X : Matrix (ColouredConfig G × Fin r) (ColouredConfig G × Fin r) ℂ) :
    graphRawFrame G q degree label label X =
      labelRawFrame (graphNumberedBasis G q degree label) (graphNumberedReference G X) := by
  unfold graphRawFrame labelRawFrame
  simp_rw [← Equiv.sum_comp (graphNumbering G).symm]
  rfl

theorem graphNumberedReference_traceNorm {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X : Matrix (ColouredConfig G × Fin r) (ColouredConfig G × Fin r) ℂ) :
    Matrix.traceNorm (graphNumberedReference G X) = Matrix.traceNorm X :=
  diamond_traceNorm_reindex _ X

/-- Actual graph clean-frame norm transport, including arbitrary complex
system/reference inputs and zero reference dimension. -/
theorem graphRawFrame_traceNorm {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (label : Fin q → Bool)
    (X : Matrix (ColouredConfig G × Fin r) (ColouredConfig G × Fin r) ℂ) :
    Matrix.traceNorm (graphRawFrame G q degree label label X) = Matrix.traceNorm X := by
  rw [graphRawFrame_numbered, labelRawFrame_traceNorm _ (graphNumberedBasis_injective G q degree label),
    graphNumberedReference_traceNorm]

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
