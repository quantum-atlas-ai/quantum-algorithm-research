module

public import QuantumAlgorithmResearch.MultivarNorm.JointPackingData
public import QuantumAlgorithmResearch.MultivarNorm.ResponsePortData
public import QuantumAlgorithmResearch.MultivarNorm.FeedbackMacroData

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA

/-! # The emitted original-query word of the certificate-conditioned construction -/
namespace QuantumAlgorithmResearch.MultivarNorm


/-- All fixed instructions are selected from numerical data before the raw oracle. -/
noncomputable def packingFeedbackWord {Aux X J S : Type}
    [_unusedFintypeAux : Fintype Aux] [DecidableEq Aux] [Fintype X] [_unusedDecidableEqX : DecidableEq X]
    [Fintype S] [DecidableEq S]
    (Jnum : Matrix Aux (X ⊕ Unit) ℂ) (Sc : Matrix Aux X ℂ)
    (H : List J → EuclideanSpace ℂ X) (degree : ℕ)
    (Dgate Pgate : Matrix (Aux ⊕ Aux) (Aux ⊕ Aux) ℂ) :
    List (AdjointStep ((Aux ⊕ Aux) × S)) :=
  feedbackExpandWord (oneQuerySignalWord (S := S) Dgate Pgate)
    (feedbackCircuit (responseFeedbackPorts S
      (oneQueryClean (packingStateFrame Jnum)) (oneQueryClean Sc) H degree))

end QuantumAlgorithmResearch.MultivarNorm
