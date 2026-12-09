import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonOffsetGeometry
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Mathlib.LinearAlgebra.Matrix.Block
import Qatlib.Concepts.BlockEncoding.EncodingCore.PrepareUnitary
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality

/-! # Higher-rank Poisson blocks in the original data space
The active n+1 coordinates carry the coherent offset. The r dormant coordinates
are accepted by the target projector and fixed by the phase oracle. A known
relabeling identifies this direct sum with the original basis; it is not a
free controlled-oracle operation. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
variable {I : Type*} [Fintype I] [DecidableEq I] {n r : ℕ}
noncomputable def poissonBlockGate (e : (Fin (n+1) ⊕ Fin r) ≃ I)
    (A : Operator (n+1)) : Matrix I I ℂ :=
  relabelGate e (Matrix.fromBlocks A 0 0 (1 : Operator r))
noncomputable def poissonBlockState (e : (Fin (n+1) ⊕ Fin r) ≃ I)
    (x : Qatlib.Foundations.PureStateMath.QState (Fin (n+1))) : Qatlib.Foundations.PureStateMath.QState I :=
  relabelState e (Sum.elim x (fun _ => 0))
def poissonBlockSelector (e : (Fin (n+1) ⊕ Fin r) ≃ I) : I → Option (Fin n) :=
  fun i => Sum.elim (poissonOffsetSelector n) (fun _ => none) (e.symm i)
noncomputable def poissonBlockPreparation (e : (Fin (n+1) ⊕ Fin r) ≃ I)
    (m : ℝ) (v : Qatlib.Foundations.PureStateMath.QState I) : Matrix I I ℂ :=
  Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare (poissonBlockState e (poissonOffsetAnchor n m)) (e (.inl 0)) *
    (Qatlib.Concepts.BlockEncoding.EncodingCore.complexPrepare v (e (.inl 0))).conjTranspose
noncomputable def poissonBlockAmplitude (Pi : Matrix I I ℂ)
    (v : Qatlib.Foundations.PureStateMath.QState I) (U : Matrix I I ℂ) : ℝ :=
  Real.sqrt (branchMass (ApplyGate Pi (ApplyGate U v)))
end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
