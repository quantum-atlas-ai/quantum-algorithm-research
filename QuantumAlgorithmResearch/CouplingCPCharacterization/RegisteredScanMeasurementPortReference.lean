import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanMeasurementPort
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! The actual selective measurement's CQ output on arbitrary references.
Each reference block uses the existing program-generated instrument's CQ
channel. No positivity, normalization or positive-outcome-mass premise is
needed. A reference of dimension zero is included. This is not a native
control transfer, nor a fine measurement followed by outcome coarsening. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanMeasurementPortReference
set_option autoImplicit false
namespace P
export RegisteredScanMeasurementPort (program index index_injective instrument projector branch_eq)
end P
variable {N r : ℕ}

noncomputable def referenceCQ (w : Fin N)
    (X : Matrix (Fin (2^N) × Fin r) (Fin (2^N) × Fin r) ℂ) :
    Matrix ((Fin (2^N) × Fin r) × Fin 2) ((Fin (2^N) × Fin r) × Fin 2) ℂ :=
  fun x y => (P.instrument w).toCQChannel.map
    (fun i j => X (i,x.1.2) (j,y.1.2))
    (x.1.1,P.index w x.2) (y.1.1,P.index w y.2)

/-- The diagonal classical block keeps the whole joint branch, rather than
only its mass or its reduced system state. -/
theorem diagonal (w : Fin N)
    (X : Matrix (Fin (2^N) × Fin r) (Fin (2^N) × Fin r) ℂ)
    (o : Fin 2) (x y : Fin (2^N) × Fin r) :
    referenceCQ w X (x,o) (y,o) =
      tensorLeft ((P.instrument w).branch (P.index w o)) X x y := by
  exact (P.instrument w).toCQChannel_block
    (fun i j => X (i,x.2) (j,y.2)) (P.index w o) x.1 y.1

theorem off_diagonal (w : Fin N)
    (X : Matrix (Fin (2^N) × Fin r) (Fin (2^N) × Fin r) ℂ)
    {o p : Fin 2} (hop : o≠p) (x y : Fin (2^N) × Fin r) :
    referenceCQ w X (x,o) (y,p) = 0 := by
  exact (P.instrument w).toCQChannel_off_diagonal
    (fun i j => X (i,x.2) (j,y.2))
    (fun h => hop (P.index_injective w h)) x.1 y.1

/-- The actual program branch preserves exactly the entries in the selected
wire fiber. In particular it preserves coherences within that fiber. -/
theorem branch_entry (w : Fin N) (o : Fin 2) (X : Operator (2^N))
    (i j : Fin (2^N)) :
    (P.instrument w).branch (P.index w o) X i j =
      if FixedAngle.labelReadWire w ((bitVecEquiv N).symm i)=o ∧
          FixedAngle.labelReadWire w ((bitVecEquiv N).symm j)=o
      then X i j else 0 := by
  rw [P.branch_eq,conjBranch_apply]
  simp only [P.projector,Projector,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases hi : FixedAngle.labelReadWire w ((bitVecEquiv N).symm i)=o <;>
    by_cases hj : FixedAngle.labelReadWire w ((bitVecEquiv N).symm j)=o <;>
    simp [hi,hj]

/-- Full raw/reference/classical matrix entries, including the mutually
exclusive outcome blocks, are determined by the actual selective program. -/
theorem entry (w : Fin N)
    (X : Matrix (Fin (2^N) × Fin r) (Fin (2^N) × Fin r) ℂ)
    (o p : Fin 2) (i j : Fin (2^N)) (a b : Fin r) :
    referenceCQ w X ((i,a),o) ((j,b),p) =
      if o=p then
        if FixedAngle.labelReadWire w ((bitVecEquiv N).symm i)=o ∧
            FixedAngle.labelReadWire w ((bitVecEquiv N).symm j)=o
        then X (i,a) (j,b) else 0
      else 0 := by
  by_cases h : o=p
  · subst p
    rw [diagonal]
    simpa only [tensorLeft,if_pos rfl,ite_true] using
      branch_entry w o (fun x y => X (x,a) (y,b)) i j
  · rw [off_diagonal w X h]
    simp only [if_neg h]

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanMeasurementPortReference
