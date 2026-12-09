import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalGreenEntryData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalQFTData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReducedTransferData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! This defines one actual
computed-mean/QFT word for the original reduced Green. It contains no proof.
The actual scalar already contains q1RitzMeshScale, so its final normalization
and error do not receive a second mesh-scale factor. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false

abbrev q1NodalGreenAccessProgram (n p : ℕ) :
    BooleanDAGWord (2*(2^n).size+2) (q1NodalGreenEntryThresholdBits p) :=
  q1NodalGreenEntryProgram (2^n) p

def q1NodalGreenAccessWidth (n p : ℕ) : ℕ :=
  q1ComputedMeanWires (q1NodalGreenAccessProgram n p)

/-- The two padded high frequency bits remain zero. Each highest logical
Fourier bit is the actual alias bit at 2*N.size or 2*N.size+1; no old
row/column tail registers or +2/+3 offset are present. -/
def q1NodalGreenAccessDataWires (n p : ℕ) :
    Fin (q1NodalQFTWidth n) ↪ Fin (q1NodalGreenAccessWidth n p) where
  toFun i :=
    if i.val=n then ⟨2*(2^n).size,by
      dsimp only [q1NodalGreenAccessWidth,q1ComputedMeanWires,
        q1NodalGreenInputWidth]
      omega⟩
    else if i.val=2*n+1 then ⟨2*(2^n).size+1,by
      dsimp only [q1NodalGreenAccessWidth,q1ComputedMeanWires,
        q1NodalGreenInputWidth]
      omega⟩
    else ⟨i.val,by
      have hi := i.isLt
      dsimp only [q1NodalQFTWidth] at hi
      dsimp only [q1NodalGreenAccessWidth,q1ComputedMeanWires,
        q1NodalGreenInputWidth]
      have hs : (2^n).size=n+1 := Nat.size_pow
      omega⟩
  inj' := by
    intro i j h
    have hv := congrArg Fin.val h
    have hi := i.isLt
    have hj := j.isLt
    dsimp only [q1NodalQFTWidth] at hi hj
    dsimp only at hv
    have hs : (2^n).size=n+1 := Nat.size_pow
    split_ifs at hv <;> dsimp only at hv <;> apply Fin.ext <;> omega

/-- The actual computed-mean input frame restricted to original alias labels.
This target-independent port retains both padded frequency high bits at zero. -/
noncomputable def q1NodalGreenAccessFamilyFrame (n p : ℕ) :
    Matrix (Reg (q1NodalGreenAccessWidth n p)) (Q1AliasCoords (2^n)) ℂ :=
  let P : BooleanDAGWord (2*((2:ℕ)^n).size+2) (q1NodalGreenEntryThresholdBits p) :=
    q1NodalGreenAccessProgram n p
  show Matrix (Reg (q1ComputedMeanWires P)) (Q1AliasCoords ((2:ℕ)^n)) ℂ from
    (q1ComputedMeanFrame P).submatrix id
      (fun a : Q1AliasCoords ((2:ℕ)^n) =>
        q1NodalGreenInput ((2:ℕ)^n) a.2.1 a.2.2 a.1)

noncomputable def q1NodalGreenAccessNodeFrame (n p : ℕ) :
    Matrix (Reg (q1NodalGreenAccessWidth n p)) (Fin (2*2^n) × Fin (2*2^n)) ℂ :=
  q1NodalQFTLiftNodeFrame n (q1NodalGreenAccessDataWires n p) (fun _ => false)

/-- Direct diagonal mean: no entry-matrix row preparation or SWAP wrapper. -/
noncomputable def q1NodalGreenAccessFrequencySteps (n p : ℕ) :
    List (ReflectionGate (q1NodalGreenAccessWidth n p)) :=
  q1ComputedMeanSteps (q1NodalGreenAccessProgram n p)

/-- Chronological paid inverse QFT, actual arithmetic/mean/uncompute, then
paid positive QFT, all at the same literal physical wire placement. -/
noncomputable def q1NodalGreenAccessSteps (n p : ℕ) :
    List (ReflectionGate (q1NodalGreenAccessWidth n p)) :=
  q1NodalQFTLiftAdjointSteps n (q1NodalGreenAccessDataWires n p) ++
    q1NodalGreenAccessFrequencySteps n p ++
      q1NodalQFTLiftSteps n (q1NodalGreenAccessDataWires n p)

end QuantumAlgorithmResearch.RitzQuantumAccess
