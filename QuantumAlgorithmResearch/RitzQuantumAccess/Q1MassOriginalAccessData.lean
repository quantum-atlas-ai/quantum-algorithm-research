import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassFreshBankData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassCoordinateData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Literal full-frequency success labels for the same fresh-bank words.
Only columns are relabelled by the existing alias equivalence. The words below
are basis labels in zero spectator contexts; they execute no Fourier or mass
map and do not assert a loader for arbitrary physical PDE data. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false

noncomputable def q1MassOriginalDFrame (n p : ℕ) :
    Matrix (Reg (q1MassFreshDWidth n p))
      (Fin (2*2^n) × Fin (2*2^n)) ℂ :=
  (q1MassFreshDFrame n p).submatrix id (q1NodalAliasIndex2D (2^n)).symm

noncomputable def q1MassOriginalJLeftFrame (n p : ℕ) :
    Matrix (Reg (q1MassFreshJWidth n p))
      (Fin (2*2^n) × Fin (2*2^n)) ℂ :=
  (q1MassFreshJFamilyFrame n p).submatrix id
    (q1NodalAliasIndex2D (2^n)).symm

noncomputable def q1MassOriginalDWord (n p : ℕ)
    (i : Fin (2*2^n) × Fin (2*2^n)) : Reg (q1MassFreshDWidth n p) :=
  wireContextExtend (q1MassFreshDOldMap n p) (fun _ => false)
    (wireContextExtend (q1NodalDirectAccessDataWires n (p+1)) (fun _ => false)
      (q1NodalQFTNodeWord n i))

noncomputable def q1MassOriginalJLeftWord (n p : ℕ)
    (i : Fin (2*2^n) × Fin (2*2^n)) : Reg (q1MassFreshJWidth n p) :=
  wireContextExtend (q1MassFreshJOldMap n p) (fun _ => false)
    (wireContextExtend (q1NodalNewNodeAccessFineWires n (p+1)) (fun _ => false)
      (q1NodalQFTNodeWord n i))

/-- Original physical coarse/detail input with every new mass-bank bit zero. -/
noncomputable def q1MassOriginalJRightWord (n p : ℕ)
    (a : Q1NodalNewNodeCoords (2^n)) : Reg (q1MassFreshJWidth n p) :=
  wireContextExtend (q1MassFreshJOldMap n p) (fun _ => false)
    (q1NodalNewNodeAccessTupleWord n (p+1) a)

end QuantumAlgorithmResearch.RitzQuantumAccess
