import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassCoordinateLiteral
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false

private theorem check_q1_mass_coordinate_literal_alias_port :
∀ (n L : ℕ) (e : Fin (q1NodalQFTWidth n) ↪ Fin L) (s : Reg L),
    q1NodalQFTLiftNodeFrame n e s*q1MassCoordinateAliasToFine (2^n)=
      q1NodalQFTLiftAliasFrame n e s :=
  q1_mass_coordinate_literal_alias_port

-- The original alias column lands on its literal basis word, in every context.
example (n L : ℕ) (e : Fin (q1NodalQFTWidth n) ↪ Fin L) (s : Reg L)
    (a : Q1AliasCoords (2^n)) :
    (q1NodalQFTLiftNodeFrame n e s*q1MassCoordinateAliasToFine (2^n))
      (wireContextExtend e s (q1NodalQFTAliasWord n a)) a=1 := by
  rw [q1_mass_coordinate_literal_alias_port n L e s]
  simp [q1NodalQFTLiftAliasFrame,Qatlib.Foundations.PureStateMath.Ket]

example (n L : ℕ) (e : Fin (q1NodalQFTWidth n) ↪ Fin L) (s : Reg L)
    (a : Q1AliasCoords (2^n)) (x : Reg L)
    (hx : x≠wireContextExtend e s (q1NodalQFTAliasWord n a)) :
    (q1NodalQFTLiftNodeFrame n e s*q1MassCoordinateAliasToFine (2^n)) x a=0 := by
  rw [q1_mass_coordinate_literal_alias_port n L e s]
  simp [q1NodalQFTLiftAliasFrame,Qatlib.Foundations.PureStateMath.Ket,hx]

private def padded (n : ℕ) :
    Fin (q1NodalQFTWidth n) ↪ Fin (q1NodalQFTWidth n+1) :=
  ⟨Fin.castSucc,fun _ _ h => Fin.ext (congrArg (fun i : Fin (q1NodalQFTWidth n+1) => i.val) h)⟩

-- A nonzero spectator really remains present in a successful literal column.
example (n : ℕ) (a : Q1AliasCoords (2^n)) :
    let s : Reg (q1NodalQFTWidth n+1) := fun _ => true
    let x := wireContextExtend (padded n) s (q1NodalQFTAliasWord n a)
    x (Fin.last (q1NodalQFTWidth n))=true ∧
      (q1NodalQFTLiftNodeFrame n (padded n) s*
        q1MassCoordinateAliasToFine (2^n)) x a=1 := by
  dsimp only
  constructor
  · apply (wire_context_extend _ _ (padded n) (fun _ => true)).2.1
    rintro ⟨i,hi⟩
    have hv := congrArg (fun j : Fin (q1NodalQFTWidth n+1) => j.val) hi
    exact (Nat.ne_of_lt i.isLt) hv
  · rw [q1_mass_coordinate_literal_alias_port]
    simp [q1NodalQFTLiftAliasFrame,Qatlib.Foundations.PureStateMath.Ket]

-- Alias e=1 is the high frequency bit e*N+k, not physical-node parity 2*j+e.
private theorem high_alias : q1NodalAliasIndex2D 2 ((1,0),(0,0))=(2,0) := by
  ext <;> norm_num [q1NodalAliasIndex2D,q1AliasIndex,q1AliasTensorShuffle]
example : q1MassCoordinateAliasToFine 2 (2,0) ((1,0),(0,0))=1 := by
  rw [q1MassCoordinateAliasToFine,high_alias]
  norm_num
example : q1MassCoordinateAliasToFine 2 (1,0) ((1,0),(0,0))=0 := by
  rw [q1MassCoordinateAliasToFine,high_alias]
  norm_num

#print axioms q1_mass_coordinate_literal_alias_port
end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
