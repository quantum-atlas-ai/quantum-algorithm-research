import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurPhaseClean
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurPhaseResources
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdder
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/- Independent strict consumers for the same actual internal phase word.
No producer-size padding, external control, physical loader or column PREP
completion is claimed by this phase-only consumer. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped Classical
set_option autoImplicit false

private theorem expected_word_length : ∀ n : ℕ,
    (q1ShiftedSchurPhaseSteps n).length=12*n+3 := q1_shifted_schur_phase_length

private theorem expected_actual_resources : ∀ n : ℕ,
    let gs := q1ShiftedSchurPhaseSteps n
    reflectionLegal gs ∧
      reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1NodalNewNodePhaseWidth n)) ℂ ∧
      QueryCount (reflectionCompile gs)=0 ∧
      GateCount (reflectionCompile gs)=12*n+3 ∧
      q1NodalNewNodePhaseWidth n=2*n+2 := q1_shifted_schur_phase_resources

private theorem expected_actual_middle_adjoint : ∀ (n : ℕ)
    (x : Reg (q1NodalNewNodePhaseWidth n)),
    Run 1 (reflectionCompile (reflectionAdjoint (q1NodalNewNodePhaseSteps n))) (Qatlib.Foundations.PureStateMath.Ket x) =
      star (q1NodalNewNodePhaseRawValue n x) • Qatlib.Foundations.PureStateMath.Ket x := q1_shifted_schur_middle_adjoint_raw

private theorem expected_actual_raw_run : ∀ (n : ℕ)
    (x : Reg (q1NodalNewNodePhaseWidth n)),
    Run 1 (reflectionCompile (q1ShiftedSchurPhaseSteps n)) (Qatlib.Foundations.PureStateMath.Ket x) =
      (star (q1NodalNewNodePhaseRawValue n (q1ShiftedSchurPreparedBasis n x)) *
        (if x (q1NodalNewNodePhaseParityWire n 1) then Complex.I else 1)) • Qatlib.Foundations.PureStateMath.Ket x :=
  q1_shifted_schur_phase_raw_run

private theorem expected_clean_readback : ∀ (n : ℕ) (k : Reg n) (tag : Reg 2),
    let y := q1ShiftedSchurPreparedBasis n (q1ShiftedSchurPhaseInput n k tag)
    q1NodalNewNodePhaseFrequency n y 0=k ∧
    q1NodalNewNodePhaseFrequency n y 1=k ∧
    q1NodalNewNodePhaseParity n y 0=tag 0 ∧
    q1NodalNewNodePhaseParity n y 1= (tag 1 ^^ tag 0) :=
  q1_shifted_schur_prepared_clean_readback

private theorem expected_clean_run : ∀ (n : ℕ) (k : Reg n) (b0 b1 : Bool),
    let tag : Reg 2 := ![b0,b1]
    let x := q1ShiftedSchurPhaseInput n k tag
    let w := Complex.exp (((Real.pi/(2:ℝ)^n*(booleanWordLSBValue n k : ℝ) : ℝ) : ℂ)*Complex.I)
    Run 1 (reflectionCompile (q1ShiftedSchurPhaseSteps n)) (Qatlib.Foundations.PureStateMath.Ket x) =
      (if b1 then Complex.I*w else if b0 then w^2 else 1) • Qatlib.Foundations.PureStateMath.Ket x :=
  q1_shifted_schur_phase_clean_run

-- Definition-level word identity fixes actual gate order, target bit and
-- use of a genuine adjoint. It prevents silently swapping tag semantics.
example (n : ℕ) : q1ShiftedSchurPhaseSteps n =
    q1ShiftedSchurPhaseCopySteps n ++ q1ShiftedSchurPhaseTagSteps n ++
    reflectionAdjoint (q1NodalNewNodePhaseSteps n) ++ q1ShiftedSchurPhaseTagSteps n ++
    reflectionAdjoint (q1ShiftedSchurPhaseCopySteps n) ++
      [.inl (q1NodalNewNodePhaseParityWire n 1,Rz (Real.pi/2))] := rfl

example (n : ℕ) : q1ShiftedSchurPhaseTagSteps n =
    [.inr (q1NodalNewNodePhaseParityWire n 0,q1NodalNewNodePhaseParityWire n 1)] := rfl

-- Complete raw execution preserves the entire actual basis x, including
-- arbitrary dirty copy scratch. Its phase remains the actual prepared raw
-- phase, rather than being falsely identified with the clean-column formula.
example (n : ℕ) (x : Reg (q1NodalNewNodePhaseWidth n)) :
    Run (1 : Matrix (Reg (q1NodalNewNodePhaseWidth n))
      (Reg (q1NodalNewNodePhaseWidth n)) ℂ)
      (reflectionCompile (q1ShiftedSchurPhaseSteps n)) (Qatlib.Foundations.PureStateMath.Ket x) =
      (star (q1NodalNewNodePhaseRawValue n ((q1ShiftedSchurPreparePairs n).foldl
        (fun s p => Function.update s p.2 (s p.2 ^^ s p.1)) x)) *
        (if x (q1NodalNewNodePhaseParityWire n 1) then Complex.I else 1)) • Qatlib.Foundations.PureStateMath.Ket x :=
  q1_shifted_schur_phase_raw_run n x

-- Query/gate counts refer to this very word, not an unexecuted diagonal macro.
example (n : ℕ) : QueryCount (reflectionCompile (q1ShiftedSchurPhaseSteps n))=0 ∧
    GateCount (reflectionCompile (q1ShiftedSchurPhaseSteps n))=12*n+3 := by
  exact ⟨queryCount_reflectionCompile _,
    (gateCount_reflectionCompile _).trans (q1_shifted_schur_phase_length n)⟩

-- Independent legality/complete-resource consumer of the explicit word.
-- This does not assume a supplied unitary or count an entire phase as one gate.
example (n : ℕ) : reflectionLegal (q1ShiftedSchurPhaseSteps n) ∧
    reflectionProgramMatrix (q1ShiftedSchurPhaseSteps n) ∈
      Matrix.unitaryGroup (Reg (q1NodalNewNodePhaseWidth n)) ℂ ∧
    QueryCount (reflectionCompile (q1ShiftedSchurPhaseSteps n))=0 ∧
    GateCount (reflectionCompile (q1ShiftedSchurPhaseSteps n))=12*n+3 := by
  have hc : reflectionLegal (q1ShiftedSchurPhaseCopySteps n) := by
    intro g hg
    unfold q1ShiftedSchurPhaseCopySteps at hg
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
    change q1NodalNewNodePhaseFrequencyWire n 0 j ≠
      q1NodalNewNodePhaseFrequencyWire n 1 j
    intro h
    have hv := congrArg Fin.val h
    dsimp [q1NodalNewNodePhaseFrequencyWire] at hv
    have := j.isLt
    omega
  have ht : reflectionLegal (q1ShiftedSchurPhaseTagSteps n) := by
    intro g hg
    have he := List.mem_singleton.mp hg
    subst g
    change q1NodalNewNodePhaseParityWire n 0 ≠ q1NodalNewNodePhaseParityWire n 1
    intro h
    have hv := congrArg Fin.val h
    dsimp [q1NodalNewNodePhaseParityWire] at hv
    omega
  have hf : reflectionLegal
      [.inl (q1NodalNewNodePhaseParityWire n 1,Rz (Real.pi/2))] := by
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact rz_unitary _
  have ha := reflectionAdjoint_legal _ (q1_nodal_new_node_phase_resources.1 n).1
  have hi := reflectionAdjoint_legal _ hc
  have hl : reflectionLegal (q1ShiftedSchurPhaseSteps n) := by
    simp only [q1ShiftedSchurPhaseSteps,reflectionLegal_append,hc,ht,hf,ha,hi,and_self]
  exact ⟨hl,reflectionProgramMatrix_unitary _ hl,queryCount_reflectionCompile _,
    (gateCount_reflectionCompile _).trans (q1_shifted_schur_phase_length n)⟩

example : (q1ShiftedSchurPhaseSteps 0).length=3 := by
  simpa using q1_shifted_schur_phase_length 0

-- At n0, the two tag CNOTs remain charged even though they cancel. The
-- final high-tag Rz is still diag(1,i), so endpoint and difference differ.
example (b0 b1 : Bool) :
    let k : Reg 0 := fun j => Fin.elim0 j
    let x := q1ShiftedSchurPhaseInput 0 k (![b0,b1] : Reg 2)
    Run 1 (reflectionCompile (q1ShiftedSchurPhaseSteps 0)) (Qatlib.Foundations.PureStateMath.Ket x) =
      (if b1 then Complex.I else 1) • Qatlib.Foundations.PureStateMath.Ket x := by
  have h := q1_shifted_schur_phase_clean_run 0 (fun j => Fin.elim0 j) b0 b1
  simpa [boolean_word_lsb_value] using h

-- Generic actual-Run consumers of all natural tags, in low-bit/high-bit
-- ordering. Tag11 receives the unitary extension i*w as tag10 does.
example (n : ℕ) (k : Reg n) :
    let x := q1ShiftedSchurPhaseInput n k (![false,false] : Reg 2)
    Run 1 (reflectionCompile (q1ShiftedSchurPhaseSteps n)) (Qatlib.Foundations.PureStateMath.Ket x)=Qatlib.Foundations.PureStateMath.Ket x := by
  simpa using q1_shifted_schur_phase_clean_run n k false false

example (n : ℕ) (k : Reg n) :
    let x := q1ShiftedSchurPhaseInput n k (![true,false] : Reg 2)
    let w := Complex.exp (((Real.pi/(2:ℝ)^n*(booleanWordLSBValue n k : ℝ) : ℝ) : ℂ)*Complex.I)
    Run 1 (reflectionCompile (q1ShiftedSchurPhaseSteps n)) (Qatlib.Foundations.PureStateMath.Ket x)=w^2 • Qatlib.Foundations.PureStateMath.Ket x := by
  simpa using q1_shifted_schur_phase_clean_run n k true false

example (n : ℕ) (k : Reg n) :
    let x := q1ShiftedSchurPhaseInput n k (![false,true] : Reg 2)
    let w := Complex.exp (((Real.pi/(2:ℝ)^n*(booleanWordLSBValue n k : ℝ) : ℝ) : ℂ)*Complex.I)
    Run 1 (reflectionCompile (q1ShiftedSchurPhaseSteps n)) (Qatlib.Foundations.PureStateMath.Ket x)=(Complex.I*w) • Qatlib.Foundations.PureStateMath.Ket x := by
  simpa using q1_shifted_schur_phase_clean_run n k false true

example (n : ℕ) (k : Reg n) :
    let x := q1ShiftedSchurPhaseInput n k (![true,true] : Reg 2)
    let w := Complex.exp (((Real.pi/(2:ℝ)^n*(booleanWordLSBValue n k : ℝ) : ℝ) : ℂ)*Complex.I)
    Run 1 (reflectionCompile (q1ShiftedSchurPhaseSteps n)) (Qatlib.Foundations.PureStateMath.Ket x)=(Complex.I*w) • Qatlib.Foundations.PureStateMath.Ket x := by
  simpa using q1_shifted_schur_phase_clean_run n k true true

#print axioms q1_shifted_schur_phase_length
#print axioms q1_shifted_schur_phase_resources
#print axioms q1_shifted_schur_middle_adjoint_raw
#print axioms q1_shifted_schur_phase_raw_run
#print axioms q1_shifted_schur_prepared_clean_readback
#print axioms q1_shifted_schur_phase_clean_run
end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
