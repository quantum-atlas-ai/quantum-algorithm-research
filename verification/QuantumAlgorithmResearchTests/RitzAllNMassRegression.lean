import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassFreshDAccess
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassFreshJAccess
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding

/-! Independent complete-type consumers of the all-N mass-weighted family.
Literal fine-label packing and a new polynomial/factory bound are not asserted. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Regression.AllNMass
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1MassAmplitudeProgram q1NodalDirectEntryProgram
  q1NodalNewNodeEntryProgram q1NodalGreenEntryPrefix q1CosWordProgram

private theorem complete_exact_corner :
    ∀ (N : ℕ) [NeZero N] (p : ℕ),
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1MassFreshGeneralFrame N p) ∧
    Qatlib.Concepts.Execution.WorkspaceCP.compress (q1MassFreshGeneralFrame N p)
      (reflectionProgramMatrix (q1MassFreshGeneralSteps N p)) (q1MassFreshGeneralFrame N p)=
      q1MassFreshMeanDiagonal N (p+6) *
        Qatlib.Concepts.Execution.WorkspaceCP.compress (q1NodalDirectFrequencyFrame N (p+1))
          (reflectionProgramMatrix (q1NodalDirectFrequencySteps N (p+1)))
          (q1NodalDirectFrequencyFrame N (p+1)) * q1MassFreshMeanDiagonal N (p+6) :=
  q1_mass_fresh_D_exact_corner_all_sizes

private theorem complete_all_sizes_access :
    ∀ (N : ℕ) [NeZero N] (p : ℕ),
    let r := p+6
    let m := q1MassAmplitudeThresholdBits r
    let C := q1MassAmplitudeNodeBound N r
    let gs := q1MassFreshGeneralSteps N p
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassFreshGeneralTarget N) (reflectionProgramMatrix gs)
      (q1MassFreshGeneralFrame N p) (q1MassFreshGeneralFrame N p) 128 (1/(2:ℝ)^p) ∧
    reflectionLegal gs ∧
    reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1MassFreshGeneralWidth N p)) ℂ ∧
    QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
    gs.length=2*(q1MassAmplitudeAccessSteps N r).length+
      (q1NodalDirectFrequencySteps N (p+1)).length ∧
    gs.length≤(q1NodalDirectFrequencySteps N (p+1)).length+
      2*(60*C+16*m^2+30*m+1) ∧
    q1MassFreshGeneralWidth N p=q1NodalDirectFrequencyWidth N (p+1)+
      2*((q1MassAmplitudeProgram N r).nodes+(4*m+1)) :=
  q1_mass_fresh_D_access_all_sizes

/-- The original D public contract, including its complete same-word ledger. -/
private theorem complete_old_D_access :
    ∀ n p : ℕ,
    let r := p+6
    let m := q1MassAmplitudeThresholdBits r
    let C := q1MassAmplitudeNodeBound (2^n) r
    let gs := q1MassFreshDSteps n p
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassFreshDTarget n) (reflectionProgramMatrix gs)
      (q1MassFreshDFrame n p) (q1MassFreshDFrame n p) 128 (1/(2:ℝ)^p) ∧
    reflectionLegal gs ∧
    reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1MassFreshDWidth n p)) ℂ ∧
    QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
    gs.length=2*(q1MassAmplitudeAccessSteps (2^n) r).length+
      (q1NodalDirectAccessFrequencySteps n (p+1)).length ∧
    gs.length≤(q1NodalDirectAccessFrequencySteps n (p+1)).length+
      2*(60*C+16*m^2+30*m+1) ∧
    q1MassFreshDWidth n p=q1NodalDirectAccessWidth n (p+1)+
      2*((q1MassAmplitudeProgram (2^n) r).nodes+(4*m+1)) :=
  q1_mass_fresh_D_access

/-- The J sibling retains its separate rectangular domain, one bank and phases. -/
private theorem complete_old_J_access :
    ∀ n p : ℕ,
    let r := p+4
    let m := q1MassAmplitudeThresholdBits r
    let C := q1MassAmplitudeNodeBound (2^n) r
    let gs := q1MassFreshJSteps n p
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassFreshJTarget n) (reflectionProgramMatrix gs)
      (q1MassFreshJFamilyFrame n p) (q1MassFreshJRightFrame n p) 128 (1/(2:ℝ)^p) ∧
    reflectionLegal gs ∧
    reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1MassFreshJWidth n p)) ℂ ∧
    QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
    gs.length=(q1NodalNewNodeAccessCoarseAdjointSteps n (p+1)).length+
      (q1NodalNewNodeAccessPhaseSteps n (p+1)).length+
      (q1NodalNewNodeAccessFrequencySteps n (p+1)).length+
      (q1MassAmplitudeAccessSteps (2^n) r).length ∧
    gs.length≤(q1MassFreshJOldSteps n p).length+60*C+16*m^2+30*m+1 ∧
    q1MassFreshJWidth n p=q1NodalNewNodeAccessWidth n (p+1)+
      ((q1MassAmplitudeProgram (2^n) r).nodes+(4*m+1)) :=
  q1_mass_fresh_J_access

private theorem complete_old_DJ_corners :
    ∀ n p : ℕ,
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1MassFreshDFrame n p) ∧
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1MassFreshJFamilyFrame n p) ∧
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1MassFreshJRightFrame n p) ∧
    Qatlib.Concepts.Execution.WorkspaceCP.compress (q1MassFreshDFrame n p)
      (reflectionProgramMatrix (q1MassFreshDSteps n p)) (q1MassFreshDFrame n p)=
      q1MassFreshMeanDiagonal (2^n) (p+6) *
        Qatlib.Concepts.Execution.WorkspaceCP.compress (q1NodalDirectAccessFamilyFrame n (p+1))
          (reflectionProgramMatrix (q1NodalDirectAccessFrequencySteps n (p+1)))
          (q1NodalDirectAccessFamilyFrame n (p+1)) *
        q1MassFreshMeanDiagonal (2^n) (p+6) ∧
    Qatlib.Concepts.Execution.WorkspaceCP.compress (q1MassFreshJFamilyFrame n p)
      (reflectionProgramMatrix (q1MassFreshJSteps n p)) (q1MassFreshJRightFrame n p)=
      q1MassFreshMeanDiagonal (2^n) (p+4) *
        Qatlib.Concepts.Execution.WorkspaceCP.compress (q1NodalNewNodeAccessFamilyFrame n (p+1))
          (reflectionProgramMatrix (q1MassFreshJOldSteps n p))
          (q1NodalNewNodeAccessRightFrame n (p+1)) :=
  q1_mass_fresh_exact_corners

example (n p : ℕ) :
    q1MassFreshGeneralSteps (2^n) p=q1MassFreshDSteps n p ∧
      q1MassFreshGeneralFrame (2^n) p=q1MassFreshDFrame n p ∧
      q1MassFreshGeneralTarget (2^n)=q1MassFreshDTarget n :=
  ⟨rfl,rfl,rfl⟩

example (p : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassFreshGeneralTarget 3)
      (reflectionProgramMatrix (q1MassFreshGeneralSteps 3 p))
      (q1MassFreshGeneralFrame 3 p) (q1MassFreshGeneralFrame 3 p)
      128 (1/(2:ℝ)^p) :=
  (q1_mass_fresh_D_access_all_sizes 3 p).1

example (p : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassFreshGeneralTarget 5)
      (reflectionProgramMatrix (q1MassFreshGeneralSteps 5 p))
      (q1MassFreshGeneralFrame 5 p) (q1MassFreshGeneralFrame 5 p)
      128 (1/(2:ℝ)^p) :=
  (q1_mass_fresh_D_access_all_sizes 5 p).1

example :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassFreshGeneralTarget 3)
      (reflectionProgramMatrix (q1MassFreshGeneralSteps 3 0))
      (q1MassFreshGeneralFrame 3 0) (q1MassFreshGeneralFrame 3 0) 128 1 := by
  simpa only [pow_zero,div_one] using (q1_mass_fresh_D_access_all_sizes 3 0).1

private theorem mass_target_entry (N : ℕ) [NeZero N] (i j : Q1AliasCoords N) :
    q1MassFreshGeneralTarget N i j=
      (q1MassAmplitude N i.2 i.1 : ℂ)*q1NodalRationalRitzFamily N i j*
        (q1MassAmplitude N j.2 j.1 : ℂ) := by
  simp only [q1MassFreshGeneralTarget,q1MassAmplitudeFamily,
    Matrix.diagonal_mul,Matrix.mul_diagonal]

/-- Mass weighting changes the three zero-coarse details, but deletes only
its fine constant. No correct numerical corner is supplied as a premise. -/
private theorem mass_zero_details :
    q1MassFreshGeneralTarget 1 ((0,0),(0,0)) ((0,0),(0,0))=0 ∧
    q1MassFreshGeneralTarget 1 ((0,1),(0,0)) ((0,1),(0,0))=(1/12:ℂ) ∧
    q1MassFreshGeneralTarget 1 ((1,0),(0,0)) ((1,0),(0,0))=(1/12:ℂ) ∧
    q1MassFreshGeneralTarget 1 ((1,1),(0,0)) ((1,1),(0,0))=(1/24:ℂ) := by
  have hs : (Real.sqrt 3 : ℂ)^2=3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  refine ⟨?_,?_,?_,?_⟩
  all_goals norm_num [mass_target_entry,q1MassAmplitude,q1NodalSignedCos,q1AliasCos,
    q1NodalRationalRitzFamily,q1NodalRationalRitzBlock,q1NodalRitzZeroBlock2D,
    Matrix.blockDiagonal_apply]
  all_goals ring_nf
  all_goals norm_num [hs]

example (p : ℕ) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassFreshGeneralTarget 1)
      (reflectionProgramMatrix (q1MassFreshGeneralSteps 1 p))
      (q1MassFreshGeneralFrame 1 p) (q1MassFreshGeneralFrame 1 p)
      128 (1/(2:ℝ)^p) ∧
    q1MassFreshGeneralTarget 1 ((0,1),(0,0)) ((0,1),(0,0))=(1/12:ℂ) ∧
    q1MassFreshGeneralTarget 1 ((1,0),(0,0)) ((1,0),(0,0))=(1/12:ℂ) ∧
    q1MassFreshGeneralTarget 1 ((1,1),(0,0)) ((1,1),(0,0))=(1/24:ℂ) :=
  ⟨(q1_mass_fresh_D_access_all_sizes 1 p).1,mass_zero_details.2⟩

private theorem old_input_le (N p : ℕ) :
    2*N.size+4≤q1NodalDirectFrequencyWidth N (p+1) := by
  dsimp only [q1NodalDirectFrequencyWidth,q1ComputedMeanWires,q1FrequencyRitzInputWidth]
  omega

/-- Arbitrary dirty input contents are retained by each actual mass word. -/
example (N p : ℕ) (bank : Fin 2) (x y : Reg (q1MassFreshGeneralWidth N p))
    (h : ∃ i : Fin (q1MassAmplitudeAccessWidth N (p+6)),
      i.val<2*N.size+2 ∧
        x (q1MassFreshGeneralMassMap N p bank i)≠y (q1MassFreshGeneralMassMap N p bank i)) :
    reflectionProgramMatrix (q1MassFreshGeneralMassSteps N p bank) x y=0 :=
  (q1_mass_fresh_whole_word N (p+6) (q1NodalDirectFrequencyWidth N (p+1)) 2
    (old_input_le N p) bank).2.1 x y h

/-- No root call acts on any old failure-work wire. -/
example (N p : ℕ) (bank : Fin 2) (j : Fin (q1NodalDirectFrequencyWidth N (p+1)))
    (hj : 2*N.size+4≤j.val) :
    ¬∃ i : Fin (q1MassAmplitudeAccessWidth N (p+6)),
      (q1MassFreshGeneralMassMap N p bank i).val=j.val :=
  (q1_mass_fresh_whole_word N (p+6) (q1NodalDirectFrequencyWidth N (p+1)) 2
    (old_input_le N p) bank).2.2.2.1 j hj

/-- Distinct auxiliary banks are an actual wire fact for these emitted calls. -/
example (N p : ℕ) (i j : Fin (q1MassAmplitudeAccessWidth N (p+6)))
    (hi : 2*N.size+2 ≤ i.val) (hj : 2*N.size+2 ≤ j.val) :
    q1MassFreshGeneralMassMap N p 0 i≠q1MassFreshGeneralMassMap N p 1 j :=
  (q1_mass_fresh_whole_word N (p+6) (q1NodalDirectFrequencyWidth N (p+1)) 2
    (old_input_le N p) (0 : Fin 2)).2.2.2.2 1 (by decide) i j hi hj

#print axioms q1_mass_fresh_D_exact_corner_all_sizes
#print axioms q1_mass_fresh_D_access_all_sizes
#print axioms q1_mass_fresh_exact_corners
#print axioms q1_mass_fresh_D_access
#print axioms q1_mass_fresh_J_access
#print axioms q1_mass_fresh_whole_word
end QuantumAlgorithmResearch.RitzQuantumAccess.Regression.AllNMass
