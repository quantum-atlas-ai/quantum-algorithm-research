import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassOriginalAccess
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassOriginalComplexity
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding

/-! Absolute dyadic accuracy for the original mass Ritz operator and new-node lift,
using the unchanged actual words at their separately truncated precisions. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1MassAmplitudeProgram q1NodalDirectEntryProgram
  q1NodalNewNodeEntryProgram q1NodalGreenEntryPrefix q1CosWordProgram

private theorem ma_D_mesh (n : ℕ) :
    q1RitzMeshScale (2^n) = 1/(2:ℝ)^(2*n+2) := by
  unfold q1RitzMeshScale
  push_cast
  have hp : (2:ℝ)^(2*n+2) = (2*(2:ℝ)^n)^2 := by
    rw [show 2*n+2=(n+1)*2 by omega,pow_mul,pow_succ]
    ring
  rw [hp]
  ring

private theorem ma_J_mesh (n : ℕ) :
    q1NodalNewNodeMesh (2^n) = 1/(2:ℝ)^(n+1) := by
  unfold q1NodalNewNodeMesh
  push_cast
  rw [pow_succ]
  ring

private theorem ma_truncated_error (e b : ℕ) :
    (1/(2:ℝ)^e)/(2:ℝ)^(b-e) ≤ 1/(2:ℝ)^b := by
  rw [div_div,←pow_add]
  have he : b ≤ e+(b-e) := by omega
  exact one_div_le_one_div_of_le (by positivity : (0:ℝ) < (2:ℝ)^b)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he)

/-- The original operators retain their literal ports and actual paid words at
absolute error 2^-b, with complete seventh-degree gate and physical-width bounds. -/
theorem q1_mass_original_access_absolute_precision :
∀ n b : ℕ,
  let pD := b-(2*n+2)
  let pJ := b-(n+1)
  let u := n+b+129
  Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicRitz2D (2^n))
    (reflectionProgramMatrix (q1MassFreshDSteps n pD))
    (q1MassOriginalDFrame n pD) (q1MassOriginalDFrame n pD)
    (128*q1RitzMeshScale (2^n)) (1/(2:ℝ)^b) ∧
  Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassNewNodeRitzLift (2^n))
    (reflectionProgramMatrix (q1MassFreshJSteps n pJ))
    (q1MassOriginalJLeftFrame n pJ) (q1MassFreshJRightFrame n pJ)
    (128*q1NodalNewNodeMesh (2^n)) (1/(2:ℝ)^b) ∧
  GateCount (reflectionCompile (q1MassFreshDSteps n pD))≤2^72*u^7 ∧
  GateCount (reflectionCompile (q1MassFreshJSteps n pJ))≤2^71*u^7 ∧
  q1MassFreshDWidth n pD≤2^67*u^7 ∧
  q1MassFreshJWidth n pJ≤2^66*u^7 := by
  intro n b
  dsimp only
  let pD := b-(2*n+2)
  let pJ := b-(n+1)
  have hpD : pD ≤ b := Nat.sub_le _ _
  have hpJ : pJ ≤ b := Nat.sub_le _ _
  have huD : (n+pD+129)^7 ≤ (n+b+129)^7 := Nat.pow_le_pow_left (by omega) 7
  have huJ : (n+pJ+129)^7 ≤ (n+b+129)^7 := Nat.pow_le_pow_left (by omega) 7
  have hrD := q1_mass_original_access_resources n pD
  have hrJ := q1_mass_original_access_resources n pJ
  dsimp only at hrD hrJ
  obtain ⟨_,_,_,_,_,_,hgD,_,hwD,_⟩ := hrD
  obtain ⟨_,_,_,_,_,_,_,hgJ,_,hwJ⟩ := hrJ
  refine ⟨?_,?_,hgD.trans (Nat.mul_le_mul_left _ huD),
    hgJ.trans (Nat.mul_le_mul_left _ huJ),hwD.trans (Nat.mul_le_mul_left _ huD),
    hwJ.trans (Nat.mul_le_mul_left _ huJ)⟩
  · apply ((q1_mass_original_access_block_encodings n pD).1).mono
    rw [ma_D_mesh]
    exact ma_truncated_error (2*n+2) b
  · apply ((q1_mass_original_access_block_encodings n pJ).2).mono
    rw [ma_J_mesh]
    exact ma_truncated_error (n+1) b

end QuantumAlgorithmResearch.RitzQuantumAccess
