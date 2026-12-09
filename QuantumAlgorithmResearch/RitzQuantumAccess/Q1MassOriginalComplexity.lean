import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassFreshDAccess
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassFreshJAccess
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassAmplitudeComplexity
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeComplexity
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

/-! Complete local gate and physical width bounds for the unchanged mass words. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false
attribute [local irreducible] q1MassAmplitudeProgram q1NodalDirectEntryProgram
  q1NodalNewNodeEntryProgram q1NodalGreenEntryPrefix q1CosWordProgram

private theorem mo_mass_aux (N r : ℕ) :
    q1MassFreshAux N r ≤ q1MassAmplitudeAccessWidth N r := by
  simp only [q1MassFreshAux,q1MassAmplitudeAccessWidth,q1ComputedMeanWires]
  omega

private theorem mo_old_D (n p : ℕ) :
    (q1NodalDirectAccessFrequencySteps n (p+1)).length ≤
      2^70*(n+p+129)^7 := by
  have h := (q1_nodal_direct_access_polynomial_resources n (p+1)).2.1
  rw [gateCount_reflectionCompile] at h
  simp only [q1NodalDirectAccessSteps,List.length_append] at h
  convert (show (q1NodalDirectAccessFrequencySteps n (p+1)).length ≤
    2^70*(n+(p+1)+128)^7 by omega) using 1

private theorem mo_old_J (n p : ℕ) :
    (q1MassFreshJOldSteps n p).length ≤ 2^70*(n+p+129)^7 := by
  have h := (q1_nodal_new_node_access_polynomial_resources n (p+1)).2.1
  rw [gateCount_reflectionCompile] at h
  simp only [q1NodalNewNodeAccessSteps,List.length_append] at h
  simp only [q1MassFreshJOldSteps,List.length_append]
  convert (show (q1NodalNewNodeAccessCoarseAdjointSteps n (p+1)).length+
    (q1NodalNewNodeAccessPhaseSteps n (p+1)).length+
    (q1NodalNewNodeAccessFrequencySteps n (p+1)).length ≤
    2^70*(n+(p+1)+128)^7 by omega) using 1

theorem q1_mass_original_access_resources :
∀ n p : ℕ,
  let u := n+p+129
  let gd := q1MassFreshDSteps n p
  let gj := q1MassFreshJSteps n p
  reflectionLegal gd ∧ reflectionLegal gj ∧
  QueryCount (reflectionCompile gd)=0 ∧ QueryCount (reflectionCompile gj)=0 ∧
  GateCount (reflectionCompile gd)=gd.length ∧
  GateCount (reflectionCompile gj)=gj.length ∧
  GateCount (reflectionCompile gd)≤2^72*u^7 ∧
  GateCount (reflectionCompile gj)≤2^71*u^7 ∧
  q1MassFreshDWidth n p≤2^67*u^7 ∧
  q1MassFreshJWidth n p≤2^66*u^7 := by
  intro n p
  dsimp only
  have hd := q1_mass_fresh_D_access n p
  have hj := q1_mass_fresh_J_access n p
  dsimp only at hd hj
  have hmd := q1_mass_amplitude_polynomial_resources n (p+1) (p+6) (by omega)
  have hmj := q1_mass_amplitude_polynomial_resources n (p+1) (p+4) (by omega)
  dsimp only at hmd hmj
  simp only [gateCount_reflectionCompile] at hmd hmj
  have hsd : n+(p+1)+128=n+p+129 := by omega
  rw [hsd] at hmd hmj
  have hod := mo_old_D n p
  have hoj := mo_old_J n p
  have hwd := (q1_nodal_direct_access_polynomial_resources n (p+1)).2.2
  have hwj := (q1_nodal_new_node_access_polynomial_resources n (p+1)).2.2
  rw [hsd] at hwd hwj
  have had := (mo_mass_aux (2^n) (p+6)).trans hmd.2.2
  have haj := (mo_mass_aux (2^n) (p+4)).trans hmj.2.2
  refine ⟨hd.2.1,hj.2.1,hd.2.2.2.1,hj.2.2.2.1,hd.2.2.2.2.1,hj.2.2.2.2.1,?_,?_,?_,?_⟩
  · rw [gateCount_reflectionCompile,hd.2.2.2.2.2.1]
    norm_num only [Nat.reducePow] at hod hmd ⊢
    omega
  · rw [gateCount_reflectionCompile,hj.2.2.2.2.2.1]
    have he : (q1MassFreshJOldSteps n p).length =
      (q1NodalNewNodeAccessCoarseAdjointSteps n (p+1)).length+
      (q1NodalNewNodeAccessPhaseSteps n (p+1)).length+
      (q1NodalNewNodeAccessFrequencySteps n (p+1)).length := by
      simp only [q1MassFreshJOldSteps,List.length_append]
    rw [←he]
    norm_num only [Nat.reducePow] at hoj hmj ⊢
    omega
  · change q1NodalDirectAccessWidth n (p+1)+2*q1MassFreshAux (2^n) (p+6) ≤ _
    norm_num only [Nat.reducePow] at hwd had ⊢
    omega
  · change q1NodalNewNodeAccessWidth n (p+1)+1*q1MassFreshAux (2^n) (p+4) ≤ _
    norm_num only [Nat.reducePow] at hwj haj ⊢
    omega

end QuantumAlgorithmResearch.RitzQuantumAccess
