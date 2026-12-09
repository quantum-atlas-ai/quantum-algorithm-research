import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassAmplitudeComplexity
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassFreshDAccess
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# Seventh-degree bounds for the actual all-size frequency and mass words

Only explicit budget expressions are transported between integers of equal
bit length. The actual programs, their gate lists and their targets retain N.
Their current same-word resource theorems then turn the transported budgets
into bounds. No literal alias packer, factory bit time or G14 claim is added.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1NodalDirectEntryProgram q1MassAmplitudeProgram
  q1NodalDirectEntryExpr booleanSignedExprBudget booleanSignedExprWidth
  booleanSignedExprSize q1MassAmplitudeNumeratorExpr q1MassAmplitudeRootWidth

private theorem ga_cos_budget_size (N M n q : ℕ) (h : N.size = M.size) :
    q1CosWordNodeBound N n q = q1CosWordNodeBound M n q := by
  simp only [q1CosWordNodeBound,q1CosWordExpNodeBound,q1CosWordExpBound,
    q1CosWordTaylorBound,q1CosWordHeightBound,q1BoundedAngleWidthBound,
    q1BoundedAngleNodeBound,q1AngleWordNodeBound,h]

private theorem ga_entry_budget_size (N M p : ℕ) (h : N.size = M.size) :
    q1NodalDirectEntryNodeBound N p = q1NodalDirectEntryNodeBound M p := by
  simp only [q1NodalDirectEntryNodeBound,q1NodalDirectEntryPrecision,h,
    ga_cos_budget_size N M _ _ h]

private theorem ga_mass_budget_size (N M r : ℕ) (h : N.size = M.size) :
    q1MassAmplitudeNodeBound N r = q1MassAmplitudeNodeBound M r := by
  simp only [q1MassAmplitudeNodeBound,h,ga_cos_budget_size N M _ _ h]

private theorem ga_representative_size (N : ℕ) [NeZero N] :
    (2^(N.size-1)).size = N.size := by
  rw [Nat.size_pow]
  have hp : 0 < N.size := Nat.size_pos.mpr (NeZero.pos N)
  omega

private theorem ga_entry_budget (N : ℕ) [NeZero N] (p : ℕ) :
    q1NodalDirectEntryNodeBound N p ≤ 2^64*(N.size+p+128)^7 := by
  have h := (q1_nodal_direct_access_polynomial_resources (N.size-1) p).1
  change q1NodalDirectEntryNodeBound (2^(N.size-1)) p ≤
    2^64*(N.size-1+p+128)^7 at h
  rw [← ga_entry_budget_size N (2^(N.size-1)) p (ga_representative_size N).symm] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 7))

private theorem ga_mass_budget (N : ℕ) [NeZero N] (p r : ℕ) (hr : r ≤ p+6) :
    q1MassAmplitudeNodeBound N r ≤ 2^65*(N.size+p+128)^7 := by
  have h := (q1_mass_amplitude_polynomial_resources (N.size-1) p r hr).1
  change q1MassAmplitudeNodeBound (2^(N.size-1)) r ≤
    2^65*(N.size-1+p+128)^7 at h
  rw [← ga_mass_budget_size N (2^(N.size-1)) r (ga_representative_size N).symm] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 7))

/-- The actual N-frequency tail uses the transported entry budget, with its
own node count, gate list and width. No program equality to a dyadic grid is used. -/
theorem q1_nodal_direct_frequency_polynomial_resources_all_sizes
    (N : ℕ) [NeZero N] (p : ℕ) :
    let u := N.size+p+128
    q1NodalDirectEntryNodeBound N p ≤ 2^64*u^7 ∧
      GateCount (reflectionCompile (q1NodalDirectFrequencySteps N p)) ≤ 2^70*u^7 ∧
      q1NodalDirectFrequencyWidth N p ≤ 2^65*u^7 := by
  dsimp only
  let u := N.size+p+128
  let m := q1NodalDirectEntryThresholdBits p
  have hc : q1NodalDirectEntryNodeBound N p ≤ 2^64*u^7 := ga_entry_budget N p
  have hn : (q1NodalDirectEntryProgram N p).nodes ≤ q1NodalDirectEntryNodeBound N p :=
    (q1_nodal_direct_entry_resources N p).2.2.2.1
  have ht := q1_tail_matrix_resources (2*N.size) m (q1NodalDirectEntryProgram N p)
  have hl : (q1NodalDirectFrequencySteps N p).length ≤
      60*(q1NodalDirectEntryProgram N p).nodes+16*m^2+30*m+11 := ht.2.2.2.1
  have hu : 1 ≤ u := by dsimp only [u]; omega
  have hs : N.size ≤ u := by dsimp only [u]; omega
  have hm : m ≤ u := by dsimp only [m,u,q1NodalDirectEntryThresholdBits]; omega
  have h17 : u ≤ u^7 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hu (by decide : 1 ≤ 7)
  have h27 : u^2 ≤ u^7 := Nat.pow_le_pow_right hu (by decide : 2 ≤ 7)
  have hm2 := Nat.pow_le_pow_left hm 2
  refine ⟨hc,?_,?_⟩
  · rw [gateCount_reflectionCompile]
    change (q1NodalDirectFrequencySteps N p).length ≤ 2^70*u^7
    norm_num only [Nat.reducePow] at hc ⊢
    nlinarith
  · change (2*N.size+4)+(q1NodalDirectEntryProgram N p).nodes+(4*m+1) ≤ 2^65*u^7
    norm_num only [Nat.reducePow] at hc ⊢
    nlinarith

/-- A conservative all-size mass bound derived only from the public budget
bound. Its gate/width constants are one bit looser than the older dyadic
proof, whose sharper intermediate estimate is private. -/
theorem q1_mass_amplitude_polynomial_resources_all_sizes
    (N : ℕ) [NeZero N] (p r : ℕ) (hr : r ≤ p+6) :
    let u := N.size+p+128
    q1MassAmplitudeNodeBound N r ≤ 2^65*u^7 ∧
      GateCount (reflectionCompile (q1MassAmplitudeAccessSteps N r)) ≤ 2^71*u^7 ∧
      q1MassAmplitudeAccessWidth N r ≤ 2^66*u^7 := by
  dsimp only
  let u := N.size+p+128
  let m := q1MassAmplitudeThresholdBits r
  have hc : q1MassAmplitudeNodeBound N r ≤ 2^65*u^7 := ga_mass_budget N p r hr
  have hg := q1_mass_amplitude_access_resources N r
  have hl : (q1MassAmplitudeAccessSteps N r).length ≤
      60*q1MassAmplitudeNodeBound N r+16*m^2+30*m+1 := hg.2.2.2.2.1
  have hw : q1MassAmplitudeAccessWidth N r ≤
      2*N.size+2+q1MassAmplitudeNodeBound N r+(4*m+1) := hg.2.2.2.2.2
  have hu : 1 ≤ u := by dsimp only [u]; omega
  have hs : N.size ≤ u := by dsimp only [u]; omega
  have hm : m ≤ u := by dsimp only [m,u,q1MassAmplitudeThresholdBits]; omega
  have h17 : u ≤ u^7 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hu (by decide : 1 ≤ 7)
  have h27 : u^2 ≤ u^7 := Nat.pow_le_pow_right hu (by decide : 2 ≤ 7)
  have hm2 := Nat.pow_le_pow_left hm 2
  refine ⟨hc,?_,?_⟩
  · rw [gateCount_reflectionCompile]
    change (q1MassAmplitudeAccessSteps N r).length ≤ 2^71*u^7
    norm_num only [Nat.reducePow] at hc ⊢
    nlinarith
  · change q1MassAmplitudeAccessWidth N r ≤ 2^66*u^7
    norm_num only [Nat.reducePow] at hc ⊢
    nlinarith

/-- The new actual two-bank mass/frequency word has a common seventh-degree
envelope. The two complete mass calls and both independent banks are charged. -/
theorem q1_mass_fresh_D_polynomial_resources_all_sizes
    (N : ℕ) [NeZero N] (p : ℕ) :
    let u := N.size+p+129
    GateCount (reflectionCompile (q1MassFreshGeneralSteps N p)) ≤ 2^73*u^7 ∧
      q1MassFreshGeneralWidth N p ≤ 2^68*u^7 := by
  dsimp only
  let u := N.size+p+129
  have hf := q1_nodal_direct_frequency_polynomial_resources_all_sizes N (p+1)
  have hm := q1_mass_amplitude_polynomial_resources_all_sizes N (p+1) (p+6) (by omega)
  have hfl : (q1NodalDirectFrequencySteps N (p+1)).length ≤ 2^70*u^7 := by
    simpa only [u,gateCount_reflectionCompile,Nat.add_assoc] using hf.2.1
  have hml : (q1MassAmplitudeAccessSteps N (p+6)).length ≤ 2^71*u^7 := by
    simpa only [u,gateCount_reflectionCompile,Nat.add_assoc] using hm.2.1
  have hfw : q1NodalDirectFrequencyWidth N (p+1) ≤ 2^65*u^7 := by
    simpa only [u,Nat.add_assoc] using hf.2.2
  have hmw : q1MassAmplitudeAccessWidth N (p+6) ≤ 2^66*u^7 := by
    simpa only [u,Nat.add_assoc] using hm.2.2
  have haux : q1MassFreshAux N (p+6) ≤ q1MassAmplitudeAccessWidth N (p+6) := by
    dsimp only [q1MassFreshAux,q1MassAmplitudeAccessWidth,q1ComputedMeanWires]
    omega
  constructor
  · rw [gateCount_reflectionCompile]
    change (q1MassFreshGeneralSteps N p).length ≤ 2^73*u^7
    simp only [q1MassFreshGeneralSteps,q1MassFreshGeneralMassSteps,
      List.length_append,List.length_map]
    norm_num only [Nat.reducePow] at hfl hml ⊢
    omega
  · change q1NodalDirectFrequencyWidth N (p+1)+2*q1MassFreshAux N (p+6) ≤ 2^68*u^7
    norm_num only [Nat.reducePow] at hfw hmw ⊢
    omega

end QuantumAlgorithmResearch.RitzQuantumAccess
