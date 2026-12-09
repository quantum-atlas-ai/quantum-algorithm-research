import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassAmplitudeAccess
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectComplexity
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Polynomial resources of the actual mass-amplitude producer and its complete access word. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1MassAmplitudeProgram q1MassAmplitudeAccessSteps
  q1MassAmplitudeNumeratorExpr booleanSignedExprBudget booleanSignedExprWidth
  q1MassAmplitudePrecision q1MassAmplitudeRootBits q1MassAmplitudeThresholdBits
  q1MassAmplitudeRootWidth q1MassAmplitudeNodeBound q1MassAmplitudeAccessWidth
  q1NodalDirectEntryNodeBound q1NodalDirectEntryProgram q1NodalDirectAccessSteps
  q1NodalDirectAccessWidth q1NodalDirectEntryExpr q1NodalDirectEntryPrecision
  q1CosWordHeightBound q1CosWordTaylorBound q1CosWordExpBound
  q1CosWordExpNodeBound q1CosWordNodeBound q1BoundedAngleNodeBound

private theorem mc_height_mono (N n q t : ℕ) (h : q ≤ t) :
    q1CosWordHeightBound N n q ≤ q1CosWordHeightBound N n t := by
  unfold q1CosWordHeightBound q1BoundedAngleWidthBound
  gcongr

private theorem mc_taylor_mono (N n q t : ℕ) (h : q ≤ t) :
    q1CosWordTaylorBound N n q ≤ q1CosWordTaylorBound N n t := by
  have hh := mc_height_mono N n q t h
  have hs := Nat.size_le_size (Nat.add_le_add_right h 78)
  unfold q1CosWordTaylorBound
  gcongr

private theorem mc_exp_mono (N n q t : ℕ) (h : q ≤ t) :
    q1CosWordExpBound N n q ≤ q1CosWordExpBound N n t := by
  have hh := mc_taylor_mono N n q t h
  unfold q1CosWordExpBound
  gcongr

private theorem mc_angle_mono (N n q t : ℕ) (h : q ≤ t) :
    q1BoundedAngleNodeBound N n q ≤ q1BoundedAngleNodeBound N n t := by
  unfold q1BoundedAngleNodeBound q1AngleWordNodeBound
  gcongr

private theorem mc_exp_nodes_mono (N n q t : ℕ) (h : q ≤ t) :
    q1CosWordExpNodeBound N n q ≤ q1CosWordExpNodeBound N n t := by
  have ht := mc_taylor_mono N n q t h
  have he := mc_exp_mono N n q t h
  unfold q1CosWordExpNodeBound
  change 2+(q+77)*(2048*(2*q1CosWordTaylorBound N n q+5)^2+3)+
    146112*(q1CosWordExpBound N n q+1)^2 ≤
    2+(t+77)*(2048*(2*q1CosWordTaylorBound N n t+5)^2+3)+
    146112*(q1CosWordExpBound N n t+1)^2
  gcongr

private theorem mc_cos_mono (N n q t : ℕ) (h : q ≤ t) :
    q1CosWordNodeBound N n q ≤ q1CosWordNodeBound N n t := by
  have ha := mc_angle_mono N n q t h
  have hn := mc_exp_nodes_mono N n q t h
  have he := mc_exp_mono N n q t h
  unfold q1CosWordNodeBound
  gcongr

private theorem mc_expr_width (q : ℕ) :
    booleanSignedExprWidth (q+1) (q1MassAmplitudeNumeratorExpr q)=4*q+14 := by
  simp only [q1MassAmplitudeNumeratorExpr,q1NodalGreenExprX,q1NodalGreenExprY,
    q1NodalGreenExprSign,q1NodalGreenExprSub,booleanSignedExprWidth]
  omega

private theorem mc_expr_budget (q : ℕ) :
    booleanSignedExprBudget (q+1) (q1MassAmplitudeNumeratorExpr q)=66*q^2+630*q+1314 := by
  have h1 : max 1 (q+1+1)=q+2 := by omega
  have h2 : max (q+2+1) (q+1)=q+3 := by omega
  have h3 : max (q+1+1) (2*(q+3))=2*(q+3) := by omega
  simp only [q1MassAmplitudeNumeratorExpr,q1NodalGreenExprX,q1NodalGreenExprY,
    q1NodalGreenExprSign,q1NodalGreenExprSub,booleanSignedExprBudget,booleanSignedExprWidth,
    h1,h2,h3,max_self]
  ring

private theorem mc_small (n p r : ℕ) (hr : r ≤ p+6) :
    let u := n+p+128
    let q := q1MassAmplitudePrecision r
    let k := q1MassAmplitudeRootBits r
    let m := q1MassAmplitudeThresholdBits r
    128 ≤ u ∧ (2^n).size ≤ u ∧ q ≤ u ∧ k ≤ u ∧ m ≤ u ∧
      q1MassAmplitudeRootWidth r+k+1 ≤ 5*u := by
  simp only [q1MassAmplitudeRootWidth,mc_expr_width,q1MassAmplitudePrecision,
    q1MassAmplitudeRootBits,q1MassAmplitudeThresholdBits,Nat.size_pow]
  omega

private theorem mc_expr_bound (n p r : ℕ) (hr : r ≤ p+6) :
    let u := n+p+128
    booleanSignedExprBudget (q1MassAmplitudePrecision r+1)
      (q1MassAmplitudeNumeratorExpr (q1MassAmplitudePrecision r)) ≤ 128*u^2 := by
  dsimp only
  let u := n+p+128
  let q := q1MassAmplitudePrecision r
  obtain ⟨hu,_,hq,_,_,_⟩ := mc_small n p r hr
  change 128 ≤ u at hu
  change q ≤ u at hq
  have hq2 := Nat.pow_le_pow_left hq 2
  have hu2 := Nat.mul_le_mul_right u hu
  change booleanSignedExprBudget (q+1) (q1MassAmplitudeNumeratorExpr q) ≤ 128*u^2
  rw [mc_expr_budget]
  nlinarith

private theorem mc_root_bound (n p r : ℕ) (hr : r ≤ p+6) :
    let u := n+p+128
    2+128*q1MassAmplitudeRootBits r*
      (q1MassAmplitudeRootWidth r+q1MassAmplitudeRootBits r+1)^2 ≤ 4096*u^3 := by
  dsimp only
  let u := n+p+128
  obtain ⟨hu,_,_,hk,_,hw⟩ := mc_small n p r hr
  change 128 ≤ u at hu
  change q1MassAmplitudeRootBits r ≤ u at hk
  change q1MassAmplitudeRootWidth r+q1MassAmplitudeRootBits r+1 ≤ 5*u at hw
  change 2+128*q1MassAmplitudeRootBits r*
    (q1MassAmplitudeRootWidth r+q1MassAmplitudeRootBits r+1)^2 ≤ 4096*u^3
  have hh := Nat.mul_le_mul hk (Nat.pow_le_pow_left hw 2)
  have hp : 1 ≤ u^3 := Nat.succ_le_of_lt (pow_pos (by omega : 0<u) 3)
  nlinarith only [hh,hp]

private theorem mc_fine_nodes (n p r : ℕ) (hr : r ≤ p+6) :
    let u := n+p+128
    q1MassAmplitudeNodeBound (2^n) r ≤ 2^64*u^7+2^13*u^3 := by
  dsimp only
  let u := n+p+128
  let q := q1MassAmplitudePrecision r
  have hq : q ≤ q1NodalDirectEntryPrecision (2^n) p := by
    change q1MassAmplitudePrecision r ≤ q1NodalDirectEntryPrecision (2^n) p
    unfold q1MassAmplitudePrecision q1NodalDirectEntryPrecision
    omega
  have hm := mc_cos_mono (2^n) (2^n).size q _ hq
  have hd := (q1_nodal_direct_access_polynomial_resources n p).1
  change q1NodalDirectEntryNodeBound (2^n) p ≤ 2^64*u^7 at hd
  have hc : 2*q1CosWordNodeBound (2^n) (2^n).size q+6*(2^n).size+2 ≤
      q1NodalDirectEntryNodeBound (2^n) p := by
    unfold q1NodalDirectEntryNodeBound
    dsimp only
    omega
  have he := mc_expr_bound n p r hr
  have ht := mc_root_bound n p r hr
  change booleanSignedExprBudget (q+1) (q1MassAmplitudeNumeratorExpr q) ≤ 128*u^2 at he
  change 2+128*q1MassAmplitudeRootBits r*
    (q1MassAmplitudeRootWidth r+q1MassAmplitudeRootBits r+1)^2 ≤ 4096*u^3 at ht
  have hu : 1 ≤ u := by dsimp only [u]; omega
  have h23 : u^2 ≤ u^3 := Nat.pow_le_pow_right hu (by decide : 2 ≤ 3)
  have h3 : 1 ≤ u^3 := Nat.succ_le_of_lt (pow_pos (by omega : 0<u) 3)
  unfold q1MassAmplitudeNodeBound
  dsimp only
  change 2*q1CosWordNodeBound (2^n) (2^n).size q+6*(2^n).size+9+
    booleanSignedExprBudget (q+1) (q1MassAmplitudeNumeratorExpr q)+
    (2+128*q1MassAmplitudeRootBits r*(q1MassAmplitudeRootWidth r+q1MassAmplitudeRootBits r+1)^2)+1 ≤ 2^64*u^7+2^13*u^3
  norm_num only [Nat.reducePow] at hd ⊢
  omega

/-- Seventh-degree node, whole-gate and physical-width bounds for the actual mass word. -/
theorem q1_mass_amplitude_polynomial_resources :
  ∀ n p r : ℕ, r ≤ p+6 →
  let N := 2^n
  let u := n+p+128
  let gs := q1MassAmplitudeAccessSteps N r
  q1MassAmplitudeNodeBound N r ≤ 2^65*u^7 ∧
  GateCount (reflectionCompile gs) ≤ 2^70*u^7 ∧
  q1MassAmplitudeAccessWidth N r ≤ 2^65*u^7 := by
  intro n p r hr
  dsimp only
  let u := n+p+128
  change q1MassAmplitudeNodeBound (2^n) r ≤ 2^65*u^7 ∧
    GateCount (reflectionCompile (q1MassAmplitudeAccessSteps (2^n) r)) ≤ 2^70*u^7 ∧
    q1MassAmplitudeAccessWidth (2^n) r ≤ 2^65*u^7
  have hc := mc_fine_nodes n p r hr
  change q1MassAmplitudeNodeBound (2^n) r ≤ 2^64*u^7+2^13*u^3 at hc
  obtain ⟨hu,hh,_,_,hm,_⟩ := mc_small n p r hr
  change 128 ≤ u at hu
  change (2^n).size ≤ u at hh
  change q1MassAmplitudeThresholdBits r ≤ u at hm
  have h1 : 1 ≤ u := by omega
  have h17 : u ≤ u^7 := by simpa only [pow_one] using Nat.pow_le_pow_right h1 (by decide : 1 ≤ 7)
  have h27 : u^2 ≤ u^7 := Nat.pow_le_pow_right h1 (by decide : 2 ≤ 7)
  have h37 : u^3 ≤ u^7 := Nat.pow_le_pow_right h1 (by decide : 3 ≤ 7)
  have h7 : 1 ≤ u^7 := Nat.succ_le_of_lt (pow_pos (by omega : 0<u) 7)
  have hm2 := Nat.pow_le_pow_left hm 2
  have hg := q1_mass_amplitude_access_resources (2^n) r
  dsimp only at hg
  refine ⟨?_,?_,?_⟩
  · norm_num only [Nat.reducePow] at hc ⊢
    omega
  · rw [hg.2.2.2.1]
    have hl := hg.2.2.2.2.1
    norm_num only [Nat.reducePow] at hc ⊢
    nlinarith
  · have hw := hg.2.2.2.2.2
    norm_num only [Nat.reducePow] at hc ⊢
    nlinarith

end QuantumAlgorithmResearch.RitzQuantumAccess
