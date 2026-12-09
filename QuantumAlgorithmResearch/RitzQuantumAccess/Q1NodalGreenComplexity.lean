import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalGreenAccess
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1CosWordData
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.BlockEncoding

/-! Polynomial local resources and an absolute-precision choice for the same original-Green word. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1NodalGreenEntryProgram q1NodalGreenAccessSteps
  q1NodalGreenEntryExpr booleanSignedExprWidth booleanSignedExprBudget booleanSignedExprSize
  q1NodalGreenEntryPrecision q1NodalGreenEntryScaleBits q1NodalGreenEntryThresholdBits

private theorem gc_small (n p : ℕ) :
    let u := n+p+128
    let q := q1NodalGreenEntryPrecision (2^n) p
    1 ≤ u ∧ (2^n).size ≤ u ∧ q+78 ≤ 4*u ∧
      q+q1NodalGreenEntryScaleBits p+(2^n).size+1 ≤ 4*u ∧ q1NodalGreenEntryThresholdBits p ≤ u := by
  simp only [q1NodalGreenEntryPrecision,q1NodalGreenEntryScaleBits,
    q1NodalGreenEntryThresholdBits,Nat.size_pow]
  omega

private theorem gc_height (n p : ℕ) :
    let u := n+p+128
    let q := q1NodalGreenEntryPrecision (2^n) p
    q1CosWordHeightBound (2^n) (2^n).size q ≤ 2^10*u^2 := by
  dsimp only
  let u := n+p+128
  let q := q1NodalGreenEntryPrecision (2^n) p
  obtain ⟨hu,hr,hq,_,_⟩ := gc_small n p
  change 1 ≤ u at hu
  change (2^n).size ≤ u at hr
  change q+78 ≤ 4*u at hq
  have hu2 : u ≤ u^2 := by simpa only [pow_one] using Nat.pow_le_pow_right hu (by decide : 1 ≤ 2)
  have hsq := Nat.pow_le_pow_left (by omega : q+8 ≤ 4*u) 2
  change 2*(16*(q+8)^2+(2^n).size+(2^n).size+1)+q+5 ≤ 2^10*u^2
  norm_num only [Nat.reducePow]
  nlinarith

attribute [local irreducible] q1CosWordHeightBound

private theorem gc_taylor (n p : ℕ) :
    let u := n+p+128
    let q := q1NodalGreenEntryPrecision (2^n) p
    q1CosWordTaylorBound (2^n) (2^n).size q ≤ 2^14*u^3 := by
  dsimp only
  let u := n+p+128
  let q := q1NodalGreenEntryPrecision (2^n) p
  let H := q1CosWordHeightBound (2^n) (2^n).size q
  obtain ⟨hu,_,hq,_,_⟩ := gc_small n p
  change 1 ≤ u at hu
  change q+78 ≤ 4*u at hq
  have hu2 : u ≤ u^2 := by simpa only [pow_one] using Nat.pow_le_pow_right hu (by decide : 1 ≤ 2)
  have hu3 : 1 ≤ u^3 := Nat.succ_le_of_lt (pow_pos (by omega : 0<u) 3)
  have hh : H ≤ 2^10*u^2 := gc_height n p
  have hs : (q+78).size ≤ q+78 := Nat.size_le.mpr (Nat.lt_two_pow_self)
  have hi : 2*H+q+11+(q+78).size ≤ 2056*u^2 := by norm_num only [Nat.reducePow] at hh; omega
  have ht := Nat.mul_le_mul hq hi
  change (q+78)*(2*H+q+11+(q+78).size)+1 ≤ 2^14*u^3
  norm_num only [Nat.reducePow]
  nlinarith

attribute [local irreducible] q1CosWordTaylorBound

private theorem gc_exp_width (n p : ℕ) :
    let u := n+p+128
    let q := q1NodalGreenEntryPrecision (2^n) p
    q1CosWordExpBound (2^n) (2^n).size q ≤ 2^20*u^3 := by
  dsimp only
  let u := n+p+128
  let q := q1NodalGreenEntryPrecision (2^n) p
  obtain ⟨hu,_,hq,_,_⟩ := gc_small n p
  change 1 ≤ u at hu
  change q+78 ≤ 4*u at hq
  have hu3 : u ≤ u^3 := by simpa only [pow_one] using Nat.pow_le_pow_right hu (by decide : 1 ≤ 3)
  have ht := gc_taylor n p
  change q1CosWordTaylorBound (2^n) (2^n).size q ≤ 2^14*u^3 at ht
  change 32*q1CosWordTaylorBound (2^n) (2^n).size q+q+36 ≤ 2^20*u^3
  norm_num only [Nat.reducePow] at ht ⊢
  omega

attribute [local irreducible] q1CosWordExpBound

private theorem gc_angle_nodes (n p : ℕ) :
    let u := n+p+128
    let q := q1NodalGreenEntryPrecision (2^n) p
    q1BoundedAngleNodeBound (2^n) (2^n).size q ≤ 2^25*u^4 := by
  dsimp only
  let u := n+p+128
  let q := q1NodalGreenEntryPrecision (2^n) p
  obtain ⟨hu,hr,hq,_,_⟩ := gc_small n p
  change 1 ≤ u at hu
  change (2^n).size ≤ u at hr
  change q+78 ≤ 4*u at hq
  have hu2 : u ≤ u^2 := by simpa only [pow_one] using Nat.pow_le_pow_right hu (by decide : 1 ≤ 2)
  have hsq := Nat.pow_le_pow_left (by omega : q+8 ≤ 4*u) 2
  have hi : 16*(q+8)^2+(2^n).size+(2^n).size+q+2 ≤ 264*u^2 := by nlinarith
  have hh := Nat.pow_le_pow_left hi 2
  change 128*(16*(q+8)^2+(2^n).size+(2^n).size+q+2)^2 ≤ 2^25*u^4
  norm_num only [Nat.reducePow]
  nlinarith

attribute [local irreducible] q1BoundedAngleNodeBound

private theorem gc_exp_nodes (n p : ℕ) :
    let u := n+p+128
    let q := q1NodalGreenEntryPrecision (2^n) p
    q1CosWordExpNodeBound (2^n) (2^n).size q ≤ 2^61*u^7 := by
  dsimp only
  let u := n+p+128
  let q := q1NodalGreenEntryPrecision (2^n) p
  let T := q1CosWordTaylorBound (2^n) (2^n).size q
  let E := q1CosWordExpBound (2^n) (2^n).size q
  obtain ⟨hu,_,hq,_,_⟩ := gc_small n p
  change 1 ≤ u at hu
  change q+78 ≤ 4*u at hq
  have hu3 : 1 ≤ u^3 := Nat.succ_le_of_lt (pow_pos (by omega : 0<u) 3)
  have hu6 : 1 ≤ u^6 := Nat.succ_le_of_lt (pow_pos (by omega : 0<u) 6)
  have hu7 : 1 ≤ u^7 := Nat.succ_le_of_lt (pow_pos (by omega : 0<u) 7)
  have h67 : u^6 ≤ u^7 := Nat.pow_le_pow_right hu (by decide : 6 ≤ 7)
  have ht : T ≤ 2^14*u^3 := gc_taylor n p
  have he : E ≤ 2^20*u^3 := gc_exp_width n p
  have hts : (2*T+5)^2 ≤ 2^32*u^6 := by
    have h := Nat.pow_le_pow_left (by norm_num only [Nat.reducePow] at ht ⊢; omega : 2*T+5 ≤ 2^16*u^3) 2
    nlinarith only [h]
  have hes : (E+1)^2 ≤ 2^42*u^6 := by
    have h := Nat.pow_le_pow_left (by norm_num only [Nat.reducePow] at he ⊢; omega : E+1 ≤ 2^21*u^3) 2
    nlinarith only [h]
  have hi : 2048*(2*T+5)^2+3 ≤ 2^44*u^6 := by norm_num only [Nat.reducePow] at hts ⊢; omega
  have hl := Nat.mul_le_mul (by omega : q+77 ≤ 4*u) hi
  change 2+(q+77)*(2048*(2*T+5)^2+3)+146112*(E+1)^2 ≤ 2^61*u^7
  norm_num only [Nat.reducePow] at hl hes ⊢
  nlinarith

attribute [local irreducible] q1CosWordExpNodeBound

private theorem gc_cos_nodes (n p : ℕ) :
    let u := n+p+128
    let q := q1NodalGreenEntryPrecision (2^n) p
    q1CosWordNodeBound (2^n) (2^n).size q ≤ 2^62*u^7 := by
  dsimp only
  let u := n+p+128
  let q := q1NodalGreenEntryPrecision (2^n) p
  let E := q1CosWordExpBound (2^n) (2^n).size q
  obtain ⟨hu,hr,hq,_,_⟩ := gc_small n p
  change 1 ≤ u at hu
  change (2^n).size ≤ u at hr
  change q+78 ≤ 4*u at hq
  have hu3 : u ≤ u^3 := by simpa only [pow_one] using Nat.pow_le_pow_right hu (by decide : 1 ≤ 3)
  have h17 : u ≤ u^7 := by simpa only [pow_one] using Nat.pow_le_pow_right hu (by decide : 1 ≤ 7)
  have h47 : u^4 ≤ u^7 := Nat.pow_le_pow_right hu (by decide : 4 ≤ 7)
  have h67 : u^6 ≤ u^7 := Nat.pow_le_pow_right hu (by decide : 6 ≤ 7)
  have he : E ≤ 2^20*u^3 := gc_exp_width n p
  have hes : (E+q+8)^2 ≤ 2^42*u^6 := by
    have h := Nat.pow_le_pow_left (by norm_num only [Nat.reducePow] at he ⊢; omega : E+q+8 ≤ 2^21*u^3) 2
    nlinarith only [h]
  have ha := gc_angle_nodes n p
  have hex := gc_exp_nodes n p
  change q1BoundedAngleNodeBound (2^n) (2^n).size q ≤ 2^25*u^4 at ha
  change q1CosWordExpNodeBound (2^n) (2^n).size q ≤ 2^61*u^7 at hex
  change q1BoundedAngleNodeBound (2^n) (2^n).size q+
    q1CosWordExpNodeBound (2^n) (2^n).size q+32*(E+q+8)^2+3*(2^n).size+3*q+9 ≤ 2^62*u^7
  norm_num only [Nat.reducePow] at ha hex hes ⊢
  nlinarith

attribute [local irreducible] q1CosWordNodeBound

private theorem gc_expr_budget (n p : ℕ) :
    let u := n+p+128
    let q := q1NodalGreenEntryPrecision (2^n) p
    let s := q1NodalGreenEntryScaleBits p
    booleanSignedExprBudget (q+1) (q1NodalGreenEntryExpr q s) ≤ 2^41*u^2 := by
  dsimp only
  let u := n+p+128
  let q := q1NodalGreenEntryPrecision (2^n) p
  let s := q1NodalGreenEntryScaleBits p
  let E := q1NodalGreenEntryExpr q s
  obtain ⟨hu,_,_,hqs,_⟩ := gc_small n p
  change 1 ≤ u at hu
  change q+s+(2^n).size+1 ≤ 4*u at hqs
  change booleanSignedExprBudget (q+1) E ≤ 2^41*u^2
  have hd := q1_nodal_green_entry_resources (2^n) p
  dsimp only at hd
  have hs : booleanSignedExprSize E ≤ 512 := hd.1
  have hw : booleanSignedExprWidth (q+1) E ≤ 2^12*u := by
    have h := hd.2.1
    change booleanSignedExprWidth (q+1) E ≤ 1024*(q+s+(2^n).size+1) at h
    norm_num only [Nat.reducePow]
    omega
  have hw2 : (booleanSignedExprWidth (q+1) E+1)^2 ≤ 2^26*u^2 := by
    have h := Nat.pow_le_pow_left (by norm_num only [Nat.reducePow] at hw ⊢; omega :
      booleanSignedExprWidth (q+1) E+1 ≤ 2^13*u) 2
    nlinarith only [h]
  have hb : booleanSignedExprBudget (q+1) E ≤
      64*booleanSignedExprSize E*(booleanSignedExprWidth (q+1) E+1)^2 := hd.2.2.1
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul_left 64 hs) hw2
  norm_num only [Nat.reducePow] at hprod ⊢
  exact hb.trans (by nlinarith only [hprod])

private theorem gc_entry_nodes (n p : ℕ) :
    let u := n+p+128
    q1NodalGreenEntryNodeBound (2^n) p ≤ 2^64*u^7 := by
  dsimp only
  let u := n+p+128
  obtain ⟨hu,hr,_,_,_⟩ := gc_small n p
  change 1 ≤ u at hu
  change (2^n).size ≤ u at hr
  change q1NodalGreenEntryNodeBound (2^n) p ≤ 2^64*u^7
  have h17 : u ≤ u^7 := by simpa only [pow_one] using Nat.pow_le_pow_right hu (by decide : 1 ≤ 7)
  have h27 : u^2 ≤ u^7 := Nat.pow_le_pow_right hu (by decide : 2 ≤ 7)
  have hc := gc_cos_nodes n p
  have he := gc_expr_budget n p
  change q1CosWordNodeBound (2^n) (2^n).size (q1NodalGreenEntryPrecision (2^n) p) ≤ 2^62*u^7 at hc
  change booleanSignedExprBudget (q1NodalGreenEntryPrecision (2^n) p+1)
    (q1NodalGreenEntryExpr (q1NodalGreenEntryPrecision (2^n) p) (q1NodalGreenEntryScaleBits p)) ≤ 2^41*u^2 at he
  unfold q1NodalGreenEntryNodeBound
  norm_num only [Nat.reducePow] at hc he ⊢
  nlinarith

attribute [local irreducible] q1NodalGreenEntryNodeBound

/-- Explicit seventh-degree resources for the same complete original-grid access word. -/
theorem q1_nodal_green_access_polynomial_resources :
  ∀ n p : ℕ,
  let u := n+p+128
  q1NodalGreenEntryNodeBound (2^n) p ≤ 2^64*u^7 ∧
    GateCount (reflectionCompile (q1NodalGreenAccessSteps n p))  ≤
      2^70*u^7 ∧
    q1NodalGreenAccessWidth n p ≤ 2^65*u^7 := by
  intro n p
  dsimp only
  let u := n+p+128
  have hc := gc_entry_nodes n p
  obtain ⟨hu,hr,_,_,hm⟩ := gc_small n p
  change 1 ≤ u at hu
  change (2^n).size ≤ u at hr
  change q1NodalGreenEntryThresholdBits p ≤ u at hm
  change q1NodalGreenEntryNodeBound (2^n) p ≤ 2^64*u^7 at hc
  change q1NodalGreenEntryNodeBound (2^n) p ≤ 2^64*u^7 ∧
    GateCount (reflectionCompile (q1NodalGreenAccessSteps n p)) ≤ 2^70*u^7 ∧
    q1NodalGreenAccessWidth n p ≤ 2^65*u^7
  have h17 : u ≤ u^7 := by simpa only [pow_one] using Nat.pow_le_pow_right hu (by decide : 1 ≤ 7)
  have h27 : u^2 ≤ u^7 := Nat.pow_le_pow_right hu (by decide : 2 ≤ 7)
  have hmn := Nat.pow_le_pow_left hm 2
  have hrn := Nat.pow_le_pow_left hr 2
  have hg := q1_nodal_green_access_resources n p
  dsimp only at hg
  refine ⟨hc,?_,?_⟩
  · rw [hg.2.2.2.1]
    have hl := hg.2.2.2.2.1
    rw [←(Nat.size_pow : (2^n).size=n+1)] at hl
    norm_num only [Nat.reducePow] at hc ⊢
    nlinarith
  · have hw := hg.2.2.2.2.2
    norm_num only [Nat.reducePow] at hc ⊢
    nlinarith

/-- Absolute accuracy uses the same complete Green word at p=b. -/
theorem q1_nodal_green_access_absolute_precision :
  ∀ n b : ℕ,
  let p := b
  Qatlib.Concepts.BlockEncoding.BlockEncoding (q1PeriodicReducedGreen2D (2*2^n))
    (reflectionProgramMatrix (q1NodalGreenAccessSteps n p))
    (q1NodalGreenAccessNodeFrame n p) (q1NodalGreenAccessNodeFrame n p)
    1 (1/(2 : ℝ)^b) ∧
    GateCount (reflectionCompile (q1NodalGreenAccessSteps n p))  ≤
      2^70*(n+b+128)^7 ∧
    q1NodalGreenAccessWidth n p ≤ 2^65*(n+b+128)^7 := by
  intro n b
  dsimp only
  have h := q1_nodal_green_access_polynomial_resources n b
  exact ⟨q1_nodal_green_access_block_encoding n b,h.2.1,h.2.2⟩

end QuantumAlgorithmResearch.RitzQuantumAccess
