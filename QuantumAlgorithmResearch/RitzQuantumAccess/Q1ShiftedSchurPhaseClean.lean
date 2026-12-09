import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurPhase
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Exact clean-label semantics for the same fixed default-placement
word. No source-size padding bridge is asserted: the numeric producer uses
(2^n).size=n+1 bits, while this independent phase word uses n bits. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical
set_option autoImplicit false

private def spBasis (n : ℕ) (k r : Reg n) (b0 b1 : Bool) :
    Reg (q1NodalNewNodePhaseWidth n) := fun i =>
  if h0 : i.val < n then k ⟨i.val,h0⟩
  else if h1 : i.val < 2*n then r ⟨i.val-n,by omega⟩
  else if i.val=2*n then b0 else b1

private theorem sp_basis_freq0 (n : ℕ) (k r : Reg n) (b0 b1 : Bool) (j : Fin n) :
    spBasis n k r b0 b1 (q1NodalNewNodePhaseFrequencyWire n 0 j) = k j := by
  simp [spBasis,q1NodalNewNodePhaseFrequencyWire,j.isLt]

private theorem sp_basis_freq1 (n : ℕ) (k r : Reg n) (b0 b1 : Bool) (j : Fin n) :
    spBasis n k r b0 b1 (q1NodalNewNodePhaseFrequencyWire n 1 j) = r j := by
  have h0 : ¬ n+j.val < n := by omega
  have h1 : n+j.val < 2*n := by have := j.isLt; omega
  simp [spBasis,q1NodalNewNodePhaseFrequencyWire,h0,h1]

private theorem sp_basis_update_copy (n : ℕ) (k r : Reg n) (b0 b1 : Bool)
    (j : Fin n) (b : Bool) :
    Function.update (spBasis n k r b0 b1) (q1NodalNewNodePhaseFrequencyWire n 1 j) b =
      spBasis n k (Function.update r j b) b0 b1 := by
  funext i
  by_cases hi : i = q1NodalNewNodePhaseFrequencyWire n 1 j
  · subst i
    rw [Function.update_self,sp_basis_freq1,Function.update_self]
  · rw [Function.update_of_ne hi]
    by_cases h0 : i.val < n
    · simp [spBasis,h0]
    · by_cases h1 : i.val < 2*n
      · have hne : (⟨i.val-n,by omega⟩ : Fin n) ≠ j := by
          intro h
          apply hi
          apply Fin.ext
          simp only [q1NodalNewNodePhaseFrequencyWire,Fin.val_one,one_mul]
          have hv : i.val-n = j.val := congrArg Fin.val h
          omega
        simp [spBasis,h0,h1,Function.update_of_ne hne]
      · simp [spBasis,h0,h1]

private theorem sp_copy_fold (n : ℕ) (js : List (Fin n)) (hj : js.Nodup)
    (k r : Reg n) (b0 b1 : Bool) :
    js.foldl (fun s j => Function.update s (q1NodalNewNodePhaseFrequencyWire n 1 j)
      (s (q1NodalNewNodePhaseFrequencyWire n 1 j) ^^
        s (q1NodalNewNodePhaseFrequencyWire n 0 j))) (spBasis n k r b0 b1) =
      spBasis n k (fun j => r j ^^ (decide (j ∈ js) && k j)) b0 b1 := by
  induction js generalizing r with
  | nil => simp
  | cons j js ih =>
      rw [List.foldl_cons,sp_basis_freq1,sp_basis_freq0,sp_basis_update_copy,
        ih (List.nodup_cons.mp hj).2]
      apply congrArg (fun r => spBasis n k r b0 b1)
      funext i
      by_cases h : i = j
      · subst i
        simp [(List.nodup_cons.mp hj).1]
      · simp [h,List.mem_cons]

/-- All actual physical readbacks of the finite copy/XOR prefix. -/
theorem q1_shifted_schur_prepared_clean_readback (n : ℕ) (k : Reg n) (tag : Reg 2) :
    let y := q1ShiftedSchurPreparedBasis n (q1ShiftedSchurPhaseInput n k tag)
    q1NodalNewNodePhaseFrequency n y 0 = k ∧
    q1NodalNewNodePhaseFrequency n y 1 = k ∧
    q1NodalNewNodePhaseParity n y 0 = tag 0 ∧
    q1NodalNewNodePhaseParity n y 1 = (tag 1 ^^ tag 0) := by
  have hin : q1ShiftedSchurPhaseInput n k tag =
      spBasis n k (fun _ => false) (tag 0) (tag 1) := rfl
  have hc : (List.finRange n).foldl
      (fun s j => Function.update s (q1NodalNewNodePhaseFrequencyWire n 1 j)
        (s (q1NodalNewNodePhaseFrequencyWire n 1 j) ^^
          s (q1NodalNewNodePhaseFrequencyWire n 0 j)))
        (spBasis n k (fun _ => false) (tag 0) (tag 1)) =
      spBasis n k k (tag 0) (tag 1) := by
    simpa using sp_copy_fold n (List.finRange n) (List.nodup_finRange n)
      k (fun _ => false) (tag 0) (tag 1)
  have hy : q1ShiftedSchurPreparedBasis n (q1ShiftedSchurPhaseInput n k tag) =
      Function.update (spBasis n k k (tag 0) (tag 1))
        (q1NodalNewNodePhaseParityWire n 1) (tag 1 ^^ tag 0) := by
    unfold q1ShiftedSchurPreparedBasis q1ShiftedSchurPreparePairs
    rw [List.foldl_append,List.foldl_map,hin,hc]
    simp [spBasis,q1NodalNewNodePhaseParityWire,
      show ¬2*n<n by omega,show ¬2*n+1<n by omega]
  rw [hy]
  refine ⟨?_,?_,?_,?_⟩
  · funext j
    have hne : q1NodalNewNodePhaseFrequencyWire n 0 j ≠
        q1NodalNewNodePhaseParityWire n 1 := by
      intro h; have hv := congrArg Fin.val h
      dsimp [q1NodalNewNodePhaseFrequencyWire,q1NodalNewNodePhaseParityWire] at hv
      have := j.isLt
      omega
    simp [q1NodalNewNodePhaseFrequency,Function.update_of_ne hne,sp_basis_freq0]
  · funext j
    have hne : q1NodalNewNodePhaseFrequencyWire n 1 j ≠
        q1NodalNewNodePhaseParityWire n 1 := by
      intro h; have hv := congrArg Fin.val h
      dsimp [q1NodalNewNodePhaseFrequencyWire,q1NodalNewNodePhaseParityWire] at hv
      have := j.isLt
      omega
    simp [q1NodalNewNodePhaseFrequency,Function.update_of_ne hne,sp_basis_freq1]
  · have hne : q1NodalNewNodePhaseParityWire n 0 ≠
        q1NodalNewNodePhaseParityWire n 1 := by
      intro h; have hv := congrArg Fin.val h
      dsimp [q1NodalNewNodePhaseParityWire] at hv
      omega
    simp [q1NodalNewNodePhaseParity,spBasis,
      q1NodalNewNodePhaseParityWire,show ¬2*n<n by omega]
  · simp [q1NodalNewNodePhaseParity]

private theorem sp_star_exp (a : ℝ) :
    star (Complex.exp ((a : ℂ)*Complex.I)) = Complex.exp (((-a : ℝ) : ℂ)*Complex.I) := by
  change (starRingEnd ℂ) (Complex.exp ((a : ℂ)*Complex.I)) = _
  rw [← Complex.exp_conj]
  simp

/-- All four literal tags of the SAME actual word, with the whole physical
input restored. Low bit is endpoint; high bit is difference. -/
theorem q1_shifted_schur_phase_clean_run (n : ℕ) (k : Reg n) (b0 b1 : Bool) :
    let tag : Reg 2 := ![b0,b1]
    let x := q1ShiftedSchurPhaseInput n k tag
    let w := Complex.exp (((Real.pi/(2:ℝ)^n*(booleanWordLSBValue n k : ℝ) : ℝ) : ℂ)*Complex.I)
    Run 1 (reflectionCompile (q1ShiftedSchurPhaseSteps n)) (Qatlib.Foundations.PureStateMath.Ket x) =
      (if b1 then Complex.I*w else if b0 then w^2 else 1) • Qatlib.Foundations.PureStateMath.Ket x := by
  let tag : Reg 2 := ![b0,b1]
  let x := q1ShiftedSchurPhaseInput n k tag
  have hr := q1_shifted_schur_prepared_clean_readback n k tag
  have hangle : q1NodalNewNodePhaseRawAngle n (q1ShiftedSchurPreparedBasis n x) =
      -Real.pi/(2:ℝ)^n *
        ((booleanWordLSBValue n k : ℝ)*(if b0 then 1 else 0) +
          (booleanWordLSBValue n k : ℝ)*(if b1 ^^ b0 then 1 else 0)) := by
    unfold q1NodalNewNodePhaseRawAngle
    rw [hr.1,hr.2.1,hr.2.2.1,hr.2.2.2]
    simp [tag]
  have hxbit : x (q1NodalNewNodePhaseParityWire n 1) = b1 := by
    simp [x,tag,q1ShiftedSchurPhaseInput,q1NodalNewNodePhaseParityWire,
      show ¬2*n+1<n by omega]
  dsimp only
  rw [q1_shifted_schur_phase_raw_run]
  unfold q1NodalNewNodePhaseRawValue
  have hxbit' : q1ShiftedSchurPhaseInput n k ![b0,b1]
      (q1NodalNewNodePhaseParityWire n 1) = b1 := hxbit
  rw [hangle,sp_star_exp,hxbit']
  congr 1
  cases b0 <;> cases b1 <;> simp only [Bool.false_xor,Bool.true_xor,
    Bool.not_false,Bool.not_true,if_true,mul_one,pow_two,← Complex.exp_add]
  all_goals push_cast
  all_goals simp only [mul_comm]
  all_goals first | ring1 | (congr 2; ring)
  all_goals simp only [Complex.exp_zero]

end QuantumAlgorithmResearch.RitzQuantumAccess
