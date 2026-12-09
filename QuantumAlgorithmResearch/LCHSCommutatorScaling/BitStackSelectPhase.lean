import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSelectPhaseModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssembly
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackArithmetic
set_option backward.isDefEq.respectTransparency false
/-! Paid header/magnitude inspection and actual two-bit SELECT phases. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 500000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackAssembly
open scoped Classical BigOperators

private def rawInput (b0 b1 b2 : Bool) (x0 x1 x2 : List Bool) : BitStackConfig 32 7 :=
  ⟨0,![b0::x0,b1::x1,b2::x2,[],[],[],[]]⟩
private def rawOutput (b0 b1 b2 : Bool) (x0 x1 x2 : List Bool) : BitStackConfig 32 7 :=
  ⟨31,![b0::x0,b1::x1,b2::x2,[b0,false],if x1=[] then [false,false] else [b1,true],[b2,false],[]]⟩

private theorem raw_run (b0 b1 b2 : Bool) (x0 x1 x2 : List Bool) :
    bitStackRun binarySelectPhaseProgram 14 (rawInput b0 b1 b2 x0 x1 x2) =
      rawOutput b0 b1 b2 x0 x1 x2 := by
  cases b0 <;> cases b1 <;> cases b2
  all_goals
    cases x1 with
    | nil =>
        simp [rawInput,rawOutput,bitStackRun,Function.iterate_succ_apply,bitStackStep,binarySelectPhaseProgram]
        all_goals first | rfl | (funext i; fin_cases i <;> simp [Function.update])
    | cons b bs =>
        cases b <;> simp [rawInput,rawOutput,bitStackRun,Function.iterate_succ_apply,bitStackStep,binarySelectPhaseProgram]
        all_goals first | rfl | (funext i; fin_cases i <;> simp [Function.update])

private theorem bits_empty (z : ℤ) : z.natAbs.bits=[] ↔ z=0 := by
  constructor
  · intro h
    have hv := binary_lsb_value_bits z.natAbs
    rw [h] at hv
    change 0=z.natAbs at hv
    exact Int.natAbs_eq_zero.mp hv.symm
  · rintro rfl; rfl

private theorem actual_run (C : Fin 3 → ℤ) :
    bitStackRun binarySelectPhaseProgram 14 (binarySelectPhaseInput C) = binarySelectPhaseOutput C := by
  have h := raw_run (decide (C 0<0)) (decide (C 1<0)) (decide (C 2<0))
    (C 0).natAbs.bits (C 1).natAbs.bits (C 2).natAbs.bits
  have hi : rawInput (decide (C 0<0)) (decide (C 1<0)) (decide (C 2<0))
    (C 0).natAbs.bits (C 1).natAbs.bits (C 2).natAbs.bits = binarySelectPhaseInput C := rfl
  have ho : rawOutput (decide (C 0<0)) (decide (C 1<0)) (decide (C 2<0))
      (C 0).natAbs.bits (C 1).natAbs.bits (C 2).natAbs.bits = binarySelectPhaseOutput C := by
    simp [rawOutput,binarySelectPhaseOutput,selectPhaseCode,bits_empty]
  rw [hi,ho] at h
  exact h

private theorem real_code (z : ℤ) : selectPhaseCodeValue [decide (z<0),false] =
    rationalRealSignPhase (z : ℚ) := by
  have hq : (z : ℚ)<0 ↔ z<0 := by exact_mod_cast (Iff.rfl : z<0 ↔ z<0)
  by_cases h : z<0 <;> simp [selectPhaseCodeValue,rationalRealSignPhase,hq,h]

private theorem imag_code (z : ℤ) :
    selectPhaseCodeValue (if z=0 then [false,false] else [decide (z<0),true]) =
      rationalImagSignPhase (z : ℚ) := by
  have hq : (z : ℚ)<0 ↔ z<0 := by exact_mod_cast (Iff.rfl : z<0 ↔ z<0)
  have hz : (z : ℚ)=0 ↔ z=0 := by exact_mod_cast (Iff.rfl : z=0 ↔ z=0)
  by_cases h : z=0 <;> by_cases hn : z<0 <;>
    simp [selectPhaseCodeValue,rationalImagSignPhase,hq,hz,h,hn]

private theorem output_table (C : Fin 3 → ℤ) :
    selectPhaseTableData (binarySelectPhaseOutput C) =
      rationalSelectPhaseTable (C 0 : ℚ) (C 1 : ℚ) (C 2 : ℚ) := by
  funext x y
  simp [selectPhaseTableData,rationalSelectPhaseTable,binarySelectPhaseOutput,
    selectPhaseCode,real_code,imag_code]

private theorem no_push_fresh : NoPushFresh binarySelectPhaseProgram := by
  intro pc i b next hi
  unfold binarySelectPhaseProgram at hi
  fin_cases pc <;> cases hi <;> decide

/-- Full finite execution, original-source preservation and the native phase table. -/
theorem binary_stack_select_phase_execution : BinarySelectPhaseContract := by
  intro C
  have hr := actual_run C
  have hs := fresh_and_space 32 6 binarySelectPhaseProgram no_push_fresh (binarySelectPhaseInput C) rfl
  have hi : bitStackStoredBits (binarySelectPhaseInput C) =
      (C 0).natAbs.size+(C 1).natAbs.size+(C 2).natAbs.size+3 := by
    simp [bitStackStoredBits,binarySelectPhaseInput,Fin.sum_univ_succ,Nat.size_eq_bits_len]
    omega
  with_reducible refine ⟨hr,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hr]; intro i; fin_cases i <;> rfl
  · rw [hr]; intro i; fin_cases i <;> rfl
  · rw [hr]; intro i; fin_cases i
    · rfl
    · change (if C 1=0 then [false,false] else [decide (C 1<0),true]).length=2
      split_ifs <;> rfl
    · rfl
  · rw [hr]; exact output_table C
  · rw [hr]; rfl
  · intro extra
    rw [Nat.add_comm 14 extra,run_add,hr]
    exact run_halt binarySelectPhaseProgram _ rfl _
  · intro j; exact (hs j).1
  · intro j hj
    have h := (hs j).2
    rw [hi] at h
    exact h.trans (Nat.add_le_add_left hj _)

end QuantumAlgorithmResearch.LCHSCommutatorScaling
