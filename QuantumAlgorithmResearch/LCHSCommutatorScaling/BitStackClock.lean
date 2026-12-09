import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackClockModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCanonical
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssembly
set_option backward.isDefEq.respectTransparency false
/-! Actual primitive execution of the binary-to-unary precision clock.
The runtime is output-sensitive: the decoded value counts physically emitted
bits. Arbitrary high zero padding and empty tapes are accepted. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackAssembly

private def clockCfg (pc : Fin 8) (xs out scratch : List Bool) : BitStackConfig 8 3 :=
  ⟨pc, ![xs,out,scratch]⟩

private theorem clock_upd0 (xs out scratch bs : List Bool) :
    Function.update ![xs,out,scratch] (0 : Fin 3) bs = ![bs,out,scratch] := by
  funext i; fin_cases i <;> simp
private theorem clock_upd1 (xs out scratch bs : List Bool) :
    Function.update ![xs,out,scratch] (1 : Fin 3) bs = ![xs,bs,scratch] := by
  funext i; fin_cases i <;> simp
private theorem clock_upd2 (xs out scratch bs : List Bool) :
    Function.update ![xs,out,scratch] (2 : Fin 3) bs = ![xs,out,bs] := by
  funext i; fin_cases i <;> simp

private theorem clock_replicate_cons (k : ℕ) (xs : List Bool) :
    List.replicate k true ++ true::xs = true::(List.replicate k true ++ xs) := by
  induction k <;> simp_all [List.replicate_succ]

private theorem clock_scan_false (xs out scratch : List Bool) :
    bitStackRun binaryClockProgram 2 (clockCfg 0 (false::xs) out scratch) =
      clockCfg 0 xs out (true::scratch) := by
  simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,binaryClockProgram,
    clockCfg,clock_upd0,clock_upd2]

private theorem clock_scan (k : ℕ) (xs out scratch : List Bool) :
    bitStackRun binaryClockProgram (2*k)
      (clockCfg 0 (List.replicate k false ++ xs) out scratch) =
      clockCfg 0 xs out (List.replicate k true ++ scratch) := by
  induction k generalizing scratch with
  | zero => simp [bitStackRun,clockCfg]
  | succ k ih =>
    have ht : 2*(k+1) = 2*k+2 := by omega
    rw [ht,run_add]
    simp only [List.replicate_succ,List.cons_append] at *
    rw [clock_scan_false,ih]
    rw [clock_replicate_cons]

private theorem clock_restore_one (xs out scratch : List Bool) :
    bitStackRun binaryClockProgram 2 (clockCfg 3 xs out (true::scratch)) =
      clockCfg 3 (true::xs) out scratch := by
  simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,binaryClockProgram,
    clockCfg,clock_upd0,clock_upd2]

private theorem clock_restore (k : ℕ) (xs out : List Bool) :
    bitStackRun binaryClockProgram (2*k+1)
      (clockCfg 3 xs out (List.replicate k true)) =
      clockCfg 5 (List.replicate k true ++ xs) out [] := by
  induction k generalizing xs with
  | zero => simp [bitStackRun,bitStackStep,binaryClockProgram,clockCfg]
  | succ k ih =>
    have ht : 2*(k+1)+1 = (2*k+1)+2 := by omega
    rw [ht,run_add,List.replicate_succ,clock_restore_one,ih]
    rw [clock_replicate_cons]
    rfl

private theorem clock_decrement (k : ℕ) (tail out : List Bool) :
    bitStackRun binaryClockProgram (4*k+4)
      (clockCfg 0 (List.replicate k false ++ true::tail) out []) =
      clockCfg 0 (List.replicate k true ++ false::tail) (true::out) [] := by
  have ht : 4*k+4 = ((1+(2*k+1))+2)+(2*k) := by omega
  have hone : bitStackRun binaryClockProgram 2 (clockCfg 0 (true::tail) out
      (List.replicate k true)) = clockCfg 3 (false::tail) out (List.replicate k true) := by
    simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,binaryClockProgram,
      clockCfg,clock_upd0]
  rw [ht,run_add binaryClockProgram (1+(2*k+1)+2) (2*k),clock_scan]
  simp only [List.append_nil]
  rw [run_add binaryClockProgram (1+(2*k+1)) 2,hone,
    run_add binaryClockProgram 1 (2*k+1),clock_restore]
  simp [bitStackRun,bitStackStep,binaryClockProgram,clockCfg,clock_upd1]

private theorem clock_drain (scratch out : List Bool) :
    bitStackRun binaryClockProgram (scratch.length+1) (clockCfg 6 [] out scratch) =
      clockCfg 7 [] out [] := by
  induction scratch with
  | nil => simp [bitStackRun,bitStackStep,binaryClockProgram,clockCfg]
  | cons b scratch ih =>
    have ht : (b::scratch).length+1 = (scratch.length+1)+1 := by simp
    have hs : bitStackRun binaryClockProgram 1 (clockCfg 6 [] out (b::scratch)) =
        clockCfg 6 [] out scratch := by
      cases b <;> simp [bitStackRun,bitStackStep,binaryClockProgram,clockCfg,clock_upd2]
    rw [ht,run_add,hs,ih]

private theorem clock_zero (m : ℕ) (out : List Bool) :
    bitStackRun binaryClockProgram (3*m+2)
      (clockCfg 0 (List.replicate m false) out []) = clockCfg 7 [] out [] := by
  have ht : 3*m+2 = ((m+1)+1)+(2*m) := by omega
  have hs : bitStackRun binaryClockProgram 1
      (clockCfg 0 [] out (List.replicate m true)) =
      clockCfg 6 [] out (List.replicate m true) := by
    simp [bitStackRun,bitStackStep,binaryClockProgram,clockCfg]
  have hscan := clock_scan m [] out []
  simp only [List.append_nil] at hscan
  rw [ht,run_add binaryClockProgram (m+1+1) (2*m),hscan,
    run_add binaryClockProgram (m+1) 1,hs]
  simpa using clock_drain (List.replicate m true) out

private theorem clock_zero_encoding (xs : List Bool) (hv : binaryLSBValue xs = 0) :
    xs = List.replicate xs.length false := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | false =>
      have hz : binaryLSBValue xs = 0 := by simp [binaryLSBValue] at hv; omega
      simp [List.replicate_succ,← ih hz]
    | true => simp [binaryLSBValue] at hv

private theorem clock_positive_encoding (xs : List Bool) (hv : 0 < binaryLSBValue xs) :
    ∃ k tail, xs = List.replicate k false ++ true::tail := by
  induction xs with
  | nil => simp [binaryLSBValue] at hv
  | cons b xs ih =>
    cases b with
    | false =>
      have hp : 0 < binaryLSBValue xs := by simp [binaryLSBValue] at hv; omega
      obtain ⟨k,tail,h⟩ := ih hp
      exact ⟨k+1,tail,by simp [List.replicate_succ,h]⟩
    | true => exact ⟨0,xs,by simp⟩

private theorem clock_decrement_value (k : ℕ) (tail : List Bool) :
    binaryLSBValue (List.replicate k true ++ false::tail)+1 =
      binaryLSBValue (List.replicate k false ++ true::tail) := by
  induction k with
  | zero => simp [binaryLSBValue]; omega
  | succ k ih =>
    simp only [List.replicate_succ,List.cons_append,binaryLSBValue,
      Bool.toNat_true,Bool.toNat_false,zero_add]
    omega

/-- A suffix of already emitted bits is preserved; every additional clock bit
is paid for by a successful physical decrement and a state-5 push. -/
private theorem clock_finish (xs out : List Bool) :
    ∃ steps : ℕ,
      steps ≤ 4*binaryLSBValue xs*(xs.length+1)+3*xs.length+2 ∧
      bitStackRun binaryClockProgram steps (clockCfg 0 xs out []) =
        clockCfg 7 [] (List.replicate (binaryLSBValue xs) true ++ out) [] := by
  generalize hv : binaryLSBValue xs = p
  induction p using Nat.strong_induction_on generalizing xs out with
  | h p ih =>
    by_cases hp : p = 0
    · have hz := clock_zero_encoding xs (hv.trans hp)
      refine ⟨3*xs.length+2,by simp [hp],?_⟩
      have hr := clock_zero xs.length out
      rw [← hz] at hr
      simpa only [hp,List.replicate_zero,List.nil_append] using hr
    · obtain ⟨k,tail,hx⟩ := clock_positive_encoding xs (by omega)
      let ys := List.replicate k true ++ false::tail
      have hd : binaryLSBValue ys+1 = p := by
        dsimp [ys]
        rw [clock_decrement_value,← hx,hv]
      have hl : ys.length = xs.length := by simp [ys,hx]
      obtain ⟨steps,hsteps,hrun⟩ := ih (binaryLSBValue ys) (by omega) ys (true::out) rfl
      refine ⟨steps+(4*k+4),?_,?_⟩
      · have hk : k ≤ xs.length := by simp [hx]
        rw [hl] at hsteps
        nlinarith
      · rw [run_add binaryClockProgram steps (4*k+4)]
        have hloop := clock_decrement k tail out
        rw [← hx] at hloop
        rw [hloop,hrun]
        rw [← hd,List.replicate_succ]
        congr 1
        exact clock_replicate_cons _ _

private theorem clock_budget_run (xs out : List Bool) :
    bitStackRun binaryClockProgram (binaryClockBudget xs) (clockCfg 0 xs out []) =
      clockCfg 7 [] (List.replicate (binaryLSBValue xs) true ++ out) [] := by
  obtain ⟨steps,hsteps,hrun⟩ := clock_finish xs out
  have hb : steps ≤ binaryClockBudget xs := by
    unfold binaryClockBudget
    nlinarith
  have ht : binaryClockBudget xs = (binaryClockBudget xs-steps)+steps := by omega
  rw [ht,run_add,hrun]
  exact run_halt binaryClockProgram _ (by rfl) _

private theorem clock_execution (xs : List Bool) :
    bitStackRun binaryClockProgram (binaryClockBudget xs) (binaryClockInput xs) =
      binaryClockOutput (binaryLSBValue xs) := by
  simpa only [binaryClockInput,binaryClockOutput,clockCfg,List.append_nil]
    using clock_budget_run xs []

/-- G67: the eight-state primitive machine consumes every binary input,
physically emits its decoded number of clock bits, clears scratch, and halts.
The bound is output-sensitive, including arbitrary empty or padded inputs. -/
theorem binary_stack_clock_generation_execution : BinaryClockGenerationPackage := by
  constructor
  · intro xs
    dsimp only
    have hr := clock_execution xs
    refine ⟨hr,?_,?_,?_,?_,?_,?_,?_⟩
    · simp [hr,binaryClockOutput]
    · simp [hr,binaryClockOutput]
    · simp [hr,binaryClockOutput]
    · simp [hr,binaryClockOutput]
    · rw [hr]; rfl
    · intro extra
      rw [Nat.add_comm (binaryClockBudget xs) extra,run_add,hr]
      exact run_halt binaryClockProgram _ (by rfl) extra
    · intro k hk
      have hs := run_stored binaryClockProgram (binaryClockInput xs) k
      have hi : bitStackStoredBits (binaryClockInput xs) = xs.length := by
        simp [bitStackStoredBits,binaryClockInput,Fin.sum_univ_succ]
      rw [hi] at hs
      omega
  · intro p
    dsimp only
    have hr := clock_execution p.bits
    rw [binary_lsb_value_bits] at hr
    refine ⟨hr,?_⟩
    simp [hr,binaryClockOutput]

end QuantumAlgorithmResearch.LCHSCommutatorScaling
