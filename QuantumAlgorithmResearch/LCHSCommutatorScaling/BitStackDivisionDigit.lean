import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackDivisionDigitModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackArithmetic
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssembly
set_option backward.isDefEq.respectTransparency false
/-! A paid restoring-division digit, including unconditional physical execution. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open scoped Classical BigOperators

/-- The restoring invariant makes a single conditional subtraction sufficient. -/
theorem division_digit_decomposition (r d : ℕ) (b : Bool) (h : r < d) :
    let t := 2*r+b.toNat
    let q := decide (d ≤ t)
    let v := if d ≤ t then t-d else t
    t = d*q.toNat+v ∧ v < d := by
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  dsimp only
  by_cases ht : d ≤ 2*r+b.toNat <;> simp [ht] <;> omega

/-- Quotient and modulus form of the same one-digit identity. -/
theorem division_digit_div_mod (r d : ℕ) (b : Bool) (h : r < d) :
    let t := 2*r+b.toNat
    let q := decide (d ≤ t)
    let v := if d ≤ t then t-d else t
    q.toNat = t/d ∧ v = t%d ∧ v < d := by
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  dsimp only
  by_cases ht : d ≤ 2*r+b.toNat
  · have hhi : 2*r+b.toNat < 2*d := by omega
    have hd : (2*r+b.toNat)/d = 1 :=
      Nat.div_eq_of_lt_le (by simpa using ht) (by simpa using hhi)
    have hv : 2*r+b.toNat-d < d := by omega
    simp only [ht,decide_true,Bool.toNat_true,if_true]
    exact ⟨hd.symm, by rw [Nat.mod_eq_sub_mod ht,Nat.mod_eq_of_lt hv], hv⟩
  · have hl : 2*r+b.toNat < d := by omega
    simp [ht,Nat.div_eq_of_lt hl,Nat.mod_eq_of_lt hl,hl]

private def digitCfg (pc : Fin 67) (r d qb out rhs copy flag : List Bool) :
    BitStackConfig 67 10 := ⟨pc,![r,d,[],qb,out,rhs,copy,[],flag,[]]⟩

private theorem digit_copy1_spec :
    FragmentSpec binaryCopyProgram binaryDivisionDigitProgram
      (divisionDigitPC 7 (by decide)) divisionDigitCopyDivisor (fun _ => paidJump 16) := by
  intro i; fin_cases i <;> rfl

private theorem digit_copy2_spec :
    FragmentSpec binaryCopyProgram binaryDivisionDigitProgram
      (divisionDigitPC 16 (by decide)) divisionDigitCopyRemainder (fun _ => paidJump 25) := by
  intro i; fin_cases i <;> rfl

private theorem digit_compare_spec :
    FragmentSpec binaryUnsignedLeProgram binaryDivisionDigitProgram
      (divisionDigitPC 25 (by decide)) divisionDigitComparePorts (fun _ => paidJump 3) := by
  intro i; fin_cases i <;> rfl

private theorem digit_copy3_spec :
    FragmentSpec binaryCopyProgram binaryDivisionDigitProgram
      (divisionDigitPC 40 (by decide)) divisionDigitCopyDivisor (fun _ => paidJump 49) := by
  intro i; fin_cases i <;> rfl

private theorem digit_sub_spec :
    FragmentSpec binaryStackSubProgram binaryDivisionDigitProgram
      (divisionDigitPC 49 (by decide)) divisionDigitSubPorts (fun _ => paidJump 6) := by
  intro i; fin_cases i <;> rfl

private theorem digit_frame_div (v : Fin 3 → List Bool) (f : Fin 9 → List Bool) :
    framedTapes divisionDigitCopyDivisor v f = ![f 0,v 0,f 2,f 3,f 4,v 1,f 6,v 2,f 8] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at divisionDigitCopyDivisor v f 0
    | exact framed_at divisionDigitCopyDivisor v f 1
    | exact framed_at divisionDigitCopyDivisor v f 2
    | (apply framed_off; decide)

private theorem digit_frame_rem (v : Fin 3 → List Bool) (f : Fin 9 → List Bool) :
    framedTapes divisionDigitCopyRemainder v f = ![v 0,f 1,f 2,f 3,f 4,f 5,v 1,v 2,f 8] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at divisionDigitCopyRemainder v f 0
    | exact framed_at divisionDigitCopyRemainder v f 1
    | exact framed_at divisionDigitCopyRemainder v f 2
    | (apply framed_off; decide)

private theorem digit_frame_cmp (v : Fin 3 → List Bool) (f : Fin 9 → List Bool) :
    framedTapes divisionDigitComparePorts v f = ![f 0,f 1,f 2,f 3,f 4,v 0,v 1,f 7,v 2] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at divisionDigitComparePorts v f 0
    | exact framed_at divisionDigitComparePorts v f 1
    | exact framed_at divisionDigitComparePorts v f 2
    | (apply framed_off; decide)

private theorem digit_frame_sub (v : Fin 4 → List Bool) (f : Fin 9 → List Bool) :
    framedTapes divisionDigitSubPorts v f = ![v 0,f 1,f 2,f 3,v 3,v 1,f 6,v 2,f 8] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at divisionDigitSubPorts v f 0
    | exact framed_at divisionDigitSubPorts v f 1
    | exact framed_at divisionDigitSubPorts v f 2
    | exact framed_at divisionDigitSubPorts v f 3
    | (apply framed_off; decide)

private theorem digit_snoc (a b c d e f g h i : List Bool) :
    Fin.snoc (![a,b,c,d,e,f,g,h,i] : Fin 9 → List Bool) [] =
      ![a,b,c,d,e,f,g,h,i,[]] := by
  funext j; fin_cases j <;> rfl

private theorem digit_call {p k : ℕ}
    (P : Fin p → BitStackInstruction p k) (pc : Fin p ↪ Fin 67)
    (port : Fin k ↪ Fin 9) (target : Fin 67)
    (hs : FragmentSpec P binaryDivisionDigitProgram pc port (fun _ => paidJump target))
    (x y : BitStackConfig p k) (frame : Fin 9 → List Bool) (budget : ℕ)
    (hf : framedTapes port x.tapes frame = frame)
    (hr : bitStackRun P budget x = y) (hy : P y.pc = .halt) :
    ∃ steps, 0 < steps ∧ steps ≤ budget+1 ∧
      bitStackRun binaryDivisionDigitProgram steps ⟨pc x.pc,Fin.snoc frame []⟩ =
        ⟨target,Fin.snoc (framedTapes port y.tapes frame) []⟩ := by
  obtain ⟨steps,hpos,hb,he⟩ := paid_fragment_jump p 67 k 9 P
    binaryDivisionDigitProgram pc port (fun _ => paidJump target) hs x frame budget
    target (by rw [hr]; exact hy) rfl
  rw [hr] at he
  unfold embedFragment at he
  rw [hf] at he
  exact ⟨steps,hpos,hb,he⟩

private theorem digit_copy_divisor (r d qb : List Bool)
    (offset target : Fin 67) (h : offset.val+9 ≤ 67)
    (hs : FragmentSpec binaryCopyProgram binaryDivisionDigitProgram
      (divisionDigitPC offset.val h) divisionDigitCopyDivisor (fun _ => paidJump target)) :
    ∃ n, 0 < n ∧ n ≤ 5*d.length+3 ∧
      bitStackRun binaryDivisionDigitProgram n (digitCfg offset r d qb [] [] [] []) =
        digitCfg target r d qb [] d [] [] := by
  let f : Fin 9 → List Bool := ![r,d,[],qb,[],[],[],[],[]]
  obtain ⟨n,hp,hb,he⟩ := digit_call binaryCopyProgram
    (divisionDigitPC offset.val h) divisionDigitCopyDivisor target hs
    (binaryCopyInput d) (binaryCopyOutput d) f (5*d.length+2)
    (by rw [digit_frame_div]; rfl) (binary_stack_copy_execution d).1 rfl
  refine ⟨n,hp,by omega,?_⟩
  simpa [digit_frame_div,f,binaryCopyInput,binaryCopyOutput,divisionDigitPC,
    digit_snoc,digitCfg,Nat.add_zero] using he

private theorem digit_copy_remainder (r d : List Bool) :
    ∃ n, 0 < n ∧ n ≤ 5*r.length+3 ∧
      bitStackRun binaryDivisionDigitProgram n (digitCfg 16 r d [] [] d [] []) =
        digitCfg 25 r d [] [] d r [] := by
  let f : Fin 9 → List Bool := ![r,d,[],[],[],d,[],[],[]]
  obtain ⟨n,hp,hb,he⟩ := digit_call binaryCopyProgram
    (divisionDigitPC 16 (by decide)) divisionDigitCopyRemainder 25 digit_copy2_spec
    (binaryCopyInput r) (binaryCopyOutput r) f (5*r.length+2)
    (by rw [digit_frame_rem]; rfl) (binary_stack_copy_execution r).1 rfl
  refine ⟨n,hp,by omega,?_⟩
  simpa [digit_frame_rem,f,binaryCopyInput,binaryCopyOutput,divisionDigitPC,
    digit_snoc,digitCfg] using he

private theorem digit_compare (r d : List Bool) :
    ∃ n, 0 < n ∧ n ≤ 2*max d.length r.length+4 ∧
      bitStackRun binaryDivisionDigitProgram n (digitCfg 25 r d [] [] d r []) =
        digitCfg 3 r d [] [] [] [] [decide (binaryLSBValue d ≤ binaryLSBValue r)] := by
  let f : Fin 9 → List Bool := ![r,d,[],[],[],d,r,[],[]]
  obtain ⟨n,hp,hb,he⟩ := digit_call binaryUnsignedLeProgram
    (divisionDigitPC 25 (by decide)) divisionDigitComparePorts 3 digit_compare_spec
    (binaryUnsignedLeInput d r) (binaryUnsignedLeOutput d r) f
    (2*max d.length r.length+3) (by rw [digit_frame_cmp]; rfl)
    (binary_stack_comparison_execution.1.2 d r).1 rfl
  refine ⟨n,hp,by omega,?_⟩
  simpa [digit_frame_cmp,f,binaryUnsignedLeInput,binaryUnsignedLeOutput,
    divisionDigitPC,digit_snoc,digitCfg] using he

private theorem digit_sub (r d rhs : List Bool) (q : Bool) :
    ∃ n, 0 < n ∧ n ≤ 5*max r.length rhs.length+4 ∧
      bitStackRun binaryDivisionDigitProgram n (digitCfg 49 r d [q] [] rhs [] []) =
        binaryDivisionDigitOutput d q (binaryLSBValue r-binaryLSBValue rhs) := by
  let f : Fin 9 → List Bool := ![r,d,[],[q],[],rhs,[],[],[]]
  obtain ⟨n,hp,hb,he⟩ := digit_call binaryStackSubProgram
    (divisionDigitPC 49 (by decide)) divisionDigitSubPorts 6 digit_sub_spec
    (binaryStackArithmeticInput r rhs)
    (binaryStackArithmeticOutput (binaryLSBValue r-binaryLSBValue rhs)) f
    (5*max r.length rhs.length+3) (by rw [digit_frame_sub]; rfl)
    (binary_stack_arithmetic_execution.2 r rhs).1 rfl
  refine ⟨n,hp,by omega,?_⟩
  simpa [digit_frame_sub,f,binaryStackArithmeticInput,binaryStackArithmeticOutput,
    divisionDigitPC,digit_snoc,digitCfg,binaryDivisionDigitOutput] using he

private theorem digit_read (rs ds : List Bool) (b : Bool) :
    bitStackRun binaryDivisionDigitProgram 2 (binaryDivisionDigitInput rs ds b) =
      digitCfg 7 (b::rs) ds [] [] [] [] [] := by
  cases b <;>
    simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,binaryDivisionDigitProgram,
      binaryDivisionDigitInput,divisionDigitController,digitCfg] <;>
    (funext i; fin_cases i <;> simp)

private theorem digit_branch (r d : List Bool) (q : Bool) :
    bitStackRun binaryDivisionDigitProgram 2 (digitCfg 3 r d [] [] [] [] [q]) =
      digitCfg (if q then 40 else 49) r d [q] [] [] [] [] := by
  cases q <;>
    simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,binaryDivisionDigitProgram,
      divisionDigitController,digitCfg] <;>
    (funext i; fin_cases i <;> simp)

private theorem digit_run_add (m n : ℕ) (x : BitStackConfig 67 10) :
    bitStackRun binaryDivisionDigitProgram (m+n) x =
      bitStackRun binaryDivisionDigitProgram n (bitStackRun binaryDivisionDigitProgram m x) := by
  rw [Nat.add_comm m n,run_add]

private theorem digit_actual (rs ds : List Bool) (b : Bool) :
    ∃ n, n ≤ binaryDivisionDigitBudget rs ds ∧
      bitStackRun binaryDivisionDigitProgram n (binaryDivisionDigitInput rs ds b) =
        binaryDivisionDigitOutput ds
          (decide (binaryLSBValue ds ≤ 2*binaryLSBValue rs+b.toNat))
          (if binaryLSBValue ds ≤ 2*binaryLSBValue rs+b.toNat then
            2*binaryLSBValue rs+b.toNat-binaryLSBValue ds else
            2*binaryLSBValue rs+b.toNat) := by
  let r := b::rs
  let q := decide (binaryLSBValue ds ≤ binaryLSBValue r)
  have hv : binaryLSBValue r = 2*binaryLSBValue rs+b.toNat := by
    simp [r,binaryLSBValue,Nat.add_comm]
  obtain ⟨n1,_,h1,e1⟩ := digit_copy_divisor r ds [] 7 16 (by decide) digit_copy1_spec
  obtain ⟨n2,_,h2,e2⟩ := digit_copy_remainder r ds
  obtain ⟨n3,_,h3,e3⟩ := digit_compare r ds
  have hpre : bitStackRun binaryDivisionDigitProgram (2+n1+n2+n3+2)
      (binaryDivisionDigitInput rs ds b) =
      digitCfg (if q then 40 else 49) r ds [q] [] [] [] [] := by
    rw [digit_run_add _ 2,digit_run_add _ n3,digit_run_add _ n2,digit_run_add _ n1,
      digit_read,e1,e2,e3,digit_branch]
  by_cases hq : binaryLSBValue ds ≤ binaryLSBValue r
  · have hqt : q = true := by simp [q,hq]
    rw [hqt] at hpre
    simp only [if_true] at hpre
    obtain ⟨n4,_,h4,e4⟩ := digit_copy_divisor r ds [true] 40 49 (by decide) digit_copy3_spec
    obtain ⟨n5,_,h5,e5⟩ := digit_sub r ds ds true
    refine ⟨2+n1+n2+n3+2+n4+n5,?_,?_⟩
    · simp only [binaryDivisionDigitBudget,List.length_cons,r] at *
      have hm : max ds.length (rs.length+1) ≤ ds.length+rs.length+1 := by omega
      have hm' : max (rs.length+1) ds.length ≤ ds.length+rs.length+1 := by omega
      omega
    · rw [digit_run_add _ n5,digit_run_add _ n4,hpre,e4,e5]
      simp [hq,← hv]
  · have hqf : q = false := by simp [q,hq]
    rw [hqf] at hpre
    simp only [Bool.false_eq_true,if_false] at hpre
    obtain ⟨n5,_,h5,e5⟩ := digit_sub r ds [] false
    refine ⟨2+n1+n2+n3+2+n5,?_,?_⟩
    · simp only [binaryDivisionDigitBudget,List.length_cons,r,List.length_nil,max_zero] at *
      have hm : max ds.length (rs.length+1) ≤ ds.length+rs.length+1 := by omega
      omega
    · rw [digit_run_add _ n5,hpre,e5]
      simp [hq,← hv,binaryLSBValue]

private theorem digit_block_no_push {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 67) (ports : Fin k ↪ Fin 9)
    (target : Fin 67) (pc : Fin s) (i : Fin 10) (b : Bool) (next : Fin 67)
    (hi : divisionDigitBlock P offset h ports target pc = .push i b next) :
    i ≠ Fin.last 9 := by
  cases hp : P pc with
  | halt => simp [divisionDigitBlock,hp,paidJump] at hi
  | pop j empty zero one => simp [divisionDigitBlock,hp,mapInstruction] at hi
  | push j bit dest =>
    simp only [divisionDigitBlock,hp,mapInstruction] at hi
    cases hi
    exact Fin.castSucc_ne_last (ports j)

private theorem digit_no_push : NoPushFresh binaryDivisionDigitProgram := by
  intro pc i b next hi
  unfold binaryDivisionDigitProgram at hi
  split at hi
  · rename_i h
    have hp : pc.val < 7 := h
    interval_cases hv : pc.val <;>
      simp_all [divisionDigitController] <;>
      (rcases hi with ⟨rfl,rfl,rfl⟩; decide)
  · split at hi
    · exact digit_block_no_push _ _ _ _ _ _ _ _ _ hi
    · split at hi
      · exact digit_block_no_push _ _ _ _ _ _ _ _ _ hi
      · split at hi
        · exact digit_block_no_push _ _ _ _ _ _ _ _ _ hi
        · split at hi
          · exact digit_block_no_push _ _ _ _ _ _ _ _ _ hi
          · exact digit_block_no_push _ _ _ _ _ _ _ _ _ hi

private theorem digit_pad (m n : ℕ) (input output : BitStackConfig 67 10)
    (ho : binaryDivisionDigitProgram output.pc = .halt)
    (he : bitStackRun binaryDivisionDigitProgram m input = output) (hm : m ≤ n) :
    bitStackRun binaryDivisionDigitProgram n input = output := by
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm m extra,run_add,he,run_halt _ _ ho]

/-- G73: unconditional execution, paid canonical remainder, and restoring semantics. -/
theorem binary_stack_division_digit_execution : BinaryDivisionDigitContract := by
  intro rs ds b
  dsimp only
  obtain ⟨n,hn,he⟩ := digit_actual rs ds b
  have hh : binaryDivisionDigitProgram
      (binaryDivisionDigitOutput ds
        (decide (binaryLSBValue ds ≤ 2*binaryLSBValue rs+b.toNat))
        (if binaryLSBValue ds ≤ 2*binaryLSBValue rs+b.toNat then
          2*binaryLSBValue rs+b.toNat-binaryLSBValue ds else
          2*binaryLSBValue rs+b.toNat)).pc = .halt := rfl
  have hf := digit_pad _ _ _ _ hh he hn
  refine ⟨hf,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hf]; rfl
  · rw [hf]; rfl
  · rw [hf]; exact binary_lsb_value_bits _
  · rw [hf]; exact Nat.size_eq_bits_len _
  · rw [hf]
    intro i h1 h3 h4
    fin_cases i <;> simp_all [binaryDivisionDigitOutput]
  · rw [hf]; exact hh
  · intro extra
    exact digit_pad _ _ _ _ hh he (by omega)
  · intro k
    exact (fresh_and_space 67 9 binaryDivisionDigitProgram digit_no_push
      (binaryDivisionDigitInput rs ds b) rfl k).1
  · intro k hk
    have hs := (fresh_and_space 67 9 binaryDivisionDigitProgram digit_no_push
      (binaryDivisionDigitInput rs ds b) rfl k).2
    have hi : bitStackStoredBits (binaryDivisionDigitInput rs ds b) =
        rs.length+ds.length+1 := by
      simp [bitStackStoredBits,binaryDivisionDigitInput,Fin.sum_univ_succ,Nat.add_assoc]
    rw [hi] at hs
    omega
  · exact division_digit_div_mod (binaryLSBValue rs) (binaryLSBValue ds) b

end QuantumAlgorithmResearch.LCHSCommutatorScaling
