import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSignedDivisionModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackLongDivision
set_option backward.isDefEq.respectTransparency false
/-! Paid physical signed division, including remainder detection, carry, and
canonical sign normalization. Intermediate component halts are paid exits. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open scoped Classical BigOperators

private def sdCfg (pc : Fin 223) (a ds r q : List Bool) : BitStackConfig 223 15 :=
  ⟨pc,![a,ds,r,q,[],[],[],[],[],[],[],[],[],[],[]]⟩

private theorem sd_add (m n : ℕ) (x : BitStackConfig 223 15) :
    bitStackRun binarySignedDivisionProgram (m+n) x =
      bitStackRun binarySignedDivisionProgram n (bitStackRun binarySignedDivisionProgram m x) := by
  rw [Nat.add_comm m n,run_add]

local macro "sd_steps" : tactic => `(tactic|
  (simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,
    binarySignedDivisionProgram,signedDivisionController,sdCfg] <;>
    first | rfl | (funext i; fin_cases i <;> simp)))

private def sdOffset (neg : Bool) : ℕ := if neg then 119 else 15
private def sdExit (neg : Bool) : Fin 223 := if neg then 3 else 1
private def sdPC (neg : Bool) : Fin 104 ↪ Fin 223 :=
  signedDivisionPC (sdOffset neg) (by cases neg <;> decide)

private theorem sd_spec (neg : Bool) :
    FragmentSpec binaryLongDivisionProgram binarySignedDivisionProgram
      (sdPC neg) signedDivisionPorts (fun _ => paidJump (sdExit neg)) := by
  cases neg <;> intro i <;> fin_cases i <;> rfl

private theorem sd_frame (v f : Fin 14 → List Bool) :
    framedTapes signedDivisionPorts v f = v := by
  funext i
  exact framed_at signedDivisionPorts v f i

private theorem sd_snoc (a b c d e f g h i j k l m n z : List Bool) :
    Fin.snoc (![a,b,c,d,e,f,g,h,i,j,k,l,m,n] : Fin 14 → List Bool) z =
      ![a,b,c,d,e,f,g,h,i,j,k,l,m,n,z] := by
  funext t; fin_cases t <;> rfl

private theorem sd_entry (neg : Bool) (xs ds : List Bool) :
    bitStackRun binarySignedDivisionProgram 1 (binarySignedDivisionInput neg xs ds) =
      sdCfg (if neg then 119 else 15) xs ds [] [] := by
  cases neg <;> simp [binarySignedDivisionInput] <;> sd_steps

private theorem sd_core (neg : Bool) (xs ds : List Bool) (hd : 0 < binaryLSBValue ds) :
    ∃ n, n ≤ binaryLongDivisionBudget xs ds+1 ∧
      bitStackRun binarySignedDivisionProgram n
        (sdCfg (if neg then 119 else 15) xs ds [] []) =
      sdCfg (sdExit neg) [] ds (binaryLSBValue xs%binaryLSBValue ds).bits
        (binaryLSBValue xs/binaryLSBValue ds).bits := by
  let frame : Fin 14 → List Bool := ![xs,ds,[],[],[],[],[],[],[],[],[],[],[],[]]
  have hr := (binary_stack_long_division_execution.1 xs ds hd).1
  obtain ⟨n,_,hb,he⟩ := paid_fragment_jump 104 223 14 14
    binaryLongDivisionProgram binarySignedDivisionProgram (sdPC neg) signedDivisionPorts
    (fun _ => paidJump (sdExit neg)) (sd_spec neg) (binaryLongDivisionInput xs ds) frame
    (binaryLongDivisionBudget xs ds) (sdExit neg) (by rw [hr]; rfl) rfl
  rw [hr] at he
  refine ⟨n,hb,?_⟩
  cases neg <;>
    convert he using 1 <;>
      simp [embedFragment, sd_frame, binaryLongDivisionInput,
        binaryLongDivisionOutput, frame, sdPC, signedDivisionPC, sdOffset, sd_snoc, sdCfg]

private theorem sd_drain (ds r q : List Bool) :
    bitStackRun binarySignedDivisionProgram (r.length+1) (sdCfg 1 [] ds r q) =
      sdCfg 2 [] ds [] q := by
  induction r with
  | nil => sd_steps
  | cons b r ih =>
    have hs : bitStackRun binarySignedDivisionProgram 1 (sdCfg 1 [] ds (b::r) q) =
        sdCfg 1 [] ds r q := by cases b <;> sd_steps
    rw [List.length_cons,show r.length+1+1 = 1+(r.length+1) by omega,sd_add,hs,ih]

private theorem sd_drain4 (ds r q : List Bool) :
    bitStackRun binarySignedDivisionProgram (r.length+1) (sdCfg 4 [] ds r q) =
      sdCfg 5 [] ds [] q := by
  induction r with
  | nil => sd_steps
  | cons b r ih =>
    have hs : bitStackRun binarySignedDivisionProgram 1 (sdCfg 4 [] ds (b::r) q) =
        sdCfg 4 [] ds r q := by cases b <;> sd_steps
    rw [List.length_cons,show r.length+1+1 = 1+(r.length+1) by omega,sd_add,hs,ih]

private theorem sd_scan (ds r q : List Bool) :
    bitStackRun binarySignedDivisionProgram (r.length+1) (sdCfg 3 [] ds r q) =
      sdCfg (if binaryLSBValue r = 0 then 9 else 5) [] ds [] q := by
  induction r with
  | nil => sd_steps
  | cons b r ih =>
    cases b with
    | false =>
      have hs : bitStackRun binarySignedDivisionProgram 1 (sdCfg 3 [] ds (false::r) q) =
          sdCfg 3 [] ds r q := by sd_steps
      rw [List.length_cons,show r.length+1+1 = 1+(r.length+1) by omega,sd_add,hs,ih]
      simp [binaryLSBValue]
    | true =>
      have hs : bitStackRun binarySignedDivisionProgram 1 (sdCfg 3 [] ds (true::r) q) =
          sdCfg 4 [] ds r q := by sd_steps
      rw [List.length_cons,show r.length+1+1 = 1+(r.length+1) by omega,sd_add,hs,sd_drain4]
      simp [binaryLSBValue]

private def sdInc : List Bool → List Bool
  | [] => [true]
  | false::xs => true::xs
  | true::xs => false::sdInc xs

private theorem sd_inc_bits (n : ℕ) : sdInc n.bits = (n+1).bits := by
  induction n using Nat.binaryRec' with
  | zero => simp [sdInc]
  | bit b n hn ih =>
    cases b with
    | false =>
      have hn' : n ≠ 0 := by intro h; have := hn h; contradiction
      simp [Nat.bit, Nat.bit0_bits n hn',sdInc]
    | true =>
      have hp : n+1 ≠ 0 := by omega
      change sdInc (2*n+1).bits = (2*n+1+1).bits
      rw [Nat.bit1_bits,sdInc,ih,show 2*n+1+1 = 2*(n+1) by omega,Nat.bit0_bits _ hp]

private theorem sd_rep (k : ℕ) (q : List Bool) :
    List.replicate k false ++ false::q = false::(List.replicate k false++q) := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [List.replicate_succ,List.cons_append] using congrArg (List.cons false) ih

private theorem sd_restore (ds q : List Bool) (k : ℕ) :
    bitStackRun binarySignedDivisionProgram (2*k+1)
      (sdCfg 8 (List.replicate k false) ds [] q) =
      sdCfg 9 [] ds [] (List.replicate k false++q) := by
  induction k generalizing q with
  | zero => sd_steps
  | succ k ih =>
    have hs : bitStackRun binarySignedDivisionProgram 2
        (sdCfg 8 (List.replicate (k+1) false) ds [] q) =
        sdCfg 8 (List.replicate k false) ds [] (false::q) := by
      simp only [List.replicate_succ]; sd_steps
    rw [show 2*(k+1)+1 = 2+(2*k+1) by omega,sd_add,hs,ih]
    congr 1
    simpa only [List.replicate_succ,List.cons_append] using sd_rep k q

private theorem sd_carry (ds xs : List Bool) (k : ℕ) :
    ∃ n, n ≤ 4*xs.length+2*k+3 ∧
      bitStackRun binarySignedDivisionProgram n
        (sdCfg 5 (List.replicate k false) ds [] xs) =
        sdCfg 9 [] ds [] (List.replicate k false++sdInc xs) := by
  induction xs generalizing k with
  | nil =>
    refine ⟨2+(2*k+1),by simp; omega,?_⟩
    have hs : bitStackRun binarySignedDivisionProgram 2
        (sdCfg 5 (List.replicate k false) ds [] []) =
        sdCfg 8 (List.replicate k false) ds [] [true] := by sd_steps
    rw [sd_add,hs,sd_restore]; rfl
  | cons b xs ih =>
    cases b with
    | false =>
      refine ⟨2+(2*k+1),by simp; omega,?_⟩
      have hs : bitStackRun binarySignedDivisionProgram 2
          (sdCfg 5 (List.replicate k false) ds [] (false::xs)) =
          sdCfg 8 (List.replicate k false) ds [] (true::xs) := by sd_steps
      rw [sd_add,hs,sd_restore]; rfl
    | true =>
      obtain ⟨n,hn,he⟩ := ih (k+1)
      refine ⟨2+n,by simp only [List.length_cons]; omega,?_⟩
      have hs : bitStackRun binarySignedDivisionProgram 2
          (sdCfg 5 (List.replicate k false) ds [] (true::xs)) =
          sdCfg 5 (List.replicate (k+1) false) ds [] xs := by
        simp only [List.replicate_succ]; sd_steps
      rw [sd_add,hs,he]
      congr 1
      simpa only [sdInc,List.replicate_succ,List.cons_append] using (sd_rep k (sdInc xs)).symm

private def sdNumber (neg : Bool) (n : ℕ) : ℤ := if neg then -(n : ℤ) else n

private theorem sd_bits_nil (n : ℕ) : n.bits = [] ↔ n = 0 := by
  constructor
  · intro h
    have hv := binary_lsb_value_bits n
    rw [h] at hv
    exact hv.symm
  · intro h; subst n; rfl

private theorem sd_finish_raw (ds bits : List Bool) :
    bitStackRun binarySignedDivisionProgram 3 (sdCfg 9 [] ds [] bits) =
      sdCfg 14 [] ds [] (if bits = [] then [false] else true::bits) := by
  cases bits with
  | nil => sd_steps
  | cons b bs => cases b <;> sd_steps

private theorem sd_canonical (neg : Bool) (n : ℕ) :
    (if n.bits = [] then [false] else neg::n.bits) =
      decide (sdNumber neg n < 0)::(sdNumber neg n).natAbs.bits := by
  by_cases hn : n = 0
  · subst n; cases neg <;> simp [sdNumber]
  · have hp : 0 < n := Nat.pos_of_ne_zero hn
    cases neg <;> simp [sdNumber,sd_bits_nil,hn,hp]

private theorem sd_finish (ds : List Bool) (n : ℕ) :
    bitStackRun binarySignedDivisionProgram 3 (sdCfg 9 [] ds [] n.bits) =
      binarySignedDivisionOutput ds (sdNumber true n) := by
  rw [sd_finish_raw,sd_canonical]
  rfl

private theorem sd_positive (ds : List Bool) (r q : ℕ) :
    bitStackRun binarySignedDivisionProgram (r.bits.length+2)
      (sdCfg 1 [] ds r.bits q.bits) =
      binarySignedDivisionOutput ds (sdNumber false q) := by
  have hs : bitStackRun binarySignedDivisionProgram 1 (sdCfg 2 [] ds [] q.bits) =
      binarySignedDivisionOutput ds (sdNumber false q) := by
    simp [binarySignedDivisionOutput,sdNumber]; sd_steps
  rw [show r.bits.length+2 = (r.bits.length+1)+1 by omega,sd_add,sd_drain,hs]

private theorem sd_negative (ds : List Bool) (r q : ℕ) :
    ∃ n, n ≤ r.bits.length+4*q.bits.length+7 ∧
      bitStackRun binarySignedDivisionProgram n (sdCfg 3 [] ds r.bits q.bits) =
        binarySignedDivisionOutput ds (sdNumber true (q+if r=0 then 0 else 1)) := by
  have hs := sd_scan ds r.bits q.bits
  rw [binary_lsb_value_bits] at hs
  by_cases hr : r = 0
  · rw [if_pos hr] at hs
    refine ⟨(r.bits.length+1)+3,by omega,?_⟩
    rw [sd_add,hs,sd_finish]
    simp only [if_pos hr,Nat.add_zero]
  · rw [if_neg hr] at hs
    obtain ⟨n,hn,he⟩ := sd_carry ds q.bits 0
    simp only [List.replicate_zero,List.nil_append,Nat.mul_zero,Nat.add_zero,sd_inc_bits] at he hn
    refine ⟨(r.bits.length+1)+n+3,by omega,?_⟩
    rw [sd_add _ 3,sd_add,hs,he,sd_finish]
    simp only [if_neg hr]

private theorem sd_semantics (neg : Bool) (a d : ℕ) (hd : 0 < d) :
    (if neg then -(a : ℤ) else (a : ℤ))/(d : ℤ) =
      sdNumber neg (a/d+if neg then (if a%d=0 then 0 else 1) else 0) := by
  cases neg with
  | false => simp [sdNumber,Int.natCast_ediv]
  | true =>
    have h := Int.neg_ediv (a := (a : ℤ)) (b := (d : ℤ))
    rw [Int.sign_eq_one_of_pos (by exact_mod_cast hd)] at h
    simp only [Int.natCast_dvd_natCast,Nat.dvd_iff_mod_eq_zero] at h
    simp only [if_true,sdNumber]
    rw [h]
    split <;> simp_all [Int.natCast_ediv,Int.sub_eq_add_neg,add_comm]

private theorem sd_bits_bound (a : ℕ) (xs : List Bool) (ha : a ≤ binaryLSBValue xs) :
    a.bits.length ≤ xs.length := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr (ha.trans_lt (binary_lsb_value_lt_pow_length xs))

private theorem sd_pad (m n : ℕ) (input output : BitStackConfig 223 15)
    (ho : binarySignedDivisionProgram output.pc = .halt)
    (he : bitStackRun binarySignedDivisionProgram m input = output) (hm : m ≤ n) :
    bitStackRun binarySignedDivisionProgram n input = output := by
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm m extra,run_add,he,run_halt _ _ ho]

private theorem sd_actual (neg : Bool) (xs ds : List Bool) (hd : 0 < binaryLSBValue ds) :
    bitStackRun binarySignedDivisionProgram (binarySignedDivisionBudget xs ds)
      (binarySignedDivisionInput neg xs ds) =
        binarySignedDivisionOutput ds (binarySignedValue neg xs/(binaryLSBValue ds : ℤ)) := by
  let q := binaryLSBValue xs/binaryLSBValue ds
  let r := binaryLSBValue xs%binaryLSBValue ds
  have hq : q.bits.length ≤ xs.length := sd_bits_bound q xs (Nat.div_le_self _ _)
  have hr : r.bits.length ≤ ds.length := sd_bits_bound r ds (Nat.le_of_lt (Nat.mod_lt _ hd))
  obtain ⟨n,hn,he⟩ := sd_core neg xs ds hd
  have hv := sd_semantics neg (binaryLSBValue xs) (binaryLSBValue ds) hd
  change binarySignedValue neg xs/(binaryLSBValue ds : ℤ) =
    sdNumber neg (q+if neg then (if r=0 then 0 else 1) else 0) at hv
  rw [hv]
  cases neg with
  | false =>
    simp only [Bool.false_eq_true,if_false,Nat.add_zero,sdExit] at he ⊢
    have hrun : bitStackRun binarySignedDivisionProgram (1+n+(r.bits.length+2))
        (binarySignedDivisionInput false xs ds) = binarySignedDivisionOutput ds (sdNumber false q) := by
      rw [sd_add _ (r.bits.length+2),sd_add 1 n,sd_entry]
      simp only [Bool.false_eq_true,if_false]
      rw [he,sd_positive]
    exact sd_pad _ _ _ _ rfl hrun (by unfold binarySignedDivisionBudget; omega)
  | true =>
    simp only [if_true,sdExit] at he ⊢
    obtain ⟨k,hk,hkexec⟩ := sd_negative ds r q
    have hrun : bitStackRun binarySignedDivisionProgram (1+n+k)
        (binarySignedDivisionInput true xs ds) =
          binarySignedDivisionOutput ds (sdNumber true (q+if r=0 then 0 else 1)) := by
      rw [sd_add _ k,sd_add 1 n,sd_entry]
      simp only [if_true]
      rw [he,hkexec]
    exact sd_pad _ _ _ _ rfl hrun (by unfold binarySignedDivisionBudget; omega)

private theorem sd_no_push_block (offset : ℕ) (h : offset+104 ≤ 223)
    (target : Fin 223) (pc : Fin 104) (i : Fin 15) (b : Bool) (next : Fin 223)
    (hi : signedDivisionBlock offset h target pc = .push i b next) : i ≠ Fin.last 14 := by
  cases hp : binaryLongDivisionProgram pc with
  | halt => simp [signedDivisionBlock,hp,paidJump] at hi
  | pop j empty zero one => simp [signedDivisionBlock,hp,mapInstruction] at hi
  | push j bit dest =>
    simp only [signedDivisionBlock,hp,mapInstruction] at hi
    cases hi
    exact Fin.castSucc_ne_last (signedDivisionPorts j)

private theorem sd_no_push : NoPushFresh binarySignedDivisionProgram := by
  intro pc i b next hi
  unfold binarySignedDivisionProgram at hi
  split at hi
  · rename_i h
    interval_cases hv : pc.val <;> simp_all [signedDivisionController] <;>
      (rcases hi with ⟨rfl,rfl,rfl⟩; decide)
  · split at hi
    · exact sd_no_push_block _ _ _ _ _ _ _ hi
    · exact sd_no_push_block _ _ _ _ _ _ _ hi

private theorem sd_decode (z : ℤ) :
    binarySignedTapeValue (decide (z<0)::z.natAbs.bits) = z := by
  by_cases hz : z < 0
  · simp [binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,abs_of_neg hz]
  · simp [binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,
      abs_of_nonneg (le_of_not_gt hz)]

/-- G75: physical signed Euclidean division for arbitrary physical magnitude
and positive divisor tapes, with canonical output and all prefix bounds. -/
theorem binary_stack_signed_division_execution : BinarySignedDivisionPackage := by
  have hc : BinarySignedDivisionContract := by
    intro neg xs ds hd
    dsimp only
    have he := sd_actual neg xs ds hd
    refine ⟨he,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [he]; rfl
    · rw [he]; exact sd_decode _
    · rw [he]
      simp [binarySignedDivisionOutput,Nat.size_eq_bits_len,Nat.add_comm]
    · rw [he]; rfl
    · rw [he]
      intro i h1 h3
      fin_cases i <;> simp_all [binarySignedDivisionOutput]
    · rw [he]; rfl
    · intro extra
      exact sd_pad _ _ _ _ rfl he (by omega)
    · intro k
      exact (fresh_and_space 223 14 binarySignedDivisionProgram sd_no_push
        (binarySignedDivisionInput neg xs ds) rfl k).1
    · intro k hk
      have hs := (fresh_and_space 223 14 binarySignedDivisionProgram sd_no_push
        (binarySignedDivisionInput neg xs ds) rfl k).2
      have hi : bitStackStoredBits (binarySignedDivisionInput neg xs ds) =
          xs.length+ds.length+1 := by
        simp [bitStackStoredBits,binarySignedDivisionInput,Fin.sum_univ_succ]
        omega
      rw [hi] at hs
      omega
  refine ⟨hc,?_⟩
  intro x ds hd
  dsimp only
  have hx : binarySignedValue (decide (x<0)) x.natAbs.bits = x := sd_decode x
  have h := hc (decide (x<0)) x.natAbs.bits ds hd
  dsimp only at h
  rw [hx] at h
  exact ⟨h.1,h.2.2.1⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling
