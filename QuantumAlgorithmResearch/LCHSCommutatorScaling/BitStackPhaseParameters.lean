import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackPhaseParametersModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackArithmetic
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCopy
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssembly
set_option backward.isDefEq.respectTransparency false
/-! Physical binary phase parameter generation, including paid normalization. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open scoped Classical BigOperators

private def inc : List Bool → List Bool
  | [] => [true]
  | false :: t => true :: t
  | true :: t => false :: inc t

private def carry : List Bool → ℕ
  | true :: t => carry t + 1
  | _ => 0

private theorem inc_bits (c : ℕ) : inc c.bits = (c+1).bits := by
  induction c using Nat.binaryRec' with
  | zero => simp [inc]
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn]
    cases b with
    | false => simp [inc,Nat.bit,Nat.bit1_bits]
    | true =>
      simp only [inc,ih,Nat.bit_true]
      rw [show 2*n+1+1 = 2*(n+1) by omega, Nat.bit0_bits _ (by omega)]

private theorem carry_le (bs : List Bool) : carry bs ≤ bs.length := by
  induction bs with
  | nil => simp [carry]
  | cons b bs ih => cases b <;> simp [carry] <;> omega

private theorem bits_length_le (c : ℕ) : c.bits.length ≤ c := by
  induction c using Nat.binaryRec' with
  | zero => simp
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn, List.length_cons]
    cases b <;> simp only [Nat.bit_false,Nat.bit_true]
    · have : n ≠ 0 := by intro h; have := hn h; contradiction
      omega
    · omega

private def cfg (pc : Fin 121) (a b r k p d x y n z : List Bool) :
    BitStackConfig 121 11 := ⟨pc,![a,b,r,k,p,d,x,y,n,z,[]]⟩

private theorem cfg_update (a b r k p d x y n z v : List Bool) :
    Function.update (![a,b,r,k,p,d,x,y,n,z,[]] : Fin 11 → List Bool) 3 v =
      ![a,b,r,v,p,d,x,y,n,z,[]] ∧
    Function.update (![a,b,r,k,p,d,x,y,n,z,[]] : Fin 11 → List Bool) 5 v =
      ![a,b,r,k,p,v,x,y,n,z,[]] ∧
    Function.update (![a,b,r,k,p,d,x,y,n,z,[]] : Fin 11 → List Bool) 7 v =
      ![a,b,r,k,p,d,x,v,n,z,[]] ∧
    Function.update (![a,b,r,k,p,d,x,y,n,z,[]] : Fin 11 → List Bool) 8 v =
      ![a,b,r,k,p,d,x,y,v,z,[]] := by
  repeat' constructor
  all_goals funext i; fin_cases i <;> simp

private theorem replicate_cons (t : ℕ) (k : List Bool) :
    List.replicate t false ++ false::k = false::(List.replicate t false ++ k) := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [List.replicate_succ] using congrArg (List.cons false) ih

private theorem restore (a b r k p d x n z : List Bool) (t : ℕ) :
    bitStackRun binaryPhaseParametersProgram (2*t+1)
      (cfg 61 a b r k p d x (List.replicate t false) n z) =
      cfg 63 a b r (List.replicate t false ++ k) p d x [] n z := by
  induction t generalizing k with
  | zero => simp [bitStackRun,bitStackStep,binaryPhaseParametersProgram,cfg]
  | succ t ih =>
    rw [show 2*(t+1)+1 = (2*t+1)+1+1 by omega,run_succ,run_succ]
    simp only [List.replicate_succ]
    simpa [bitStackStep,binaryPhaseParametersProgram,cfg,(cfg_update _ _ _ _ _ _ _ _ _ _ _).2.2.1,
      (cfg_update _ _ _ _ _ _ _ _ _ _ _).1,List.replicate_succ,
      List.replicate_add, List.append_assoc,replicate_cons] using ih (false::k)

private theorem increment (a b r k p d x n z : List Bool) (t : ℕ) :
    bitStackRun binaryPhaseParametersProgram (4*carry k+2*t+3)
      (cfg 58 a b r k p d x (List.replicate t false) n z) =
      cfg 63 a b r (List.replicate t false ++ inc k) p d x [] n z := by
  induction k generalizing t with
  | nil =>
    rw [show 4*carry []+2*t+3 = (2*t+1)+1+1 by simp [carry] <;> omega,
      run_succ,run_succ]
    simpa [bitStackStep,binaryPhaseParametersProgram,cfg,inc,
      (cfg_update _ _ _ _ _ _ _ _ _ _ _).1] using restore a b r [true] p d x n z t
  | cons bit k ih =>
    cases bit with
    | false =>
      rw [show 4*carry (false::k)+2*t+3 = (2*t+1)+1+1 by simp [carry] <;> omega,
        run_succ,run_succ]
      simpa [bitStackStep,binaryPhaseParametersProgram,cfg,inc,
        (cfg_update _ _ _ _ _ _ _ _ _ _ _).1] using restore a b r (true::k) p d x n z t
    | true =>
      rw [show 4*carry (true::k)+2*t+3 = (4*carry k+2*(t+1)+3)+1+1 by simp [carry] <;> omega,
        run_succ,run_succ]
      simpa [bitStackStep,binaryPhaseParametersProgram,cfg,inc,List.replicate_succ,
        (cfg_update _ _ _ _ _ _ _ _ _ _ _).1,
        (cfg_update _ _ _ _ _ _ _ _ _ _ _).2.2.1,List.replicate_add,List.append_assoc,replicate_cons]
        using ih (t+1)

private theorem scan (a b r p x z : List Bool) (ns : List Bool) (c D : ℕ)
    (hD : 0 < D) :
    ∃ t ≤ ns.length*(4*(c+ns.length)+5)+1,
      bitStackRun binaryPhaseParametersProgram t (cfg 57 a b r c.bits p D.bits x [] ns z) =
        cfg 64 a b r (c+ns.length).bits p (D*2^ns.length).bits x [] [] z := by
  induction ns generalizing c D with
  | nil =>
    refine ⟨1,by simp,?_⟩
    simp [bitStackRun,bitStackStep,binaryPhaseParametersProgram,cfg]
  | cons bit ns ih =>
    obtain ⟨t,ht,he⟩ := ih (c+1) (2*D) (by omega)
    have hc := increment a b r c.bits p D.bits x ns z 0
    simp only [Nat.mul_zero,Nat.add_zero,List.replicate_zero,List.nil_append,inc_bits] at hc
    have hpop : bitStackRun binaryPhaseParametersProgram 1
        (cfg 57 a b r c.bits p D.bits x [] (bit::ns) z) =
        cfg 58 a b r c.bits p D.bits x [] ns z := by
      cases bit <;> simp [bitStackRun,bitStackStep,binaryPhaseParametersProgram,cfg,
        (cfg_update _ _ _ _ _ _ _ _ _ _ _).2.2.2]
    have hshift : bitStackRun binaryPhaseParametersProgram 1
        (cfg 63 a b r (c+1).bits p D.bits x [] ns z) =
        cfg 57 a b r (c+1).bits p (2*D).bits x [] ns z := by
      simp [bitStackRun,bitStackStep,binaryPhaseParametersProgram,cfg,
        (cfg_update _ _ _ _ _ _ _ _ _ _ _).2.1,Nat.bit0_bits D hD.ne']
    refine ⟨t+1+(4*carry c.bits+3)+1,?_,?_⟩
    · have hb := (carry_le c.bits).trans (bits_length_le c)
      simp only [List.length_cons] at *
      nlinarith
    · rw [run_add _ _ 1,hpop,run_add,hc,run_add, hshift,he]
      congr 1
      · congr 1; simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      · congr 1; simp [pow_succ]; ring

private theorem block_spec {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 121) (ports : Fin k ↪ Fin 10)
    (target : Fin 121) (i : Fin s) :
    phaseParametersBlock P offset h ports target i =
      if P i = .halt then paidJump target else
        mapInstruction (phaseParametersPC offset h) (reservedPorts ports) (P i) := by
  unfold phaseParametersBlock
  cases P i <;> simp

private theorem spec_copyN : FragmentSpec binaryCopyProgram binaryPhaseParametersProgram
    (phaseParametersPC 0 (by decide)) phaseParametersCopyN (fun _ => paidJump 9) := by
  intro i
  have hi := i.isLt
  simpa only [binaryPhaseParametersProgram,phaseParametersPC,Function.Embedding.coeFn_mk,
    show i.val < 9 by omega,
    dif_pos,dif_neg,if_pos,if_neg,Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 0 (by decide) phaseParametersCopyN 9 i

private theorem spec_canonN : FragmentSpec binaryStackAddProgram binaryPhaseParametersProgram
    (phaseParametersPC 10 (by decide)) phaseParametersCanonN (fun _ => paidJump 28) := by
  intro i
  have hi := i.isLt
  simpa [binaryPhaseParametersProgram,phaseParametersPC,Function.Embedding.coeFn_mk,
    show ¬ (10+i.val < 9) by omega, show ¬ (10+i.val = 9) by omega, show 10+i.val < 28 by omega,
    dif_pos,dif_neg,if_pos,if_neg,Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryStackAddProgram 10 (by decide) phaseParametersCanonN 28 i

private theorem spec_copyD : FragmentSpec binaryCopyProgram binaryPhaseParametersProgram
    (phaseParametersPC 28 (by decide)) phaseParametersCopyD (fun _ => paidJump 37) := by
  intro i
  have hi := i.isLt
  simpa [binaryPhaseParametersProgram,phaseParametersPC,Function.Embedding.coeFn_mk,
    show ¬ (28+i.val < 9) by omega, show ¬ (28+i.val = 9) by omega, show ¬ (28+i.val < 28) by omega, show 28+i.val < 37 by omega,
    dif_pos,dif_neg,if_pos,if_neg,Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 28 (by decide) phaseParametersCopyD 37 i

private theorem spec_canonD : FragmentSpec binaryStackAddProgram binaryPhaseParametersProgram
    (phaseParametersPC 37 (by decide)) phaseParametersCanonD (fun _ => paidJump 55) := by
  intro i
  have hi := i.isLt
  simpa [binaryPhaseParametersProgram,phaseParametersPC,Function.Embedding.coeFn_mk,
    show ¬ (37+i.val < 9) by omega, show ¬ (37+i.val = 9) by omega, show ¬ (37+i.val < 28) by omega, show ¬ (37+i.val < 37) by omega, show 37+i.val < 55 by omega,
    dif_pos,dif_neg,if_pos,if_neg,Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryStackAddProgram 37 (by decide) phaseParametersCanonD 55 i

private theorem spec_copyK : FragmentSpec binaryCopyProgram binaryPhaseParametersProgram
    (phaseParametersPC 64 (by decide)) phaseParametersCopyK (fun _ => paidJump 73) := by
  intro i
  have hi := i.isLt
  simpa [binaryPhaseParametersProgram,phaseParametersPC,Function.Embedding.coeFn_mk,
    show ¬ (64+i.val < 9) by omega, show ¬ (64+i.val = 9) by omega, show ¬ (64+i.val < 28) by omega, show ¬ (64+i.val < 37) by omega, show ¬ (64+i.val < 55) by omega, show ¬ (64+i.val = 55) by omega, show ¬ (64+i.val = 56) by omega, show ¬ (64+i.val = 57) by omega, show ¬ (64+i.val = 58) by omega, show ¬ (64+i.val = 59) by omega, show ¬ (64+i.val = 60) by omega, show ¬ (64+i.val = 61) by omega, show ¬ (64+i.val = 62) by omega, show ¬ (64+i.val = 63) by omega, show 64+i.val < 73 by omega,
    dif_pos,dif_neg,if_pos,if_neg,Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 64 (by decide) phaseParametersCopyK 73 i

private theorem spec_addOne : FragmentSpec binaryStackAddProgram binaryPhaseParametersProgram
    (phaseParametersPC 74 (by decide)) phaseParametersAddOne (fun _ => paidJump 92) := by
  intro i
  have hi := i.isLt
  simpa [binaryPhaseParametersProgram,phaseParametersPC,Function.Embedding.coeFn_mk,
    show ¬ (74+i.val < 9) by omega, show ¬ (74+i.val = 9) by omega, show ¬ (74+i.val < 28) by omega, show ¬ (74+i.val < 37) by omega, show ¬ (74+i.val < 55) by omega, show ¬ (74+i.val = 55) by omega, show ¬ (74+i.val = 56) by omega, show ¬ (74+i.val = 57) by omega, show ¬ (74+i.val = 58) by omega, show ¬ (74+i.val = 59) by omega, show ¬ (74+i.val = 60) by omega, show ¬ (74+i.val = 61) by omega, show ¬ (74+i.val = 62) by omega, show ¬ (74+i.val = 63) by omega, show ¬ (74+i.val < 73) by omega, show ¬ (74+i.val = 73) by omega, show 74+i.val < 92 by omega,
    dif_pos,dif_neg,if_pos,if_neg,Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryStackAddProgram 74 (by decide) phaseParametersAddOne 92 i

private theorem spec_copyR : FragmentSpec binaryCopyProgram binaryPhaseParametersProgram
    (phaseParametersPC 93 (by decide)) phaseParametersCopyR (fun _ => paidJump 102) := by
  intro i
  have hi := i.isLt
  simpa [binaryPhaseParametersProgram,phaseParametersPC,Function.Embedding.coeFn_mk,
    show ¬ (93+i.val < 9) by omega, show ¬ (93+i.val = 9) by omega, show ¬ (93+i.val < 28) by omega, show ¬ (93+i.val < 37) by omega, show ¬ (93+i.val < 55) by omega, show ¬ (93+i.val = 55) by omega, show ¬ (93+i.val = 56) by omega, show ¬ (93+i.val = 57) by omega, show ¬ (93+i.val = 58) by omega, show ¬ (93+i.val = 59) by omega, show ¬ (93+i.val = 60) by omega, show ¬ (93+i.val = 61) by omega, show ¬ (93+i.val = 62) by omega, show ¬ (93+i.val = 63) by omega, show ¬ (93+i.val < 73) by omega, show ¬ (93+i.val = 73) by omega, show ¬ (93+i.val < 92) by omega, show ¬ (93+i.val = 92) by omega, show 93+i.val < 102 by omega,
    dif_pos,dif_neg,if_pos,if_neg,Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryCopyProgram 93 (by decide) phaseParametersCopyR 102 i

private theorem spec_addR : FragmentSpec binaryStackAddProgram binaryPhaseParametersProgram
    (phaseParametersPC 102 (by decide)) phaseParametersAddR (fun _ => paidJump 120) := by
  intro i
  have hi := i.isLt
  simpa [binaryPhaseParametersProgram,phaseParametersPC,Function.Embedding.coeFn_mk,
    show ¬ (102+i.val < 9) by omega, show ¬ (102+i.val = 9) by omega, show ¬ (102+i.val < 28) by omega, show ¬ (102+i.val < 37) by omega, show ¬ (102+i.val < 55) by omega, show ¬ (102+i.val = 55) by omega, show ¬ (102+i.val = 56) by omega, show ¬ (102+i.val = 57) by omega, show ¬ (102+i.val = 58) by omega, show ¬ (102+i.val = 59) by omega, show ¬ (102+i.val = 60) by omega, show ¬ (102+i.val = 61) by omega, show ¬ (102+i.val = 62) by omega, show ¬ (102+i.val = 63) by omega, show ¬ (102+i.val < 73) by omega, show ¬ (102+i.val = 73) by omega, show ¬ (102+i.val < 92) by omega, show ¬ (102+i.val = 92) by omega, show ¬ (102+i.val < 102) by omega, show 102+i.val < 120 by omega,
    dif_pos,dif_neg,if_pos,if_neg,Nat.zero_add,Nat.add_sub_cancel_left] using
    block_spec binaryStackAddProgram 102 (by decide) phaseParametersAddR 120 i

private theorem snoc_vec (a b r k p d x y n z : List Bool) :
    Fin.snoc (![a,b,r,k,p,d,x,y,n,z] : Fin 10 → List Bool) [] =
      ![a,b,r,k,p,d,x,y,n,z,[]] := by
  funext i; fin_cases i <;> simp

/-- The actual counter subroutine. This is a local-state result, not the full G79 input contract. -/
theorem binary_phase_parameters_increment_execution (a b r p d x ns z : List Bool) (c : ℕ) :
    ∃ t ≤ 4*c.bits.length+3,
      bitStackRun binaryPhaseParametersProgram t
        (⟨58,![a,b,r,c.bits,p,d,x,[],ns,z,[]]⟩ : BitStackConfig 121 11) =
        ⟨63,![a,b,r,(c+1).bits,p,d,x,[],ns,z,[]]⟩ := by
  have h := increment a b r c.bits p d x ns z 0
  refine ⟨4*carry c.bits+3,?_,?_⟩
  · have hc := carry_le c.bits
    omega
  · simpa only [cfg,Nat.mul_zero,Nat.add_zero,List.replicate_zero,List.nil_append,inc_bits]
      using h

/-- Actual significant-bit scan and denominator shifting from the specified internal state.
It preserves the other ports and clears the input scan/scratch tapes. The source-to-state
setup and the complete G79 input/output package are established below by the full execution theorem. -/
theorem binary_phase_parameters_scan_execution (a b r p x z : List Bool)
    (ns : List Bool) (c D : ℕ) (hD : 0 < D) :
    ∃ t ≤ ns.length*(4*(c+ns.length)+5)+1,
      bitStackRun binaryPhaseParametersProgram t
        (⟨57,![a,b,r,c.bits,p,D.bits,x,[],ns,z,[]]⟩ : BitStackConfig 121 11) =
        ⟨64,![a,b,r,(c+ns.length).bits,p,(D*2^ns.length).bits,x,[],[],z,[]]⟩ := by
  exact scan a b r p x z ns c D hD


/-- A compact presentation of the ten nonreserved tapes used for assembly. -/
private def phaseFrame (a b r k p d x y n z : List Bool) : Fin 10 → List Bool :=
  fun i => match i.val with
  | 0 => a | 1 => b | 2 => r | 3 => k | 4 => p | 5 => d
  | 6 => x | 7 => y | 8 => n | _ => z

private def acfg (pc : Fin 121) (a b r k p d x y n z : List Bool) :
    BitStackConfig 121 11 := ⟨pc,Fin.snoc (phaseFrame a b r k p d x y n z) []⟩

private theorem acfg_eq_cfg (pc : Fin 121) (a b r k p d x y n z : List Bool) :
    acfg pc a b r k p d x y n z = cfg pc a b r k p d x y n z := by
  unfold acfg cfg
  apply congrArg (fun ts : Fin 11 → List Bool => (⟨pc,ts⟩ : BitStackConfig 121 11))
  funext i
  fin_cases i <;> simp [phaseFrame,Fin.snoc]

private theorem phase_paid_call {s k : ℕ}
    (P : Fin s → BitStackInstruction s k)
    (R : Fin 121 → BitStackInstruction 121 11)
    (pc : Fin s ↪ Fin 121) (port : Fin k ↪ Fin 10) (target : Fin 121)
    (spec : FragmentSpec P R pc port (fun _ => paidJump target))
    (x y : BitStackConfig s k) (frame : Fin 10 → List Bool) (budget : ℕ)
    (hr : bitStackRun P budget x = y) (hy : P y.pc = .halt)
    (B : ℕ) (hB : budget+1 ≤ B)
    (a b : BitStackConfig 121 11)
    (ha : embedFragment pc port x frame = a)
    (hb : (⟨target,Fin.snoc (framedTapes port y.tapes frame) []⟩ :
      BitStackConfig 121 11) = b) :
    ∃ t ≤ B, bitStackRun R t a = b := by
  have hhalt : P (bitStackRun P budget x).pc = .halt := by rw [hr]; exact hy
  obtain ⟨t,_,ht,he⟩ := paid_fragment_jump s 121 k 10 P R pc port
    (fun _ => paidJump target) spec x frame budget target hhalt rfl
  rw [hr,ha,hb] at he
  exact ⟨t,ht.trans hB,he⟩

private theorem call_copyN (a b r k p d n z : List Bool) :
    ∃ t ≤ 5*a.length+3, bitStackRun binaryPhaseParametersProgram t
      (acfg 0 a b r k p d [] [] n z) = acfg 9 a b r k p d a [] n z  := by
  let f := phaseFrame (a) (b) (r) (k) (p) (d) ([]) ([]) (n) (z)
  have hf : framedTapes phaseParametersCopyN (binaryCopyInput a).tapes f = f := by
    have hv : (binaryCopyInput a).tapes = fun i => f (phaseParametersCopyN i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes phaseParametersCopyN (binaryCopyOutput a).tapes f =
      phaseFrame (a) (b) (r) (k) (p) (d) (a) ([]) (n) (z) := by
    funext j; fin_cases j
    · exact framed_at phaseParametersCopyN (binaryCopyOutput a).tapes f 0
    · exact framed_off phaseParametersCopyN (binaryCopyOutput a).tapes f 1 (by decide)
    · exact framed_off phaseParametersCopyN (binaryCopyOutput a).tapes f 2 (by decide)
    · exact framed_off phaseParametersCopyN (binaryCopyOutput a).tapes f 3 (by decide)
    · exact framed_off phaseParametersCopyN (binaryCopyOutput a).tapes f 4 (by decide)
    · exact framed_off phaseParametersCopyN (binaryCopyOutput a).tapes f 5 (by decide)
    · exact framed_at phaseParametersCopyN (binaryCopyOutput a).tapes f 1
    · exact framed_at phaseParametersCopyN (binaryCopyOutput a).tapes f 2
    · exact framed_off phaseParametersCopyN (binaryCopyOutput a).tapes f 8 (by decide)
    · exact framed_off phaseParametersCopyN (binaryCopyOutput a).tapes f 9 (by decide)
  have hin : embedFragment (phaseParametersPC 0 (by decide)) phaseParametersCopyN
      (binaryCopyInput a) f = acfg 0 (a) (b) (r) (k) (p) (d) ([]) ([]) (n) (z) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨9,Fin.snoc (framedTapes phaseParametersCopyN
      (binaryCopyOutput a).tapes f) []⟩ : BitStackConfig 121 11) =
      acfg 9 (a) (b) (r) (k) (p) (d) (a) ([]) (n) (z) := by
    rw [ho]
    rfl
  have hc := binary_stack_copy_execution a
  exact @phase_paid_call 9 3 binaryCopyProgram binaryPhaseParametersProgram
    (phaseParametersPC 0 (by decide)) phaseParametersCopyN 9 spec_copyN
    (binaryCopyInput a) (binaryCopyOutput a) f (5*a.length+2) hc.1 rfl
    (5*a.length+3) (by omega)
    (acfg 0 (a) (b) (r) (k) (p) (d) ([]) ([]) (n) (z)) (acfg 9 (a) (b) (r) (k) (p) (d) (a) ([]) (n) (z)) hin hout

private theorem call_canonN (a b r k p d x z : List Bool) :
    ∃ t ≤ 5*max x.length z.length+7, bitStackRun binaryPhaseParametersProgram t
      (acfg 10 a b r k p d x [] [] z) = acfg 28 a b r k p d [] [] (binaryLSBValue x+binaryLSBValue z).bits []  := by
  let f := phaseFrame (a) (b) (r) (k) (p) (d) (x) ([]) ([]) (z)
  have hf : framedTapes phaseParametersCanonN (binaryStackArithmeticInput x z).tapes f = f := by
    have hv : (binaryStackArithmeticInput x z).tapes = fun i => f (phaseParametersCanonN i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes phaseParametersCanonN (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue z)).tapes f =
      phaseFrame (a) (b) (r) (k) (p) (d) ([]) ([]) ((binaryLSBValue x+binaryLSBValue z).bits) ([]) := by
    funext j; fin_cases j
    · exact framed_off phaseParametersCanonN (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue z)).tapes f 0 (by decide)
    · exact framed_off phaseParametersCanonN (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue z)).tapes f 1 (by decide)
    · exact framed_off phaseParametersCanonN (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue z)).tapes f 2 (by decide)
    · exact framed_off phaseParametersCanonN (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue z)).tapes f 3 (by decide)
    · exact framed_off phaseParametersCanonN (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue z)).tapes f 4 (by decide)
    · exact framed_off phaseParametersCanonN (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue z)).tapes f 5 (by decide)
    · exact framed_at phaseParametersCanonN (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue z)).tapes f 0
    · exact framed_at phaseParametersCanonN (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue z)).tapes f 2
    · exact framed_at phaseParametersCanonN (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue z)).tapes f 3
    · exact framed_at phaseParametersCanonN (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue z)).tapes f 1
  have hin : embedFragment (phaseParametersPC 10 (by decide)) phaseParametersCanonN
      (binaryStackArithmeticInput x z) f = acfg 10 (a) (b) (r) (k) (p) (d) (x) ([]) ([]) (z) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨28,Fin.snoc (framedTapes phaseParametersCanonN
      (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue z)).tapes f) []⟩ : BitStackConfig 121 11) =
      acfg 28 (a) (b) (r) (k) (p) (d) ([]) ([]) ((binaryLSBValue x+binaryLSBValue z).bits) ([]) := by
    rw [ho]
    rfl
  have hc := binary_stack_arithmetic_execution.1 x z
  exact @phase_paid_call 18 4 binaryStackAddProgram binaryPhaseParametersProgram
    (phaseParametersPC 10 (by decide)) phaseParametersCanonN 28 spec_canonN
    (binaryStackArithmeticInput x z) (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue z)) f (5*max x.length z.length+6) hc.1 rfl
    (5*max x.length z.length+7) (by omega)
    (acfg 10 (a) (b) (r) (k) (p) (d) (x) ([]) ([]) (z)) (acfg 28 (a) (b) (r) (k) (p) (d) ([]) ([]) ((binaryLSBValue x+binaryLSBValue z).bits) ([])) hin hout

private theorem call_copyD (a b r k p d n z : List Bool) :
    ∃ t ≤ 5*b.length+3, bitStackRun binaryPhaseParametersProgram t
      (acfg 28 a b r k p d [] [] n z) = acfg 37 a b r k p d b [] n z  := by
  let f := phaseFrame (a) (b) (r) (k) (p) (d) ([]) ([]) (n) (z)
  have hf : framedTapes phaseParametersCopyD (binaryCopyInput b).tapes f = f := by
    have hv : (binaryCopyInput b).tapes = fun i => f (phaseParametersCopyD i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes phaseParametersCopyD (binaryCopyOutput b).tapes f =
      phaseFrame (a) (b) (r) (k) (p) (d) (b) ([]) (n) (z) := by
    funext j; fin_cases j
    · exact framed_off phaseParametersCopyD (binaryCopyOutput b).tapes f 0 (by decide)
    · exact framed_at phaseParametersCopyD (binaryCopyOutput b).tapes f 0
    · exact framed_off phaseParametersCopyD (binaryCopyOutput b).tapes f 2 (by decide)
    · exact framed_off phaseParametersCopyD (binaryCopyOutput b).tapes f 3 (by decide)
    · exact framed_off phaseParametersCopyD (binaryCopyOutput b).tapes f 4 (by decide)
    · exact framed_off phaseParametersCopyD (binaryCopyOutput b).tapes f 5 (by decide)
    · exact framed_at phaseParametersCopyD (binaryCopyOutput b).tapes f 1
    · exact framed_at phaseParametersCopyD (binaryCopyOutput b).tapes f 2
    · exact framed_off phaseParametersCopyD (binaryCopyOutput b).tapes f 8 (by decide)
    · exact framed_off phaseParametersCopyD (binaryCopyOutput b).tapes f 9 (by decide)
  have hin : embedFragment (phaseParametersPC 28 (by decide)) phaseParametersCopyD
      (binaryCopyInput b) f = acfg 28 (a) (b) (r) (k) (p) (d) ([]) ([]) (n) (z) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨37,Fin.snoc (framedTapes phaseParametersCopyD
      (binaryCopyOutput b).tapes f) []⟩ : BitStackConfig 121 11) =
      acfg 37 (a) (b) (r) (k) (p) (d) (b) ([]) (n) (z) := by
    rw [ho]
    rfl
  have hc := binary_stack_copy_execution b
  exact @phase_paid_call 9 3 binaryCopyProgram binaryPhaseParametersProgram
    (phaseParametersPC 28 (by decide)) phaseParametersCopyD 37 spec_copyD
    (binaryCopyInput b) (binaryCopyOutput b) f (5*b.length+2) hc.1 rfl
    (5*b.length+3) (by omega)
    (acfg 28 (a) (b) (r) (k) (p) (d) ([]) ([]) (n) (z)) (acfg 37 (a) (b) (r) (k) (p) (d) (b) ([]) (n) (z)) hin hout

private theorem call_canonD (a b r k p x n z : List Bool) :
    ∃ t ≤ 5*max x.length z.length+7, bitStackRun binaryPhaseParametersProgram t
      (acfg 37 a b r k p [] x [] n z) = acfg 55 a b r k p (binaryLSBValue x+binaryLSBValue z).bits [] [] n []  := by
  let f := phaseFrame (a) (b) (r) (k) (p) ([]) (x) ([]) (n) (z)
  have hf : framedTapes phaseParametersCanonD (binaryStackArithmeticInput x z).tapes f = f := by
    have hv : (binaryStackArithmeticInput x z).tapes = fun i => f (phaseParametersCanonD i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes phaseParametersCanonD (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue z)).tapes f =
      phaseFrame (a) (b) (r) (k) (p) ((binaryLSBValue x+binaryLSBValue z).bits) ([]) ([]) (n) ([]) := by
    funext j; fin_cases j
    · exact framed_off phaseParametersCanonD (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue z)).tapes f 0 (by decide)
    · exact framed_off phaseParametersCanonD (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue z)).tapes f 1 (by decide)
    · exact framed_off phaseParametersCanonD (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue z)).tapes f 2 (by decide)
    · exact framed_off phaseParametersCanonD (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue z)).tapes f 3 (by decide)
    · exact framed_off phaseParametersCanonD (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue z)).tapes f 4 (by decide)
    · exact framed_at phaseParametersCanonD (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue z)).tapes f 3
    · exact framed_at phaseParametersCanonD (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue z)).tapes f 0
    · exact framed_at phaseParametersCanonD (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue z)).tapes f 2
    · exact framed_off phaseParametersCanonD (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue z)).tapes f 8 (by decide)
    · exact framed_at phaseParametersCanonD (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue z)).tapes f 1
  have hin : embedFragment (phaseParametersPC 37 (by decide)) phaseParametersCanonD
      (binaryStackArithmeticInput x z) f = acfg 37 (a) (b) (r) (k) (p) ([]) (x) ([]) (n) (z) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨55,Fin.snoc (framedTapes phaseParametersCanonD
      (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue z)).tapes f) []⟩ : BitStackConfig 121 11) =
      acfg 55 (a) (b) (r) (k) (p) ((binaryLSBValue x+binaryLSBValue z).bits) ([]) ([]) (n) ([]) := by
    rw [ho]
    rfl
  have hc := binary_stack_arithmetic_execution.1 x z
  exact @phase_paid_call 18 4 binaryStackAddProgram binaryPhaseParametersProgram
    (phaseParametersPC 37 (by decide)) phaseParametersCanonD 55 spec_canonD
    (binaryStackArithmeticInput x z) (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue z)) f (5*max x.length z.length+6) hc.1 rfl
    (5*max x.length z.length+7) (by omega)
    (acfg 37 (a) (b) (r) (k) (p) ([]) (x) ([]) (n) (z)) (acfg 55 (a) (b) (r) (k) (p) ((binaryLSBValue x+binaryLSBValue z).bits) ([]) ([]) (n) ([])) hin hout

private theorem call_copyK (a b r k p d n z : List Bool) :
    ∃ t ≤ 5*k.length+3, bitStackRun binaryPhaseParametersProgram t
      (acfg 64 a b r k p d [] [] n z) = acfg 73 a b r k p d k [] n z  := by
  let f := phaseFrame (a) (b) (r) (k) (p) (d) ([]) ([]) (n) (z)
  have hf : framedTapes phaseParametersCopyK (binaryCopyInput k).tapes f = f := by
    have hv : (binaryCopyInput k).tapes = fun i => f (phaseParametersCopyK i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes phaseParametersCopyK (binaryCopyOutput k).tapes f =
      phaseFrame (a) (b) (r) (k) (p) (d) (k) ([]) (n) (z) := by
    funext j; fin_cases j
    · exact framed_off phaseParametersCopyK (binaryCopyOutput k).tapes f 0 (by decide)
    · exact framed_off phaseParametersCopyK (binaryCopyOutput k).tapes f 1 (by decide)
    · exact framed_off phaseParametersCopyK (binaryCopyOutput k).tapes f 2 (by decide)
    · exact framed_at phaseParametersCopyK (binaryCopyOutput k).tapes f 0
    · exact framed_off phaseParametersCopyK (binaryCopyOutput k).tapes f 4 (by decide)
    · exact framed_off phaseParametersCopyK (binaryCopyOutput k).tapes f 5 (by decide)
    · exact framed_at phaseParametersCopyK (binaryCopyOutput k).tapes f 1
    · exact framed_at phaseParametersCopyK (binaryCopyOutput k).tapes f 2
    · exact framed_off phaseParametersCopyK (binaryCopyOutput k).tapes f 8 (by decide)
    · exact framed_off phaseParametersCopyK (binaryCopyOutput k).tapes f 9 (by decide)
  have hin : embedFragment (phaseParametersPC 64 (by decide)) phaseParametersCopyK
      (binaryCopyInput k) f = acfg 64 (a) (b) (r) (k) (p) (d) ([]) ([]) (n) (z) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨73,Fin.snoc (framedTapes phaseParametersCopyK
      (binaryCopyOutput k).tapes f) []⟩ : BitStackConfig 121 11) =
      acfg 73 (a) (b) (r) (k) (p) (d) (k) ([]) (n) (z) := by
    rw [ho]
    rfl
  have hc := binary_stack_copy_execution k
  exact @phase_paid_call 9 3 binaryCopyProgram binaryPhaseParametersProgram
    (phaseParametersPC 64 (by decide)) phaseParametersCopyK 73 spec_copyK
    (binaryCopyInput k) (binaryCopyOutput k) f (5*k.length+2) hc.1 rfl
    (5*k.length+3) (by omega)
    (acfg 64 (a) (b) (r) (k) (p) (d) ([]) ([]) (n) (z)) (acfg 73 (a) (b) (r) (k) (p) (d) (k) ([]) (n) (z)) hin hout

private theorem call_addOne (a b r k p d x y : List Bool) :
    ∃ t ≤ 5*max x.length y.length+7, bitStackRun binaryPhaseParametersProgram t
      (acfg 74 a b r k p d x y [] []) = acfg 92 a b r k p d [] [] [] (binaryLSBValue x+binaryLSBValue y).bits  := by
  let f := phaseFrame (a) (b) (r) (k) (p) (d) (x) (y) ([]) ([])
  have hf : framedTapes phaseParametersAddOne (binaryStackArithmeticInput x y).tapes f = f := by
    have hv : (binaryStackArithmeticInput x y).tapes = fun i => f (phaseParametersAddOne i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes phaseParametersAddOne (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue y)).tapes f =
      phaseFrame (a) (b) (r) (k) (p) (d) ([]) ([]) ([]) ((binaryLSBValue x+binaryLSBValue y).bits) := by
    funext j; fin_cases j
    · exact framed_off phaseParametersAddOne (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue y)).tapes f 0 (by decide)
    · exact framed_off phaseParametersAddOne (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue y)).tapes f 1 (by decide)
    · exact framed_off phaseParametersAddOne (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue y)).tapes f 2 (by decide)
    · exact framed_off phaseParametersAddOne (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue y)).tapes f 3 (by decide)
    · exact framed_off phaseParametersAddOne (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue y)).tapes f 4 (by decide)
    · exact framed_off phaseParametersAddOne (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue y)).tapes f 5 (by decide)
    · exact framed_at phaseParametersAddOne (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue y)).tapes f 0
    · exact framed_at phaseParametersAddOne (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue y)).tapes f 1
    · exact framed_at phaseParametersAddOne (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue y)).tapes f 2
    · exact framed_at phaseParametersAddOne (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue y)).tapes f 3
  have hin : embedFragment (phaseParametersPC 74 (by decide)) phaseParametersAddOne
      (binaryStackArithmeticInput x y) f = acfg 74 (a) (b) (r) (k) (p) (d) (x) (y) ([]) ([]) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨92,Fin.snoc (framedTapes phaseParametersAddOne
      (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue y)).tapes f) []⟩ : BitStackConfig 121 11) =
      acfg 92 (a) (b) (r) (k) (p) (d) ([]) ([]) ([]) ((binaryLSBValue x+binaryLSBValue y).bits) := by
    rw [ho]
    rfl
  have hc := binary_stack_arithmetic_execution.1 x y
  exact @phase_paid_call 18 4 binaryStackAddProgram binaryPhaseParametersProgram
    (phaseParametersPC 74 (by decide)) phaseParametersAddOne 92 spec_addOne
    (binaryStackArithmeticInput x y) (binaryStackArithmeticOutput (binaryLSBValue x+binaryLSBValue y)) f (5*max x.length y.length+6) hc.1 rfl
    (5*max x.length y.length+7) (by omega)
    (acfg 74 (a) (b) (r) (k) (p) (d) (x) (y) ([]) ([])) (acfg 92 (a) (b) (r) (k) (p) (d) ([]) ([]) ([]) ((binaryLSBValue x+binaryLSBValue y).bits)) hin hout

private theorem call_copyR (a b r k p d n z : List Bool) :
    ∃ t ≤ 5*r.length+3, bitStackRun binaryPhaseParametersProgram t
      (acfg 93 a b r k p d [] [] n z) = acfg 102 a b r k p d r [] n z  := by
  let f := phaseFrame (a) (b) (r) (k) (p) (d) ([]) ([]) (n) (z)
  have hf : framedTapes phaseParametersCopyR (binaryCopyInput r).tapes f = f := by
    have hv : (binaryCopyInput r).tapes = fun i => f (phaseParametersCopyR i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes phaseParametersCopyR (binaryCopyOutput r).tapes f =
      phaseFrame (a) (b) (r) (k) (p) (d) (r) ([]) (n) (z) := by
    funext j; fin_cases j
    · exact framed_off phaseParametersCopyR (binaryCopyOutput r).tapes f 0 (by decide)
    · exact framed_off phaseParametersCopyR (binaryCopyOutput r).tapes f 1 (by decide)
    · exact framed_at phaseParametersCopyR (binaryCopyOutput r).tapes f 0
    · exact framed_off phaseParametersCopyR (binaryCopyOutput r).tapes f 3 (by decide)
    · exact framed_off phaseParametersCopyR (binaryCopyOutput r).tapes f 4 (by decide)
    · exact framed_off phaseParametersCopyR (binaryCopyOutput r).tapes f 5 (by decide)
    · exact framed_at phaseParametersCopyR (binaryCopyOutput r).tapes f 1
    · exact framed_at phaseParametersCopyR (binaryCopyOutput r).tapes f 2
    · exact framed_off phaseParametersCopyR (binaryCopyOutput r).tapes f 8 (by decide)
    · exact framed_off phaseParametersCopyR (binaryCopyOutput r).tapes f 9 (by decide)
  have hin : embedFragment (phaseParametersPC 93 (by decide)) phaseParametersCopyR
      (binaryCopyInput r) f = acfg 93 (a) (b) (r) (k) (p) (d) ([]) ([]) (n) (z) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨102,Fin.snoc (framedTapes phaseParametersCopyR
      (binaryCopyOutput r).tapes f) []⟩ : BitStackConfig 121 11) =
      acfg 102 (a) (b) (r) (k) (p) (d) (r) ([]) (n) (z) := by
    rw [ho]
    rfl
  have hc := binary_stack_copy_execution r
  exact @phase_paid_call 9 3 binaryCopyProgram binaryPhaseParametersProgram
    (phaseParametersPC 93 (by decide)) phaseParametersCopyR 102 spec_copyR
    (binaryCopyInput r) (binaryCopyOutput r) f (5*r.length+2) hc.1 rfl
    (5*r.length+3) (by omega)
    (acfg 93 (a) (b) (r) (k) (p) (d) ([]) ([]) (n) (z)) (acfg 102 (a) (b) (r) (k) (p) (d) (r) ([]) (n) (z)) hin hout

private theorem call_addR (a b r k d x n z : List Bool) :
    ∃ t ≤ 5*max z.length x.length+7, bitStackRun binaryPhaseParametersProgram t
      (acfg 102 a b r k [] d x [] n z) = acfg 120 a b r k (binaryLSBValue z+binaryLSBValue x).bits d [] [] n []  := by
  let f := phaseFrame (a) (b) (r) (k) ([]) (d) (x) ([]) (n) (z)
  have hf : framedTapes phaseParametersAddR (binaryStackArithmeticInput z x).tapes f = f := by
    have hv : (binaryStackArithmeticInput z x).tapes = fun i => f (phaseParametersAddR i) := by
      funext i; fin_cases i <;> rfl
    rw [hv,framed_restrict]
  have ho : framedTapes phaseParametersAddR (binaryStackArithmeticOutput (binaryLSBValue z+binaryLSBValue x)).tapes f =
      phaseFrame (a) (b) (r) (k) ((binaryLSBValue z+binaryLSBValue x).bits) (d) ([]) ([]) (n) ([]) := by
    funext j; fin_cases j
    · exact framed_off phaseParametersAddR (binaryStackArithmeticOutput (binaryLSBValue z+binaryLSBValue x)).tapes f 0 (by decide)
    · exact framed_off phaseParametersAddR (binaryStackArithmeticOutput (binaryLSBValue z+binaryLSBValue x)).tapes f 1 (by decide)
    · exact framed_off phaseParametersAddR (binaryStackArithmeticOutput (binaryLSBValue z+binaryLSBValue x)).tapes f 2 (by decide)
    · exact framed_off phaseParametersAddR (binaryStackArithmeticOutput (binaryLSBValue z+binaryLSBValue x)).tapes f 3 (by decide)
    · exact framed_at phaseParametersAddR (binaryStackArithmeticOutput (binaryLSBValue z+binaryLSBValue x)).tapes f 3
    · exact framed_off phaseParametersAddR (binaryStackArithmeticOutput (binaryLSBValue z+binaryLSBValue x)).tapes f 5 (by decide)
    · exact framed_at phaseParametersAddR (binaryStackArithmeticOutput (binaryLSBValue z+binaryLSBValue x)).tapes f 1
    · exact framed_at phaseParametersAddR (binaryStackArithmeticOutput (binaryLSBValue z+binaryLSBValue x)).tapes f 2
    · exact framed_off phaseParametersAddR (binaryStackArithmeticOutput (binaryLSBValue z+binaryLSBValue x)).tapes f 8 (by decide)
    · exact framed_at phaseParametersAddR (binaryStackArithmeticOutput (binaryLSBValue z+binaryLSBValue x)).tapes f 0
  have hin : embedFragment (phaseParametersPC 102 (by decide)) phaseParametersAddR
      (binaryStackArithmeticInput z x) f = acfg 102 (a) (b) (r) (k) ([]) (d) (x) ([]) (n) (z) := by
    unfold embedFragment
    rw [hf]
    rfl
  have hout : (⟨120,Fin.snoc (framedTapes phaseParametersAddR
      (binaryStackArithmeticOutput (binaryLSBValue z+binaryLSBValue x)).tapes f) []⟩ : BitStackConfig 121 11) =
      acfg 120 (a) (b) (r) (k) ((binaryLSBValue z+binaryLSBValue x).bits) (d) ([]) ([]) (n) ([]) := by
    rw [ho]
    rfl
  have hc := binary_stack_arithmetic_execution.1 z x
  exact @phase_paid_call 18 4 binaryStackAddProgram binaryPhaseParametersProgram
    (phaseParametersPC 102 (by decide)) phaseParametersAddR 120 spec_addR
    (binaryStackArithmeticInput z x) (binaryStackArithmeticOutput (binaryLSBValue z+binaryLSBValue x)) f (5*max z.length x.length+6) hc.1 rfl
    (5*max z.length x.length+7) (by omega)
    (acfg 102 (a) (b) (r) (k) ([]) (d) (x) ([]) (n) (z)) (acfg 120 (a) (b) (r) (k) ((binaryLSBValue z+binaryLSBValue x).bits) (d) ([]) ([]) (n) ([])) hin hout

private theorem cfg_update6 (a b r k p d x y n z v : List Bool) :
    Function.update (![a,b,r,k,p,d,x,y,n,z,[]] : Fin 11 → List Bool) 6 v =
      ![a,b,r,k,p,d,v,y,n,z,[]] := by
  funext i; fin_cases i <;> simp

private theorem cfg_update9 (a b r k p d x y n z v : List Bool) :
    Function.update (![a,b,r,k,p,d,x,y,n,z,[]] : Fin 11 → List Bool) 9 v =
      ![a,b,r,k,p,d,x,y,n,v,[]] := by
  funext i; fin_cases i <;> simp

private theorem chain {m n : ℕ} {x y z : BitStackConfig 121 11}
    (h : bitStackRun binaryPhaseParametersProgram n x = y)
    (h' : bitStackRun binaryPhaseParametersProgram m y = z) :
    bitStackRun binaryPhaseParametersProgram (m+n) x = z :=
  (run_add binaryPhaseParametersProgram m n x).trans
    ((congrArg (bitStackRun binaryPhaseParametersProgram m) h).trans h')

private theorem staged (neg : Bool) (xs ds rs : List Bool) (hd : 0 < binaryLSBValue ds) :
    ∃ t ≤ binaryPhaseParametersBudget xs ds rs,
      bitStackRun binaryPhaseParametersProgram t (binaryPhaseParametersInput neg xs ds rs) =
        binaryPhaseParametersOutput neg xs ds rs := by
  let w := (binaryLSBValue xs).size
  let k := w+1
  let D := binaryLSBValue ds
  let dd := D*2^k
  have hw : w ≤ xs.length := Nat.size_le.mpr (binary_lsb_value_lt_pow_length xs)
  have hk : k.bits.length ≤ xs.length+1 := (bits_length_le k).trans (by omega)
  have hk1 : (k+1).bits.length ≤ xs.length+2 := (bits_length_le (k+1)).trans (by omega)
  have hD : 0 < D := hd
  have hdd : 0 < dd := Nat.mul_pos hd (by positivity)
  obtain ⟨t0,h0,e0⟩ := call_copyN (neg::xs) ds rs [] [] [] [] []
  have e9 : bitStackRun binaryPhaseParametersProgram 1
      (acfg 9 (neg::xs) ds rs [] [] [] (neg::xs) [] [] []) =
      acfg 10 (neg::xs) ds rs [] [] [] xs [] [] [] := by
    simp only [acfg_eq_cfg]
    cases neg <;> simp [bitStackRun,bitStackStep,binaryPhaseParametersProgram,cfg,cfg_update6]
  obtain ⟨t1,h1,e1⟩ := call_canonN (neg::xs) ds rs [] [] [] xs []
  simp only [binaryLSBValue,Nat.add_zero] at e1
  obtain ⟨t2,h2,e2⟩ := call_copyD (neg::xs) ds rs [] [] [] (binaryLSBValue xs).bits []
  obtain ⟨t3,h3,e3⟩ := call_canonD (neg::xs) ds rs [] [] ds (binaryLSBValue xs).bits []
  simp only [binaryLSBValue,Nat.add_zero] at e3
  have einit : bitStackRun binaryPhaseParametersProgram 2
      (acfg 55 (neg::xs) ds rs [] [] D.bits [] [] (binaryLSBValue xs).bits []) =
      acfg 57 (neg::xs) ds rs (1 : ℕ).bits [] (2*D).bits [] [] (binaryLSBValue xs).bits [] := by
    have h55 : bitStackRun binaryPhaseParametersProgram 1
        (acfg 55 (neg::xs) ds rs [] [] D.bits [] [] (binaryLSBValue xs).bits []) =
        acfg 56 (neg::xs) ds rs [true] [] D.bits [] [] (binaryLSBValue xs).bits [] := by
      simp only [acfg_eq_cfg]
      simp [bitStackRun,bitStackStep,binaryPhaseParametersProgram,cfg,
        (cfg_update _ _ _ _ _ _ _ _ _ _ _).1]
    have h56 : bitStackRun binaryPhaseParametersProgram 1
        (acfg 56 (neg::xs) ds rs [true] [] D.bits [] [] (binaryLSBValue xs).bits []) =
        acfg 57 (neg::xs) ds rs (1 : ℕ).bits [] (2*D).bits [] [] (binaryLSBValue xs).bits [] := by
      simp only [acfg_eq_cfg]
      simp [bitStackRun,bitStackStep,binaryPhaseParametersProgram,cfg,
        (cfg_update _ _ _ _ _ _ _ _ _ _ _).2.1,Nat.bit0_bits D hD.ne']
    exact chain h55 h56
  obtain ⟨ts,hs,es⟩ := scan (neg::xs) ds rs [] [] [] (binaryLSBValue xs).bits 1 (2*D) (by omega)
  have es' : bitStackRun binaryPhaseParametersProgram ts
      (acfg 57 (neg::xs) ds rs (1 : ℕ).bits [] (2*D).bits [] [] (binaryLSBValue xs).bits []) =
      acfg 64 (neg::xs) ds rs k.bits [] dd.bits [] [] [] [] := by
    have hk' : 1+(binaryLSBValue xs).bits.length = k := by
      simp [k,w,Nat.size_eq_bits_len,Nat.add_comm]
    have hd' : (2*D)*2^(binaryLSBValue xs).bits.length = dd := by
      simp [dd,k,w,Nat.size_eq_bits_len,pow_succ]; ring
    simpa only [acfg_eq_cfg,hk',hd'] using es
  obtain ⟨t4,h4,e4⟩ := call_copyK (neg::xs) ds rs k.bits [] dd.bits [] []
  have e73 : bitStackRun binaryPhaseParametersProgram 1
      (acfg 73 (neg::xs) ds rs k.bits [] dd.bits k.bits [] [] []) =
      acfg 74 (neg::xs) ds rs k.bits [] dd.bits k.bits [true] [] [] := by
    simp only [acfg_eq_cfg]
    simp [bitStackRun,bitStackStep,binaryPhaseParametersProgram,cfg,
      (cfg_update _ _ _ _ _ _ _ _ _ _ _).2.2.1]
  obtain ⟨t5,h5,e5⟩ := call_addOne (neg::xs) ds rs k.bits [] dd.bits k.bits [true]
  simp only [binary_lsb_value_bits,binaryLSBValue,Bool.toNat_true,Nat.mul_zero,Nat.add_zero] at e5
  have e92 : bitStackRun binaryPhaseParametersProgram 1
      (acfg 92 (neg::xs) ds rs k.bits [] dd.bits [] [] [] (k+1).bits) =
      acfg 93 (neg::xs) ds rs k.bits [] dd.bits [] [] [] (2*(k+1)).bits := by
    simp only [acfg_eq_cfg]
    simp [bitStackRun,bitStackStep,binaryPhaseParametersProgram,cfg,cfg_update9,
      Nat.bit0_bits (k+1) (by omega)]
  obtain ⟨t6,h6,e6⟩ := call_copyR (neg::xs) ds rs k.bits [] dd.bits [] (2*(k+1)).bits
  obtain ⟨t7,h7,e7⟩ := call_addR (neg::xs) ds rs k.bits dd.bits rs [] (2*(k+1)).bits
  simp only [binary_lsb_value_bits] at e7
  let total := t7+(t6+(1+(t5+(1+(t4+(ts+(2+(t3+(t2+(t1+(1+t0)))))))))))
  refine ⟨total,?_,?_⟩
  · have hk2 : (2*(k+1)).bits.length ≤ xs.length+3 := by
      rw [Nat.bit0_bits _ (by omega),List.length_cons]
      omega
    have hmax1 : max k.bits.length [true].length ≤ xs.length+1 := by
      simp only [List.length_cons,List.length_nil]; omega
    have hmax2 : max (2*(k+1)).bits.length rs.length ≤ xs.length+rs.length+3 := by omega
    simp only [List.length_cons,List.length_nil,Nat.max_zero] at h0 h1 h3
    have hlen : (binaryLSBValue xs).bits.length = w := Nat.size_eq_bits_len _
    rw [hlen] at hs
    have hs' : ts ≤ xs.length*(4*(xs.length+1)+5)+1 := by
      have := Nat.mul_le_mul hw (show 4*(1+w)+5 ≤ 4*(xs.length+1)+5 by omega)
      omega
    have h5' : t5 ≤ 5*(xs.length+1)+7 := by omega
    have h7' : t7 ≤ 5*(xs.length+rs.length+3)+7 := by omega
    dsimp [total,binaryPhaseParametersBudget]
    nlinarith only [h0,h1,h2,h3,h4,h5',h6,h7',hs',hk]
  · have ec := chain (chain (chain (chain (chain (chain (chain (chain
        (chain (chain (chain (chain e0 e9) e1) e2) e3) einit) es') e4) e73) e5) e92) e6) e7
    simpa only [acfg_eq_cfg,cfg,binaryPhaseParametersInput,binaryPhaseParametersOutput,
      selectedPhaseScale,selectedPhasePrecision] using ec

private theorem block_no_push {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 121) (ports : Fin k ↪ Fin 10)
    (target : Fin 121) (pc : Fin s) (i : Fin 11) (b : Bool) (next : Fin 121)
    (hi : phaseParametersBlock P offset h ports target pc = .push i b next) :
    i ≠ Fin.last 10 := by
  cases hp : P pc with
  | halt => simp [phaseParametersBlock,hp,paidJump] at hi
  | pop j empty zero one => simp [phaseParametersBlock,hp,mapInstruction] at hi
  | push j bit dest =>
    simp only [phaseParametersBlock,hp,mapInstruction] at hi
    cases hi
    exact Fin.castSucc_ne_last (ports j)

private theorem no_push_fresh : NoPushFresh binaryPhaseParametersProgram := by
  intro pc i b next hi
  unfold binaryPhaseParametersProgram at hi
  by_cases h0 : pc.val <9
  · rw [dif_pos h0] at hi
    exact block_no_push _ _ _ _ _ _ _ _ _ hi
  · rw [dif_neg h0] at hi
    by_cases h1 : pc.val =9
    · rw [if_pos h1] at hi
      cases hi
    · rw [if_neg h1] at hi
      by_cases h2 : pc.val <28
      · rw [dif_pos h2] at hi
        exact block_no_push _ _ _ _ _ _ _ _ _ hi
      · rw [dif_neg h2] at hi
        by_cases h3 : pc.val <37
        · rw [dif_pos h3] at hi
          exact block_no_push _ _ _ _ _ _ _ _ _ hi
        · rw [dif_neg h3] at hi
          by_cases h4 : pc.val <55
          · rw [dif_pos h4] at hi
            exact block_no_push _ _ _ _ _ _ _ _ _ hi
          · rw [dif_neg h4] at hi
            by_cases h5 : pc.val =55
            · rw [if_pos h5] at hi
              cases hi
              intro h
              have hv := congrArg Fin.val h
              norm_num at hv
            · rw [if_neg h5] at hi
              by_cases h6 : pc.val =56
              · rw [if_pos h6] at hi
                cases hi
                intro h
                have hv := congrArg Fin.val h
                norm_num at hv
              · rw [if_neg h6] at hi
                by_cases h7 : pc.val =57
                · rw [if_pos h7] at hi
                  cases hi
                · rw [if_neg h7] at hi
                  by_cases h8 : pc.val =58
                  · rw [if_pos h8] at hi
                    cases hi
                  · rw [if_neg h8] at hi
                    by_cases h9 : pc.val =59
                    · rw [if_pos h9] at hi
                      cases hi
                      intro h
                      have hv := congrArg Fin.val h
                      norm_num at hv
                    · rw [if_neg h9] at hi
                      by_cases h10 : pc.val =60
                      · rw [if_pos h10] at hi
                        cases hi
                        intro h
                        have hv := congrArg Fin.val h
                        norm_num at hv
                      · rw [if_neg h10] at hi
                        by_cases h11 : pc.val =61
                        · rw [if_pos h11] at hi
                          cases hi
                        · rw [if_neg h11] at hi
                          by_cases h12 : pc.val =62
                          · rw [if_pos h12] at hi
                            cases hi
                            intro h
                            have hv := congrArg Fin.val h
                            norm_num at hv
                          · rw [if_neg h12] at hi
                            by_cases h13 : pc.val =63
                            · rw [if_pos h13] at hi
                              cases hi
                              intro h
                              have hv := congrArg Fin.val h
                              norm_num at hv
                            · rw [if_neg h13] at hi
                              by_cases h14 : pc.val <73
                              · rw [dif_pos h14] at hi
                                exact block_no_push _ _ _ _ _ _ _ _ _ hi
                              · rw [dif_neg h14] at hi
                                by_cases h15 : pc.val =73
                                · rw [if_pos h15] at hi
                                  cases hi
                                  intro h
                                  have hv := congrArg Fin.val h
                                  norm_num at hv
                                · rw [if_neg h15] at hi
                                  by_cases h16 : pc.val <92
                                  · rw [dif_pos h16] at hi
                                    exact block_no_push _ _ _ _ _ _ _ _ _ hi
                                  · rw [dif_neg h16] at hi
                                    by_cases h17 : pc.val =92
                                    · rw [if_pos h17] at hi
                                      cases hi
                                      intro h
                                      have hv := congrArg Fin.val h
                                      norm_num at hv
                                    · rw [if_neg h17] at hi
                                      by_cases h18 : pc.val <102
                                      · rw [dif_pos h18] at hi
                                        exact block_no_push _ _ _ _ _ _ _ _ _ hi
                                      · rw [dif_neg h18] at hi
                                        by_cases h19 : pc.val <120
                                        · rw [dif_pos h19] at hi
                                          exact block_no_push _ _ _ _ _ _ _ _ _ hi
                                        · rw [dif_neg h19] at hi
                                          cases hi


private theorem contract : BinaryPhaseParametersContract := by
  intro neg xs ds rs hd
  dsimp only
  obtain ⟨t,ht,he⟩ := staged neg xs ds rs hd
  let fuel := binaryPhaseParametersBudget xs ds rs
  let input := binaryPhaseParametersInput neg xs ds rs
  have hrun : bitStackRun binaryPhaseParametersProgram fuel input =
      binaryPhaseParametersOutput neg xs ds rs := by
    have hf : fuel = (fuel-t)+t := by omega
    rw [hf,run_add,he]
    exact run_halt binaryPhaseParametersProgram _ rfl _
  have hs := fresh_and_space 121 10 binaryPhaseParametersProgram no_push_fresh input rfl
  have hinitial : bitStackStoredBits input = xs.length+ds.length+rs.length+1 := by
    simp [input,bitStackStoredBits,binaryPhaseParametersInput,Fin.sum_univ_succ]
    omega
  refine ⟨hrun,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · rw [hrun]; exact binary_lsb_value_bits _
  · rw [hrun]; exact binary_lsb_value_bits _
  · rw [hrun]; exact binary_lsb_value_bits _
  · rw [hrun]; exact Nat.size_eq_bits_len _
  · rw [hrun]; exact Nat.size_eq_bits_len _
  · rw [hrun]; exact Nat.size_eq_bits_len _
  · rw [hrun]; intro i hi; fin_cases i <;> simp_all [binaryPhaseParametersOutput]
  · rw [hrun]; rfl
  · intro extra
    rw [Nat.add_comm fuel extra,run_add,hrun]
    exact run_halt binaryPhaseParametersProgram _ rfl _
  · intro t; exact (hs t).1
  · intro t ht
    have hb := (hs t).2
    rw [hinitial] at hb
    exact hb.trans (Nat.add_le_add_left ht _)

private theorem all_int : BinaryPhaseParametersAllIntConsumer := by
  intro N D R hd
  dsimp only
  have h := (contract (decide (N<0)) N.natAbs.bits D.bits R.bits
    (by simpa only [binary_lsb_value_bits] using hd)).1
  refine ⟨h,?_,?_,?_⟩ <;> rw [h] <;>
    simp [binaryPhaseParametersOutput,selectedPhaseScale,selectedPhasePrecision,binary_lsb_value_bits]

/-- G79: the actual parameter machine, with canonical outputs and all costs paid. -/
theorem binary_stack_phase_parameters_execution : BinaryPhaseParametersPackage :=
  ⟨contract,all_int⟩


end QuantumAlgorithmResearch.LCHSCommutatorScaling
