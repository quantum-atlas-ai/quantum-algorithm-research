import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackLongDivisionModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackDivisionDigit
set_option backward.isDefEq.respectTransparency false
/-! Actual MSB-first long division, using paid first exits of the digit and
canonicalization fragments. All list and natural-number operations below are
specifications of primitive pop/push executions. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open scoped Classical BigOperators

private def ldCfg (pc : Fin 104) (a ds r qs bs bit qb rem : List Bool) :
    BitStackConfig 104 14 := ⟨pc,![a,ds,r,qs,bs,bit,qb,rem,[],[],[],[],[],[]]⟩

private theorem ld_add (m n : ℕ) (x : BitStackConfig 104 14) :
    bitStackRun binaryLongDivisionProgram (m+n) x =
      bitStackRun binaryLongDivisionProgram n (bitStackRun binaryLongDivisionProgram m x) := by
  rw [Nat.add_comm m n,run_add]

private theorem ld_reverse (C : List Bool → List Bool → BitStackConfig 104 14)
    (E : List Bool → BitStackConfig 104 14)
    (hn : ∀ out, bitStackRun binaryLongDivisionProgram 1 (C [] out) = E out)
    (hc : ∀ b xs out, bitStackRun binaryLongDivisionProgram 2 (C (b::xs) out) =
      C xs (b::out)) (xs out : List Bool) :
    bitStackRun binaryLongDivisionProgram (2*xs.length+1) (C xs out) =
      E (xs.reverse++out) := by
  induction xs generalizing out with
  | nil => simpa using hn out
  | cons b xs ih =>
    have ht : 2*(b::xs).length+1 = 2+(2*xs.length+1) := by simp; omega
    rw [ht,ld_add,hc,ih]
    simp [List.reverse_cons,List.append_assoc]

local macro "ld_steps" : tactic => `(tactic|
  (simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,
    binaryLongDivisionProgram,longDivisionController,ldCfg] <;>
    first | rfl | (funext i; fin_cases i <;> simp)))

private theorem ld_initial_reverse (xs ds : List Bool) :
    bitStackRun binaryLongDivisionProgram (2*xs.length+1)
      (binaryLongDivisionInput xs ds) = ldCfg 3 [] ds [] [] xs.reverse [] [] [] := by
  have h := ld_reverse (fun a out => ldCfg 0 a ds [] [] out [] [] [])
    (fun out => ldCfg 3 [] ds [] [] out [] [] [])
    (by intro out; ld_steps) (by intro b xs out; cases b <;> ld_steps) xs []
  simpa [binaryLongDivisionInput,ldCfg] using h

private theorem ld_rem_first (ds qs bs rem out : List Bool) :
    bitStackRun binaryLongDivisionProgram (2*rem.length+1)
      (ldCfg 9 out ds [] qs bs [] [] rem) =
      ldCfg 12 (rem.reverse++out) ds [] qs bs [] [] [] := by
  exact ld_reverse (fun a out => ldCfg 9 out ds [] qs bs [] [] a)
    (fun out => ldCfg 12 out ds [] qs bs [] [] [])
    (by intro out; ld_steps) (by intro b xs out; cases b <;> ld_steps) rem out

private theorem ld_rem_second (ds qs bs a out : List Bool) :
    bitStackRun binaryLongDivisionProgram (2*a.length+1)
      (ldCfg 12 a ds out qs bs [] [] []) =
      ldCfg 3 [] ds (a.reverse++out) qs bs [] [] [] := by
  exact ld_reverse (fun a out => ldCfg 12 a ds out qs bs [] [] [])
    (fun out => ldCfg 3 [] ds out qs bs [] [] [])
    (by intro out; ld_steps) (by intro b xs out; cases b <;> ld_steps) a out

private theorem ld_rem_restore (ds qs bs rem : List Bool) :
    bitStackRun binaryLongDivisionProgram (4*rem.length+2)
      (ldCfg 9 [] ds [] qs bs [] [] rem) = ldCfg 3 [] ds rem qs bs [] [] [] := by
  have ht : 4*rem.length+2 = (2*rem.length+1)+(2*rem.reverse.length+1) := by simp; omega
  rw [ht,ld_add,ld_rem_first]
  simpa using ld_rem_second ds qs bs rem.reverse []

private theorem ld_quotient_reverse (ds r qs out : List Bool) :
    bitStackRun binaryLongDivisionProgram (2*qs.length+1)
      (ldCfg 15 out ds r qs [] [] [] []) =
      ldCfg 99 (qs.reverse++out) ds r [] [] [] [] [] := by
  exact ld_reverse (fun a out => ldCfg 15 out ds r a [] [] [] [])
    (fun out => ldCfg 99 out ds r [] [] [] [] [])
    (by intro out; ld_steps) (by intro b xs out; cases b <;> ld_steps) qs out

private theorem ld_digit_spec :
    FragmentSpec binaryDivisionDigitProgram binaryLongDivisionProgram
      (longDivisionPC 19 (by decide)) longDivisionDigitPorts (fun _ => paidJump 6) := by
  intro i; fin_cases i <;> rfl

private theorem ld_canonical_spec :
    FragmentSpec binaryStackSubProgram binaryLongDivisionProgram
      (longDivisionPC 86 (by decide)) longDivisionCanonicalPorts (fun _ => paidJump 18) := by
  intro i; fin_cases i <;> rfl

private theorem ld_frame_digit (v : Fin 10 → List Bool) (f : Fin 13 → List Bool) :
    framedTapes longDivisionDigitPorts v f =
      ![f 0,v 1,v 0,f 3,f 4,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at longDivisionDigitPorts v f 0
    | exact framed_at longDivisionDigitPorts v f 1
    | exact framed_at longDivisionDigitPorts v f 2
    | exact framed_at longDivisionDigitPorts v f 3
    | exact framed_at longDivisionDigitPorts v f 4
    | exact framed_at longDivisionDigitPorts v f 5
    | exact framed_at longDivisionDigitPorts v f 6
    | exact framed_at longDivisionDigitPorts v f 7
    | exact framed_at longDivisionDigitPorts v f 8
    | exact framed_at longDivisionDigitPorts v f 9
    | (apply framed_off; decide)

private theorem ld_frame_canonical (v : Fin 4 → List Bool) (f : Fin 13 → List Bool) :
    framedTapes longDivisionCanonicalPorts v f =
      ![v 2,f 1,f 2,v 3,f 4,f 5,f 6,f 7,v 0,v 1,f 10,f 11,f 12] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at longDivisionCanonicalPorts v f 0
    | exact framed_at longDivisionCanonicalPorts v f 1
    | exact framed_at longDivisionCanonicalPorts v f 2
    | exact framed_at longDivisionCanonicalPorts v f 3
    | (apply framed_off; decide)

private theorem ld_snoc (a b c d e f g h i j k l m : List Bool) :
    Fin.snoc (![a,b,c,d,e,f,g,h,i,j,k,l,m] : Fin 13 → List Bool) [] =
      ![a,b,c,d,e,f,g,h,i,j,k,l,m,[]] := by
  funext t; fin_cases t <;> rfl

private theorem ld_call {p k : ℕ}
    (P : Fin p → BitStackInstruction p k) (pc : Fin p ↪ Fin 104)
    (port : Fin k ↪ Fin 13) (target : Fin 104)
    (hs : FragmentSpec P binaryLongDivisionProgram pc port (fun _ => paidJump target))
    (x y : BitStackConfig p k) (frame : Fin 13 → List Bool) (budget : ℕ)
    (hf : framedTapes port x.tapes frame = frame)
    (hr : bitStackRun P budget x = y) (hy : P y.pc = .halt) :
    ∃ steps, 0 < steps ∧ steps ≤ budget+1 ∧
      bitStackRun binaryLongDivisionProgram steps ⟨pc x.pc,Fin.snoc frame []⟩ =
        ⟨target,Fin.snoc (framedTapes port y.tapes frame) []⟩ := by
  obtain ⟨steps,hpos,hb,he⟩ := paid_fragment_jump p 104 k 13 P
    binaryLongDivisionProgram pc port (fun _ => paidJump target) hs x frame budget
    target (by rw [hr]; exact hy) rfl
  rw [hr] at he
  unfold embedFragment at he
  rw [hf] at he
  exact ⟨steps,hpos,hb,he⟩

private theorem ld_digit (rs ds qs bs : List Bool) (b : Bool) :
    let t := 2*binaryLSBValue rs+b.toNat
    let q := decide (binaryLSBValue ds ≤ t)
    let r := if binaryLSBValue ds ≤ t then t-binaryLSBValue ds else t
    ∃ n, n ≤ binaryDivisionDigitBudget rs ds+1 ∧
      bitStackRun binaryLongDivisionProgram n (ldCfg 19 [] ds rs qs bs [b] [] []) =
        ldCfg 6 [] ds [] qs bs [] [q] r.bits := by
  dsimp only
  let f : Fin 13 → List Bool := ![[],ds,rs,qs,bs,[b],[],[],[],[],[],[],[]]
  obtain ⟨n,_,hb,he⟩ := ld_call binaryDivisionDigitProgram
    (longDivisionPC 19 (by decide)) longDivisionDigitPorts 6 ld_digit_spec
    (binaryDivisionDigitInput rs ds b)
    (binaryDivisionDigitOutput ds (decide (binaryLSBValue ds ≤ 2*binaryLSBValue rs+b.toNat))
      (if binaryLSBValue ds ≤ 2*binaryLSBValue rs+b.toNat then
        2*binaryLSBValue rs+b.toNat-binaryLSBValue ds else 2*binaryLSBValue rs+b.toNat))
    f (binaryDivisionDigitBudget rs ds) (by rw [ld_frame_digit]; rfl)
    (binary_stack_division_digit_execution rs ds b).1 rfl
  refine ⟨n,hb,?_⟩
  simpa [ld_frame_digit,f,binaryDivisionDigitInput,binaryDivisionDigitOutput,
    longDivisionPC,ld_snoc,ldCfg,Nat.add_zero] using he

private theorem ld_finish (ds qs : List Bool) (r : ℕ) :
    ∃ n, n ≤ 4*qs.length+4 ∧
      bitStackRun binaryLongDivisionProgram n (ldCfg 3 [] ds r.bits qs [] [] [] []) =
        binaryLongDivisionOutput ds (binaryLSBValue qs) r := by
  let f : Fin 13 → List Bool := ![qs.reverse,ds,r.bits,[],[],[],[],[],[],[],[],[],[]]
  have hc := binary_stack_canonicalize true qs.reverse
  simp only [if_true,List.reverse_reverse] at hc
  obtain ⟨n,_,hb,he⟩ := ld_call binaryStackSubProgram
    (longDivisionPC 86 (by decide)) longDivisionCanonicalPorts 18 ld_canonical_spec
    (⟨13,![[],[],qs.reverse,[]]⟩ : BitStackConfig 18 4)
    (binaryStackArithmeticOutput (binaryLSBValue qs)) f (2*qs.reverse.length+1)
    (by rw [ld_frame_canonical]; rfl) hc rfl
  have he' : bitStackRun binaryLongDivisionProgram n
      (ldCfg 99 qs.reverse ds r.bits [] [] [] [] []) =
      binaryLongDivisionOutput ds (binaryLSBValue qs) r := by
    simpa [ld_frame_canonical,f,binaryStackArithmeticOutput,
      binaryLongDivisionOutput,longDivisionPC,ld_snoc,ldCfg] using he
  simp only [List.length_reverse] at hb
  refine ⟨1+(2*qs.length+1)+n,by omega,?_⟩
  have hcheck : bitStackRun binaryLongDivisionProgram 1
      (ldCfg 3 [] ds r.bits qs [] [] [] []) = ldCfg 15 [] ds r.bits qs [] [] [] [] := by
    ld_steps
  rw [ld_add _ n,ld_add 1,hcheck,ld_quotient_reverse]
  simpa using he'

private def scanValue (bs : List Bool) (a : ℕ) : ℕ :=
  bs.foldl (fun a b => 2*a+b.toNat) a

private theorem ld_scan (bs : List Bool) (a : ℕ) :
    scanValue bs a = a*2^bs.length+binaryLSBValue bs.reverse := by
  induction bs generalizing a with
  | nil => simp [scanValue,binaryLSBValue]
  | cons b bs ih =>
    change scanValue bs (2*a+b.toNat) = _
    rw [ih,List.reverse_cons,binary_lsb_value_append]
    simp only [List.length_cons,List.length_reverse,binaryLSBValue,
      Nat.mul_zero,Nat.add_zero,pow_succ]
    ring

private theorem ld_bits_length (r : ℕ) (ds : List Bool) (hr : r < binaryLSBValue ds) :
    r.bits.length ≤ ds.length := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr (hr.trans (binary_lsb_value_lt_pow_length ds))

private theorem ld_iteration (r : ℕ) (ds qs bs : List Bool) (b : Bool)
    (hr : r < binaryLSBValue ds) :
    let t := 2*r+b.toNat
    let q := decide (binaryLSBValue ds ≤ t)
    let v := if binaryLSBValue ds ≤ t then t-binaryLSBValue ds else t
    ∃ n, n ≤ 68*ds.length+71 ∧
      bitStackRun binaryLongDivisionProgram n (ldCfg 3 [] ds r.bits qs (b::bs) [] [] []) =
        ldCfg 3 [] ds v.bits (q::qs) bs [] [] [] := by
  dsimp only
  let t := 2*r+b.toNat
  let q := decide (binaryLSBValue ds ≤ t)
  let v := if binaryLSBValue ds ≤ t then t-binaryLSBValue ds else t
  have hv : v < binaryLSBValue ds := (division_digit_decomposition r _ b hr).2
  have hl := ld_bits_length r ds hr
  have hl' := ld_bits_length v ds hv
  obtain ⟨n,hn,he⟩ := ld_digit r.bits ds qs bs b
  simp only [binary_lsb_value_bits] at he
  have hread : bitStackRun binaryLongDivisionProgram 2
      (ldCfg 3 [] ds r.bits qs (b::bs) [] [] []) =
      ldCfg 19 [] ds r.bits qs bs [b] [] [] := by
    cases b <;> ld_steps
  have hrecord : bitStackRun binaryLongDivisionProgram 2
      (ldCfg 6 [] ds [] qs bs [] [q] v.bits) =
      ldCfg 9 [] ds [] (q::qs) bs [] [] v.bits := by
    cases q <;> ld_steps
  refine ⟨2+n+2+(4*v.bits.length+2),?_,?_⟩
  · unfold binaryDivisionDigitBudget at hn
    omega
  · rw [ld_add (2+n+2) (4*v.bits.length+2),ld_add (2+n) 2,ld_add 2 n,
      hread,he,hrecord,ld_rem_restore]

private theorem ld_loop (bs ds qs : List Bool) (r : ℕ) (hr : r < binaryLSBValue ds) :
    ∃ n, n ≤ bs.length*(68*ds.length+71)+4*(qs.length+bs.length)+4 ∧
      bitStackRun binaryLongDivisionProgram n (ldCfg 3 [] ds r.bits qs bs [] [] []) =
        binaryLongDivisionOutput ds
          (scanValue bs (binaryLSBValue ds*binaryLSBValue qs+r)/binaryLSBValue ds)
          (scanValue bs (binaryLSBValue ds*binaryLSBValue qs+r)%binaryLSBValue ds) := by
  induction bs generalizing qs r with
  | nil =>
    obtain ⟨n,hn,he⟩ := ld_finish ds qs r
    have hd : 0 < binaryLSBValue ds := by omega
    have hq : (binaryLSBValue ds*binaryLSBValue qs+r)/binaryLSBValue ds =
        binaryLSBValue qs := by
      rw [Nat.add_comm,Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt hr]
      omega
    have hm : (binaryLSBValue ds*binaryLSBValue qs+r)%binaryLSBValue ds = r := by
      rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
    refine ⟨n,by simpa using hn,?_⟩
    simpa only [scanValue,List.foldl_nil,hq,hm] using he
  | cons b bs ih =>
    let t := 2*r+b.toNat
    let q := decide (binaryLSBValue ds ≤ t)
    let v := if binaryLSBValue ds ≤ t then t-binaryLSBValue ds else t
    have hv : v < binaryLSBValue ds := (division_digit_decomposition r _ b hr).2
    have hdigit : t = binaryLSBValue ds*q.toNat+v :=
      (division_digit_decomposition r _ b hr).1
    obtain ⟨n1,hn1,he1⟩ := ld_iteration r ds qs bs b hr
    obtain ⟨n2,hn2,he2⟩ := ih (q::qs) v hv
    have ha : binaryLSBValue ds*binaryLSBValue (q::qs)+v =
        2*(binaryLSBValue ds*binaryLSBValue qs+r)+b.toNat := by
      change binaryLSBValue ds*(q.toNat+2*binaryLSBValue qs)+v = _
      calc
        _ = 2*(binaryLSBValue ds*binaryLSBValue qs)+(binaryLSBValue ds*q.toNat+v) := by ring
        _ = _ := by rw [← hdigit]; dsimp [t]; ring
    refine ⟨n1+n2,?_,?_⟩
    · simp only [List.length_cons] at *
      nlinarith
    · rw [ld_add,he1,he2]
      rw [ha]
      rfl

private theorem ld_actual (xs ds : List Bool) (hd : 0 < binaryLSBValue ds) :
    ∃ n, n ≤ binaryLongDivisionBudget xs ds ∧
      bitStackRun binaryLongDivisionProgram n (binaryLongDivisionInput xs ds) =
        binaryLongDivisionOutput ds (binaryLSBValue xs/binaryLSBValue ds)
          (binaryLSBValue xs%binaryLSBValue ds) := by
  obtain ⟨n,hn,he⟩ := ld_loop xs.reverse ds [] 0 hd
  have hscan : scanValue xs.reverse (binaryLSBValue ds*binaryLSBValue []+0) =
      binaryLSBValue xs := by simp [ld_scan,binaryLSBValue]
  rw [hscan] at he
  refine ⟨(2*xs.length+1)+n,?_,?_⟩
  · simp only [List.length_reverse,List.length_nil,Nat.zero_add] at hn
    unfold binaryLongDivisionBudget
    nlinarith
  · rw [ld_add,ld_initial_reverse]
    exact he

private theorem ld_block_no_push {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 104) (ports : Fin k ↪ Fin 13)
    (target : Fin 104) (pc : Fin s) (i : Fin 14) (b : Bool) (next : Fin 104)
    (hi : longDivisionBlock P offset h ports target pc = .push i b next) :
    i ≠ Fin.last 13 := by
  cases hp : P pc with
  | halt => simp [longDivisionBlock,hp,paidJump] at hi
  | pop j empty zero one => simp [longDivisionBlock,hp,mapInstruction] at hi
  | push j bit dest =>
    simp only [longDivisionBlock,hp,mapInstruction] at hi
    cases hi
    exact Fin.castSucc_ne_last (ports j)

private theorem ld_no_push : NoPushFresh binaryLongDivisionProgram := by
  intro pc i b next hi
  unfold binaryLongDivisionProgram at hi
  split at hi
  · rename_i h
    have hp : pc.val < 19 := h
    interval_cases hv : pc.val <;>
      simp_all [longDivisionController] <;>
      (rcases hi with ⟨rfl,rfl,rfl⟩; decide)
  · split at hi
    · exact ld_block_no_push _ _ _ _ _ _ _ _ _ hi
    · exact ld_block_no_push _ _ _ _ _ _ _ _ _ hi

private theorem ld_pad (m n : ℕ) (input output : BitStackConfig 104 14)
    (ho : binaryLongDivisionProgram output.pc = .halt)
    (he : bitStackRun binaryLongDivisionProgram m input = output) (hm : m ≤ n) :
    bitStackRun binaryLongDivisionProgram n input = output := by
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm m extra,run_add,he,run_halt _ _ ho]

/-- G74: positive-divisor long division with canonical outputs, literal divisor
preservation, clean work, and a uniform quadratic bit budget. -/
theorem binary_stack_long_division_execution : BinaryLongDivisionPackage := by
  have hcontract : BinaryLongDivisionContract := by
    intro xs ds hd
    dsimp only
    obtain ⟨n,hn,he⟩ := ld_actual xs ds hd
    have hh : binaryLongDivisionProgram
        (binaryLongDivisionOutput ds (binaryLSBValue xs/binaryLSBValue ds)
          (binaryLSBValue xs%binaryLSBValue ds)).pc = .halt := rfl
    have hf := ld_pad _ _ _ _ hh he hn
    refine ⟨hf,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [hf]; rfl
    · rw [hf]; exact binary_lsb_value_bits _
    · rw [hf]; exact binary_lsb_value_bits _
    · rw [hf]; exact Nat.size_eq_bits_len _
    · rw [hf]; exact Nat.size_eq_bits_len _
    · rw [hf]
      change binaryLSBValue xs = binaryLSBValue ds *
        binaryLSBValue (binaryLSBValue xs / binaryLSBValue ds).bits +
        binaryLSBValue (binaryLSBValue xs % binaryLSBValue ds).bits
      rw [binary_lsb_value_bits,binary_lsb_value_bits]
      exact (Nat.div_add_mod _ _).symm
    · rw [hf]
      change binaryLSBValue (binaryLSBValue xs % binaryLSBValue ds).bits < binaryLSBValue ds
      rw [binary_lsb_value_bits]
      exact Nat.mod_lt (binaryLSBValue xs) hd
    · rw [hf]
      intro i h1 h2 h3
      fin_cases i <;> simp_all [binaryLongDivisionOutput]
    · rw [hf]; exact hh
    · intro extra
      exact ld_pad _ _ _ _ hh he (by omega)
    · intro k
      exact (fresh_and_space 104 13 binaryLongDivisionProgram ld_no_push
        (binaryLongDivisionInput xs ds) rfl k).1
    · intro k hk
      have hs := (fresh_and_space 104 13 binaryLongDivisionProgram ld_no_push
        (binaryLongDivisionInput xs ds) rfl k).2
      have hi : bitStackStoredBits (binaryLongDivisionInput xs ds) = xs.length+ds.length := by
        simp [bitStackStoredBits,binaryLongDivisionInput,Fin.sum_univ_succ]
      rw [hi] at hs
      omega
  refine ⟨hcontract,?_⟩
  intro a d hd
  have h := hcontract a.bits d.bits (by simpa only [binary_lsb_value_bits] using hd)
  simp only [binary_lsb_value_bits] at h
  exact ⟨h.1,h.2.2.1,h.2.2.2.1⟩

/-- The canonical-input consumer covers every natural dividend and positive
natural divisor, with the same physical execution and bit budget. -/
theorem binary_stack_long_division_all_nat_execution : BinaryLongDivisionAllNatConsumer :=
  binary_stack_long_division_execution.2

end QuantumAlgorithmResearch.LCHSCommutatorScaling
