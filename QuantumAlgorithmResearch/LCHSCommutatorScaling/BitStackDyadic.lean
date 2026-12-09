import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackDyadicModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCanonical
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssembly
set_option backward.isDefEq.respectTransparency false
/-! Physical signed dyadic floor. Every intermediate exit below is observed
at its actual arrival time; only control state 25 absorbs unused fuel. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackAssembly

private def dyCfg (pc : Fin 26) (x c s o sign : List Bool) : BitStackConfig 26 5 :=
  ⟨pc, ![x,c,s,o,sign]⟩

@[simp] private theorem dy_upd0 (a b c d e z : List Bool) :
    Function.update ![a,b,c,d,e] (0 : Fin 5) z = ![z,b,c,d,e] := by
  funext i; fin_cases i <;> simp
@[simp] private theorem dy_upd1 (a b c d e z : List Bool) :
    Function.update ![a,b,c,d,e] (1 : Fin 5) z = ![a,z,c,d,e] := by
  funext i; fin_cases i <;> simp
@[simp] private theorem dy_upd2 (a b c d e z : List Bool) :
    Function.update ![a,b,c,d,e] (2 : Fin 5) z = ![a,b,z,d,e] := by
  funext i; fin_cases i <;> simp
@[simp] private theorem dy_upd3 (a b c d e z : List Bool) :
    Function.update ![a,b,c,d,e] (3 : Fin 5) z = ![a,b,c,z,e] := by
  funext i; fin_cases i <;> simp
@[simp] private theorem dy_upd4 (a b c d e z : List Bool) :
    Function.update ![a,b,c,d,e] (4 : Fin 5) z = ![a,b,c,d,z] := by
  funext i; fin_cases i <;> simp

private def dyLoop (neg sticky : Bool) : Fin 26 := if neg then if sticky then 7 else 5 else 2
private def dyExit (neg sticky : Bool) : Fin 26 := if neg && sticky then 9 else 12

private theorem dy_entry (neg : Bool) (xs clock : List Bool) :
    bitStackRun binarySignedDyadicProgram 2 (binarySignedDyadicInput neg xs clock) =
      dyCfg (dyLoop neg false) xs clock [] [] [neg] := by
  cases neg <;> simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,
    binarySignedDyadicProgram,binarySignedDyadicInput,dyCfg,dyLoop]

private theorem dy_clock_pair (neg sticky c : Bool) (xs clock : List Bool) :
    bitStackRun binarySignedDyadicProgram 2
      (dyCfg (dyLoop neg sticky) xs (c::clock) [] [] [neg]) =
      dyCfg (dyLoop neg (sticky || xs.headD false)) xs.tail clock [] [] [neg] := by
  cases neg <;> cases sticky <;> cases xs with
  | nil => simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,
      binarySignedDyadicProgram,dyCfg,dyLoop]
  | cons b bs => cases b <;> simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,
      binarySignedDyadicProgram,dyCfg,dyLoop]

private theorem dy_clock (neg sticky : Bool) (xs clock : List Bool) :
    bitStackRun binarySignedDyadicProgram (2*clock.length+1)
      (dyCfg (dyLoop neg sticky) xs clock [] [] [neg]) =
      dyCfg (dyExit neg (sticky || (xs.take clock.length).any id))
        (xs.drop clock.length) [] [] [] [neg] := by
  induction clock generalizing xs sticky with
  | nil =>
    cases neg <;> cases sticky <;>
      simp [bitStackRun,bitStackStep,binarySignedDyadicProgram,dyCfg,dyLoop,dyExit]
  | cons c clock ih =>
    have ht : 2*(c::clock).length+1 = (2*clock.length+1)+2 := by simp; omega
    rw [ht,run_add,dy_clock_pair,ih]
    cases xs with
    | nil => simp
    | cons b bs => simp [Bool.or_assoc]

/-- Specification increment; the machine realizes it with states 9--14. -/
private def dyInc : List Bool → List Bool
  | [] => [true]
  | false::xs => true::xs
  | true::xs => false::dyInc xs

private theorem dy_inc_value (xs : List Bool) :
    binaryLSBValue (dyInc xs) = binaryLSBValue xs + 1 := by
  induction xs with
  | nil => simp [dyInc,binaryLSBValue]
  | cons b xs ih => cases b <;> (simp [dyInc,binaryLSBValue,ih]; omega)

private theorem dy_inc_length (xs : List Bool) : (dyInc xs).length ≤ xs.length+1 := by
  induction xs with
  | nil => simp [dyInc]
  | cons b xs ih =>
    cases b with
    | false => simp [dyInc]
    | true => simpa [dyInc] using ih

private theorem dy_reverse (xs scratch sign : List Bool) :
    bitStackRun binarySignedDyadicProgram (2*xs.length+1)
      (dyCfg 12 xs [] scratch [] sign) =
      dyCfg 15 [] [] (xs.reverse++scratch) [] sign := by
  induction xs generalizing scratch with
  | nil => simp [bitStackRun,bitStackStep,binarySignedDyadicProgram,dyCfg]
  | cons b xs ih =>
    have hs : bitStackRun binarySignedDyadicProgram 2
        (dyCfg 12 (b::xs) [] scratch [] sign) = dyCfg 12 xs [] (b::scratch) [] sign := by
      cases b <;> simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,
        binarySignedDyadicProgram,dyCfg]
    have ht : 2*(b::xs).length+1 = (2*xs.length+1)+2 := by simp; omega
    rw [ht,run_add,hs,ih]
    simp [List.reverse_cons,List.append_assoc]

private theorem dy_carry (xs scratch sign : List Bool) :
    ∃ n ≤ 2*xs.length+3, bitStackRun binarySignedDyadicProgram n
      (dyCfg 9 xs [] scratch [] sign) =
      dyCfg 15 [] [] ((dyInc xs).reverse++scratch) [] sign := by
  induction xs generalizing scratch with
  | nil =>
    refine ⟨3,by simp,?_⟩
    simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,
      binarySignedDyadicProgram,dyCfg,dyInc]
  | cons b xs ih =>
    cases b with
    | false =>
      refine ⟨(2*xs.length+1)+2,by simp,?_⟩
      have hs : bitStackRun binarySignedDyadicProgram 2
          (dyCfg 9 (false::xs) [] scratch [] sign) =
          dyCfg 12 xs [] (true::scratch) [] sign := by
        simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,
          binarySignedDyadicProgram,dyCfg]
      rw [run_add,hs,dy_reverse]
      simp [dyInc,List.reverse_cons,List.append_assoc]
    | true =>
      obtain ⟨n,hn,he⟩ := ih (false::scratch)
      refine ⟨n+2,by simp; omega,?_⟩
      have hs : bitStackRun binarySignedDyadicProgram 2
          (dyCfg 9 (true::xs) [] scratch [] sign) =
          dyCfg 9 xs [] (false::scratch) [] sign := by
        simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,
          binarySignedDyadicProgram,dyCfg]
      rw [run_add,hs,he]
      simp [dyInc,List.reverse_cons,List.append_assoc]

private theorem dy_output_reverse (scratch out sign : List Bool) :
    bitStackRun binarySignedDyadicProgram (2*scratch.length+1)
      (dyCfg 16 [] [] scratch out sign) =
      dyCfg 19 [] [] [] (scratch.reverse++out) sign := by
  induction scratch generalizing out with
  | nil => simp [bitStackRun,bitStackStep,binarySignedDyadicProgram,dyCfg]
  | cons b scratch ih =>
    have hs : bitStackRun binarySignedDyadicProgram 2
        (dyCfg 16 [] [] (b::scratch) out sign) =
        dyCfg 16 [] [] scratch (b::out) sign := by
      cases b <;> simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,
        binarySignedDyadicProgram,dyCfg]
    have ht : 2*(b::scratch).length+1 = (2*scratch.length+1)+2 := by simp; omega
    rw [ht,run_add,hs,ih]
    simp [List.reverse_cons,List.append_assoc]

private theorem dy_trim (scratch sign : List Bool) :
    ∃ n ≤ 2*scratch.length+1, bitStackRun binarySignedDyadicProgram n
      (dyCfg 15 [] [] scratch [] sign) =
      dyCfg 19 [] [] [] (binaryLSBValue scratch.reverse).bits sign := by
  induction scratch with
  | nil =>
    refine ⟨1,by simp,?_⟩
    simp [bitStackRun,bitStackStep,binarySignedDyadicProgram,dyCfg,binaryLSBValue]
  | cons b scratch ih =>
    cases b with
    | false =>
      obtain ⟨n,hn,he⟩ := ih
      refine ⟨n+1,by simp; omega,?_⟩
      have hs : bitStackRun binarySignedDyadicProgram 1
          (dyCfg 15 [] [] (false::scratch) [] sign) = dyCfg 15 [] [] scratch [] sign := by
        simp [bitStackRun,bitStackStep,binarySignedDyadicProgram,dyCfg]
      rw [run_add,hs,he]
      simp [List.reverse_cons,binary_lsb_value_append,binaryLSBValue]
    | true =>
      refine ⟨(2*scratch.length+1)+2,by simp; omega,?_⟩
      have hs : bitStackRun binarySignedDyadicProgram 2
          (dyCfg 15 [] [] (true::scratch) [] sign) = dyCfg 16 [] [] scratch [true] sign := by
        simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,
          binarySignedDyadicProgram,dyCfg]
      rw [run_add,hs,dy_output_reverse]
      simp [List.reverse_cons,binary_lsb_bits_append_true]

private def dyNumber (neg : Bool) (n : ℕ) : ℤ := if neg then -(n : ℤ) else n

private theorem dy_bits_nil (n : ℕ) : n.bits = [] ↔ n = 0 := by
  constructor
  · intro h
    have hv := binary_lsb_value_bits n
    rw [h] at hv
    exact hv.symm
  · rintro rfl; rfl

private theorem dy_canonical (neg : Bool) (n : ℕ) :
    (if n.bits = [] then [false] else neg::n.bits) =
      decide (dyNumber neg n < 0)::(dyNumber neg n).natAbs.bits := by
  by_cases hn : n = 0
  · subst n; cases neg <;> simp [dyNumber]
  · have hp : 0 < n := Nat.pos_of_ne_zero hn
    cases neg <;> simp [dyNumber,dy_bits_nil,hn,hp]

private theorem dy_finish (neg : Bool) (n : ℕ) :
    bitStackRun binarySignedDyadicProgram 4 (dyCfg 19 [] [] [] n.bits [neg]) =
      binarySignedDyadicOutput (dyNumber neg n) := by
  have hs : ∀ bits : List Bool,
      bitStackRun binarySignedDyadicProgram 4 (dyCfg 19 [] [] [] bits [neg]) =
        dyCfg 25 [] [] [] (if bits = [] then [false] else neg::bits) [] := by
    intro bits
    cases neg <;> cases bits with
    | nil => simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,
        binarySignedDyadicProgram,dyCfg]
    | cons b bs => cases b <;> simp [bitStackRun,Function.iterate_succ_apply,bitStackStep,
        binarySignedDyadicProgram,dyCfg]
  rw [hs,dy_canonical]
  rfl

private theorem dy_split (xs : List Bool) (k : ℕ) :
    binaryLSBValue xs = binaryLSBValue (xs.take k) + 2^k*binaryLSBValue (xs.drop k) := by
  induction k generalizing xs with
  | zero => simp [binaryLSBValue]
  | succ k ih =>
    cases xs with
    | nil => simp [binaryLSBValue]
    | cons b xs =>
      simp only [List.take_succ_cons,List.drop_succ_cons,binaryLSBValue,pow_succ]
      rw [ih xs]
      ring

private theorem dy_remainder_bound (xs : List Bool) (k : ℕ) :
    binaryLSBValue (xs.take k) < 2^k := by
  induction k generalizing xs with
  | zero => simp [binaryLSBValue]
  | succ k ih =>
    cases xs with
    | nil => simp [binaryLSBValue]
    | cons b xs =>
      have h := ih xs
      cases b <;> simp only [List.take_succ_cons,binaryLSBValue,
        Bool.toNat_false,Bool.toNat_true,pow_succ] <;> omega

private theorem dy_zero_iff (xs : List Bool) :
    binaryLSBValue xs = 0 ↔ xs.any id = false := by
  induction xs with
  | nil => simp [binaryLSBValue]
  | cons b xs ih => cases b <;> simp [binaryLSBValue,ih]

private theorem dy_floor (neg : Bool) (xs : List Bool) (k : ℕ) :
    binarySignedValue neg xs / (2 : ℤ)^k =
      dyNumber neg (binaryLSBValue (xs.drop k) +
        if neg && (xs.take k).any id then 1 else 0) := by
  have hd : (0 : ℤ) < 2^k := by positivity
  have he : (binaryLSBValue xs : ℤ) = (binaryLSBValue (xs.take k) : ℤ) +
      (2 : ℤ)^k*(binaryLSBValue (xs.drop k) : ℤ) := by exact_mod_cast dy_split xs k
  have hr : (binaryLSBValue (xs.take k) : ℤ) < (2 : ℤ)^k := by
    exact_mod_cast dy_remainder_bound xs k
  have hr0 : (0 : ℤ) ≤ binaryLSBValue (xs.take k) := by positivity
  cases neg with
  | false =>
    simp only [binarySignedValue,dyNumber,Bool.false_and,Bool.false_eq_true,
      if_false,Nat.add_zero]
    apply (Int.ediv_eq_iff_of_pos hd).2
    constructor <;> nlinarith [he]
  | true =>
    by_cases hs : (xs.take k).any id = false
    · have hz : binaryLSBValue (xs.take k) = 0 := (dy_zero_iff _).2 hs
      simp only [binarySignedValue,dyNumber,Bool.true_and,hs,Bool.false_eq_true,
        if_false,if_true,Nat.add_zero]
      apply (Int.ediv_eq_iff_of_pos hd).2
      simp only [hz,Nat.cast_zero,zero_add] at he
      constructor <;> nlinarith [he]
    · have hs' : (xs.take k).any id = true := Bool.eq_true_of_not_eq_false hs
      have hp : (0 : ℤ) < binaryLSBValue (xs.take k) := by
        have hn : binaryLSBValue (xs.take k) ≠ 0 := by
          intro hz; exact hs ((dy_zero_iff _).1 hz)
        exact_mod_cast Nat.pos_of_ne_zero hn
      simp only [binarySignedValue,dyNumber,Bool.true_and,hs',if_true,Nat.cast_add,
        Nat.cast_one]
      apply (Int.ediv_eq_iff_of_pos hd).2
      constructor <;> nlinarith [he]

private theorem dy_core (neg sticky : Bool) (xs : List Bool) :
    ∃ n ≤ 2*xs.length+3, bitStackRun binarySignedDyadicProgram n
      (dyCfg (dyExit neg sticky) xs [] [] [] [neg]) =
      dyCfg 15 [] []
        ((if neg && sticky then dyInc xs else xs).reverse) [] [neg] := by
  cases neg <;> cases sticky
  all_goals simp only [dyExit,Bool.false_and,Bool.true_and,Bool.false_eq_true,if_false,if_true]
  all_goals first
    | exact ⟨2*xs.length+1,by omega,by simpa using dy_reverse xs [] [false]⟩
    | exact ⟨2*xs.length+1,by omega,by simpa using dy_reverse xs [] [true]⟩
    | simpa using dy_carry xs [] [true]

private theorem dy_pad (m n : ℕ) (x : BitStackConfig 26 5) (z : ℤ)
    (he : bitStackRun binarySignedDyadicProgram n x = binarySignedDyadicOutput z)
    (hn : n ≤ m) : bitStackRun binarySignedDyadicProgram m x = binarySignedDyadicOutput z := by
  have hm : m = (m-n)+n := by omega
  rw [hm,run_add,he]
  exact run_halt _ _ rfl _

private theorem dy_exec (neg : Bool) (xs clock : List Bool) :
    bitStackRun binarySignedDyadicProgram (binarySignedDyadicBudget xs clock)
      (binarySignedDyadicInput neg xs clock) =
      binarySignedDyadicOutput (binarySignedValue neg xs / (2 : ℤ)^clock.length) := by
  let tail := xs.drop clock.length
  let sticky := (xs.take clock.length).any id
  let rounded := if neg && sticky then dyInc tail else tail
  obtain ⟨n,hn,hcore⟩ := dy_core neg sticky tail
  obtain ⟨t,ht,htrim⟩ := dy_trim rounded.reverse [neg]
  have hval : binaryLSBValue rounded = binaryLSBValue tail +
      if neg && sticky then 1 else 0 := by
    dsimp only [rounded]
    split <;> simp_all [dy_inc_value]
  have hl : rounded.length ≤ xs.length+1 := by
    have hdrop : (xs.drop clock.length).length ≤ xs.length := by simp
    dsimp only [rounded,tail]
    split
    · exact (dy_inc_length _).trans (by omega)
    · omega
  have hn' : n ≤ 2*xs.length+3 := by
    have hdrop : (xs.drop clock.length).length ≤ xs.length := by simp
    dsimp [tail] at hn
    omega
  have ht' : t ≤ 2*(xs.length+1)+1 := by simpa using ht.trans (by simpa using Nat.add_le_add_right (Nat.mul_le_mul_left 2 hl) 1)
  have hr : bitStackRun binarySignedDyadicProgram (4+t+(n+(2*clock.length+1+2)))
      (binarySignedDyadicInput neg xs clock) =
      binarySignedDyadicOutput (binarySignedValue neg xs / (2 : ℤ)^clock.length) := by
    rw [run_add binarySignedDyadicProgram (4+t),
      run_add binarySignedDyadicProgram 4,run_add binarySignedDyadicProgram n,
      run_add binarySignedDyadicProgram (2*clock.length+1),dy_entry,dy_clock]
    simp only [Bool.false_or]
    rw [hcore]
    change bitStackRun binarySignedDyadicProgram 4
      (bitStackRun binarySignedDyadicProgram t (dyCfg 15 [] [] rounded.reverse [] [neg])) = _
    rw [htrim,List.reverse_reverse,dy_finish,dy_floor]
    rw [hval]
  apply dy_pad _ _ _ _ hr
  dsimp [binarySignedDyadicBudget]
  omega

private theorem dy_decode (z : ℤ) :
    binarySignedTapeValue (decide (z<0)::z.natAbs.bits) = z := by
  by_cases hz : z < 0
  · simp [binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,abs_of_neg hz]
  · simp [binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,
      abs_of_nonneg (le_of_not_gt hz)]

private theorem dy_contract : BinarySignedDyadicContract := by
  intro neg xs clock
  dsimp only
  have he := dy_exec neg xs clock
  refine ⟨he,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [he]; exact dy_decode _
  · rw [he]; simp [binarySignedDyadicOutput,Nat.size_eq_bits_len,Nat.add_comm]
  · rw [he]; rfl
  · intro i hi
    rw [he]
    fin_cases i <;> simp_all [binarySignedDyadicOutput]
  · rw [he]; rfl
  · intro extra
    exact dy_pad _ _ _ _ he (by omega)
  · intro k hk
    have h := run_stored binarySignedDyadicProgram (binarySignedDyadicInput neg xs clock) k
    have hi : bitStackStoredBits (binarySignedDyadicInput neg xs clock) =
        xs.length+clock.length+1 := by
      simp [bitStackStoredBits,binarySignedDyadicInput,Fin.sum_univ_succ]
      omega
    rw [hi] at h
    omega

/-- G64: actual signed dyadic floor, canonical sign/magnitude, cleanup,
halt absorption, every prefix's space, and all integer encodings. -/
theorem binary_stack_signed_dyadic_execution : BinarySignedDyadicPackage := by
  refine ⟨dy_contract,?_⟩
  intro x clock
  dsimp only
  have hx : binarySignedValue (decide (x<0)) x.natAbs.bits = x := dy_decode x
  have h := dy_contract (decide (x<0)) x.natAbs.bits clock
  dsimp only at h
  rw [hx] at h
  exact ⟨h.1,h.2.1⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling
