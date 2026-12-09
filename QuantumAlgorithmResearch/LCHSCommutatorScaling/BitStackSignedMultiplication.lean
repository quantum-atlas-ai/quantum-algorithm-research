import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSignedMulModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackMultiplication
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssembly
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSigned
set_option backward.isDefEq.respectTransparency false
/-! Physical signed multiplication through the two frozen unsigned fragments.
The core continuation, operand drain and canonical sign suffix are paid steps.
Only the final halt absorbs the remaining budget. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open scoped Classical BigOperators

private def mulCfg (pc : Fin 189) (xs ys out : List Bool) : BitStackConfig 189 9 :=
  ⟨pc, ![xs,ys,[],out,[],[],[],[],[]]⟩
private def mulOffset (q : Bool) : ℕ := if q then 100 else 11
private def mulExit (q : Bool) : Fin 189 := if q then 4 else 3
private def mulSuffix (q : Bool) : Fin 189 := if q then 6 else 5
private def mulEmbedding (q : Bool) : Fin 89 ↪ Fin 189 :=
  signedMulPC (mulOffset q) (by cases q <;> decide)
private def mulNumber (q : Bool) (n : ℕ) : ℤ := if q then -(n : ℤ) else n

private theorem upd0 (a b c d e f g h i z : List Bool) :
    Function.update ![a,b,c,d,e,f,g,h,i] (0 : Fin 9) z = ![z,b,c,d,e,f,g,h,i] := by
  funext j; fin_cases j <;> simp
private theorem upd1 (a b c d e f g h i z : List Bool) :
    Function.update ![a,b,c,d,e,f,g,h,i] (1 : Fin 9) z = ![a,z,c,d,e,f,g,h,i] := by
  funext j; fin_cases j <;> simp
private theorem upd3 (a b c d e f g h i z : List Bool) :
    Function.update ![a,b,c,d,e,f,g,h,i] (3 : Fin 9) z = ![a,b,c,z,e,f,g,h,i] := by
  funext j; fin_cases j <;> simp

private theorem mul_run_add (m n : ℕ) (x : BitStackConfig 189 9) :
    bitStackRun binarySignedMulProgram (m+n) x =
      bitStackRun binarySignedMulProgram m (bitStackRun binarySignedMulProgram n x) :=
  Function.iterate_add_apply _ _ _ _

private theorem mul_entry (nx ny : Bool) (xs ys : List Bool) :
    bitStackRun binarySignedMulProgram 2 (binarySignedMulInput nx ny xs ys) =
      mulCfg (if Bool.xor nx ny then 100 else 11) xs ys [] := by
  cases nx <;> cases ny <;>
    simp [bitStackRun,Function.iterate_succ_apply,binarySignedMulInput,
      binarySignedMulProgram,signedMulController,mulCfg,bitStackStep,upd0,upd1]

private theorem mul_spec (q : Bool) : FragmentSpec binaryStackMulProgram binarySignedMulProgram
    (mulEmbedding q) signedMulPorts (fun _ => paidJump (mulExit q)) := by
  cases q <;> intro i <;> fin_cases i <;> rfl

private theorem mul_frame (v f : Fin 8 → List Bool) :
    framedTapes signedMulPorts v f = v := by
  funext i
  exact framed_at signedMulPorts v f i

private theorem snoc_vec8 (a b c d e f g h i : List Bool) :
    Fin.snoc (![a,b,c,d,e,f,g,h] : Fin 8 → List Bool) i = ![a,b,c,d,e,f,g,h,i] := by
  funext j; fin_cases j <;> rfl

private theorem mul_core (q : Bool) (xs ys : List Bool) :
    ∃ steps ≤ 64*(xs.length+ys.length+1)^2+1,
      bitStackRun binarySignedMulProgram steps
        (mulCfg (if q then 100 else 11) xs ys []) =
        mulCfg (mulExit q) [] ys (binaryLSBValue xs*binaryLSBValue ys).bits := by
  let frame : Fin 8 → List Bool := ![xs,ys,[],[],[],[],[],[]]
  have hr := (binary_stack_multiplication_execution xs ys).1
  obtain ⟨steps,_,hb,he⟩ := paid_fragment_jump 89 189 8 8
    binaryStackMulProgram binarySignedMulProgram (mulEmbedding q) signedMulPorts
    (fun _ => paidJump (mulExit q)) (mul_spec q) (binaryStackMulInput xs ys) frame
    (64*(xs.length+ys.length+1)^2) (mulExit q)
    (by rw [hr]; rfl) rfl
  rw [hr] at he
  refine ⟨steps,hb,?_⟩
  cases q <;> simpa [embedFragment,mul_frame,binaryStackMulInput,binaryStackMulOutput,
    frame,mulEmbedding,signedMulPC,mulOffset,snoc_vec8,mulCfg] using he

private theorem mul_drain (q : Bool) (ys out : List Bool) :
    bitStackRun binarySignedMulProgram (ys.length+1) (mulCfg (mulExit q) [] ys out) =
      mulCfg (mulSuffix q) [] [] out := by
  induction ys with
  | nil =>
    cases q <;> simp [bitStackRun,mulCfg,mulExit,mulSuffix,bitStackStep,
      binarySignedMulProgram,signedMulController]
  | cons b ys ih =>
    have hs : bitStackRun binarySignedMulProgram 1 (mulCfg (mulExit q) [] (b::ys) out) =
        mulCfg (mulExit q) [] ys out := by
      cases q <;> cases b <;> simp [bitStackRun,mulCfg,mulExit,bitStackStep,
        binarySignedMulProgram,signedMulController,upd1]
    rw [List.length_cons,mul_run_add,hs]
    exact ih

private theorem mul_finish_raw (q : Bool) (bits : List Bool) :
    bitStackRun binarySignedMulProgram 3 (mulCfg (mulSuffix q) [] [] bits) =
      mulCfg 10 [] [] (if bits = [] then [false] else q::bits) := by
  cases q <;> cases bits with
  | nil =>
    simp [bitStackRun,Function.iterate_succ_apply,mulCfg,mulSuffix,bitStackStep,
      binarySignedMulProgram,signedMulController,upd3]
  | cons b bs =>
    cases b <;> simp [bitStackRun,Function.iterate_succ_apply,mulCfg,mulSuffix,bitStackStep,
      binarySignedMulProgram,signedMulController,upd3]

private theorem mul_bits_nil (n : ℕ) : n.bits = [] ↔ n = 0 := by
  constructor
  · intro h
    have hv := binary_lsb_value_bits n
    rw [h] at hv
    exact hv.symm
  · intro h; subst n; rfl

private theorem mul_canonical (q : Bool) (n : ℕ) :
    (if n.bits = [] then [false] else q::n.bits) =
      decide (mulNumber q n < 0)::(mulNumber q n).natAbs.bits := by
  by_cases hn : n = 0
  · subst n; cases q <;> simp [mulNumber]
  · have hp : 0 < n := Nat.pos_of_ne_zero hn
    cases q <;> simp [mulNumber,mul_bits_nil,hn,hp]

private theorem mul_finish (q : Bool) (n : ℕ) :
    bitStackRun binarySignedMulProgram 3 (mulCfg (mulSuffix q) [] [] n.bits) =
      binarySignedMulOutput (mulNumber q n) := by
  rw [mul_finish_raw,mul_canonical]
  rfl

private theorem mul_value (nx ny : Bool) (xs ys : List Bool) :
    binarySignedValue nx xs * binarySignedValue ny ys =
      mulNumber (Bool.xor nx ny) (binaryLSBValue xs*binaryLSBValue ys) := by
  cases nx <;> cases ny <;> simp [binarySignedValue,mulNumber,Nat.cast_mul]

private theorem mul_decode (z : ℤ) :
    binarySignedTapeValue (decide (z<0)::z.natAbs.bits) = z := by
  by_cases hz : z < 0
  · simp [binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,
      abs_of_neg hz]
  · simp [binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,
      abs_of_nonneg (le_of_not_gt hz)]

private theorem mul_pad (m n : ℕ) (x : BitStackConfig 189 9) (z : ℤ)
    (he : bitStackRun binarySignedMulProgram n x = binarySignedMulOutput z)
    (hn : n ≤ m) : bitStackRun binarySignedMulProgram m x = binarySignedMulOutput z := by
  have hm : m = (m-n)+n := by omega
  rw [hm,mul_run_add,he]
  exact Function.iterate_fixed (by rfl) (m-n)

private theorem mul_cost (m n k : ℕ) (hk : k ≤ 64*(m+n+1)^2+1) :
    3+(n+1)+(k+2) ≤ 80*(m+n+1)^2 := by
  have hs : m+n+1 ≤ (m+n+1)^2 := by
    nlinarith [Nat.zero_le ((m+n)*(m+n+1))]
  nlinarith

private theorem mul_exec (nx ny : Bool) (xs ys : List Bool) :
    bitStackRun binarySignedMulProgram (binarySignedMulBudget xs ys)
      (binarySignedMulInput nx ny xs ys) =
      binarySignedMulOutput (binarySignedValue nx xs*binarySignedValue ny ys) := by
  obtain ⟨k,hk,hcore⟩ := mul_core (Bool.xor nx ny) xs ys
  have he := mul_entry nx ny xs ys
  have hd := mul_drain (Bool.xor nx ny) ys (binaryLSBValue xs*binaryLSBValue ys).bits
  have hf := mul_finish (Bool.xor nx ny) (binaryLSBValue xs*binaryLSBValue ys)
  have hr : bitStackRun binarySignedMulProgram (3+(ys.length+1)+(k+2))
      (binarySignedMulInput nx ny xs ys) =
      binarySignedMulOutput (binarySignedValue nx xs*binarySignedValue ny ys) := by
    rw [mul_run_add (3+(ys.length+1)) (k+2),mul_run_add 3 (ys.length+1),
      mul_run_add k 2,he,hcore,hd,hf,← mul_value]
  exact mul_pad _ _ _ _ hr (mul_cost xs.length ys.length k hk)

private theorem mul_no_push_fresh : NoPushFresh binarySignedMulProgram := by
  have ht : ∀ pc : Fin 189,
      match binarySignedMulProgram pc with
      | .push i _ _ => i ≠ 8
      | _ => True := by
    intro pc
    fin_cases pc <;> simp [binarySignedMulProgram,signedMulController,signedMulBlock,
      mapInstruction,binaryStackMulProgram,signedMulPorts,reservedPorts]
  intro pc i b next hi
  have h := ht pc
  rw [hi] at h
  exact h

private theorem mul_contract : BinarySignedMultiplicationContract := by
  intro nx ny xs ys
  dsimp only
  have he := mul_exec nx ny xs ys
  refine ⟨he,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [he]
    exact mul_decode _
  · rw [he]
    simp [binarySignedMulOutput,Nat.size_eq_bits_len,Nat.add_comm]
  · rw [he]; rfl
  · intro i hi
    rw [he]
    fin_cases i <;> simp_all [binarySignedMulOutput]
  · rw [he]
    change binarySignedTapeValue (decide (_ < (0 : ℤ)) :: (Int.natAbs _).bits) = _
    rw [mul_decode]
    rfl
  · rw [he]; rfl
  · intro extra
    exact mul_pad _ _ _ _ he (by omega)
  · intro k
    exact (fresh_and_space 189 8 binarySignedMulProgram mul_no_push_fresh
      (binarySignedMulInput nx ny xs ys) rfl k).1
  · intro k hk
    have h := (fresh_and_space 189 8 binarySignedMulProgram mul_no_push_fresh
      (binarySignedMulInput nx ny xs ys) rfl k).2
    have hi : bitStackStoredBits (binarySignedMulInput nx ny xs ys) =
        xs.length+ys.length+2 := by
      simp [bitStackStoredBits,binarySignedMulInput,Fin.sum_univ_succ]
      omega
    rw [hi] at h
    omega

/-- G63: full physical signed multiplication, including canonical output,
paid continuations, clean scratch, all prefixes, halt absorption and every
integer payload of the raw multiplication consumer. -/
theorem binary_stack_signed_multiplication_execution : BinarySignedMultiplicationPackage := by
  refine ⟨mul_contract,?_⟩
  intro x y
  dsimp only
  have hx : binarySignedValue (decide (x<0)) x.natAbs.bits = x := mul_decode x
  have hy : binarySignedValue (decide (y<0)) y.natAbs.bits = y := mul_decode y
  have h := mul_contract (decide (x<0)) (decide (y<0)) x.natAbs.bits y.natAbs.bits
  dsimp only at h
  rw [hx,hy] at h
  exact ⟨h.1,h.2.1⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling
