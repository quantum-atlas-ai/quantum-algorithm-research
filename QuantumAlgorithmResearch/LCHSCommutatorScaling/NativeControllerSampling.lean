import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerSetup
import Qatlib.Concepts.QftPreparation.LocalQFTImplementation
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController
open Turing

open scoped Classical BigOperators

/-- Reversal is only a semantic reindexing of histories, not an operation
executed by the finite controller or stored in its local state. -/
def sampleBitReverse (w : ℕ) : Equiv.Perm (Reg w) where
  toFun x := fun i => x (Fin.rev i)
  invFun x := fun i => x (Fin.rev i)
  left_inv x := by funext i; simp only [Fin.rev_rev]
  right_inv x := by funext i; simp only [Fin.rev_rev]

def windowHistoryReverse (w : ℕ) : Equiv.Perm (Reg (w+1)) :=
  (regSuccEquiv w).trans
    ((Equiv.prodCongr (sampleBitReverse w) (Equiv.refl Bool)).trans (regSuccEquiv w).symm)

theorem window_history_split (w : ℕ) (z : Reg (w+1)) :
    regSuccEquiv w (windowHistoryReverse w z)=
      (fun i => (regSuccEquiv w z).1 (Fin.rev i),(regSuccEquiv w z).2) := by
  simp only [windowHistoryReverse,Equiv.trans_apply,Equiv.prodCongr_apply,
    Equiv.apply_symm_apply]
  rfl

theorem window_history_prefix (w : ℕ) (z : Reg (w+1)) (i : Fin w) :
    windowHistoryReverse w z i.castSucc=z (Fin.rev i).castSucc :=
  congrFun (congrArg Prod.fst (window_history_split w z)) i

theorem window_history_active (w : ℕ) (z : Reg (w+1)) :
    windowHistoryReverse w z (Fin.last w)=z (Fin.last w) :=
  congrArg Prod.snd (window_history_split w z)

theorem window_history_involutive (w : ℕ) :
    Function.Involutive (windowHistoryReverse w) := by
  intro z
  apply (regSuccEquiv w).injective
  simp only [window_history_split,Fin.rev_rev]

theorem reg_value_lsb_succ (n : ℕ) (x : Reg (n+1)) :
    regValueLsb (n+1) x=(if x 0 then 1 else 0)+
      2*regValueLsb n (fun i => x i.succ) := by
  unfold regValueLsb
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  simp only [Fin.val_zero,pow_zero,Nat.mul_one,Fin.val_succ,pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem binary_value_ofFn (n : ℕ) (x : Reg n) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue (List.ofFn x)=regValueLsb n x := by
  induction n with
  | zero => simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue,regValueLsb]
  | succ n ih =>
    rw [List.ofFn_succ,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.binary_cons,ih,reg_value_lsb_succ]
    cases x 0 <;> simp [Nat.bit,Nat.add_comm]

def sampledRound (w : ℕ) (z : Reg (w+1)) : ℕ :=
  if (regSuccEquiv w z).2 then
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue (List.ofFn (regSuccEquiv w z).1)
  else 0

/-- The actual little-endian sample is the old MSB-first reference after
reversing just the sampled coordinates. The active coordinate is unchanged. -/
theorem sampled_round_reference (w : ℕ) (z : Reg (w+1)) :
    (rationalWindowRound w (windowHistoryReverse w z)).val=sampledRound w z := by
  unfold rationalWindowRound sampledRound
  rw [window_history_split]
  cases (regSuccEquiv w z).2 with
  | false => simp
  | true =>
    simp only [reduceIte]
    rw [bitVecEquiv_val_eq_regValue,binary_value_ofFn]
    have hr := regValueLsb_comp_rev w
      (fun i => (regSuccEquiv w z).1 (Fin.rev i))
    simpa only [Fin.rev_rev] using hr.symm

/-- Every observable, including a public resource ledger depending on the
sampled round, may be reindexed. No independence from success is assumed. -/
theorem sampled_round_sum {V : Type} [AddCommMonoid V] (w : ℕ)
    (f : ℕ → V) :
    (∑ z : Reg (w+1),f (sampledRound w z))=
      ∑ z : Reg (w+1),f (rationalWindowRound w z).val := by
  simp_rw [←sampled_round_reference]
  exact Equiv.sum_comp (windowHistoryReverse w)
    (fun z => f (rationalWindowRound w z).val)

theorem sampling_get_put_counter (v : Local) (s : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.Local) :
    getCounter (putCounter v s)=s := rfl
theorem sampling_put_put_counter (v : Local) (s t : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.Local) :
    putCounter (putCounter v s) t=putCounter v t := rfl
theorem sampling_put_get_counter (v : Local) : putCounter v (getCounter v)=v := rfl

theorem sampling_counter_frame (job : DecrementJob) (S : Store) (bits : Bits)
    (ht : S .counterTemporary=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (pair (decrementBank job) .counterTemporary) S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair bits [])=
      Function.update S (decrementBank job) bits := by
  have hinj : Function.Injective (pair (decrementBank job) .counterTemporary) := by
    cases job <;> exact setup_pair_injective _ _ (by decide)
  apply setup_frame_eq _ hinj
  · intro k
    have h10 : Bank.counterTemporary≠decrementBank job := by cases job <;> decide
    fin_cases k <;> simp [pair,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair,h10,ht]
  · intro b hb
    have hne : b≠decrementBank job := Ne.symm (hb 0)
    simp only [Function.update_of_ne hne]

/-- Positive decrement retains fixed width. In particular the result is not
silently replaced by a canonical Nat.bits word. -/
theorem sampling_counter_positive (job : DecrementJob) (v : Local) (S : Store)
    (input : Bits) (hb : S (decrementBank job)=input) (ht : S .counterTemporary=[])
    (hp : 0<Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input) :
    ∃ output : Bits,output.length=input.length ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue output+1=
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.decrement job .borrow) v S)
        (sourceConfig (afterDecrement job) (putCounter v (true,none))
          (Function.update S (decrementBank job) output)) (10*(1+input.length)^2) := by
  obtain ⟨ticks,output,_,hlen,hvalue,hr,hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.decrement_positive input (getCounter v) hp
  have hinj : Function.Injective (pair (decrementBank job) .counterTemporary) := by
    cases job <;> exact setup_pair_injective _ _ (by decide)
  have hbefore : ∀ k,S (pair (decrementBank job) .counterTemporary k)=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair input [] k := by intro k; fin_cases k <;> assumption
  have he := setup_framed_call _ hinj (Label.decrement job) (afterDecrement job)
    getCounter putCounter sampling_get_put_counter sampling_put_put_counter sampling_put_get_counter
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.program (fun _ => rfl) .borrow v S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair input [])
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair output []) (true,none) ticks _ hbefore hr hc
  rw [sampling_counter_frame job S output ht] at he
  exact ⟨output,hlen,hvalue,he⟩

/-- A zero counter is genuinely scanned to underflow and becomes all ones of
the same fixed width, before the caller's separate paid drain. -/
theorem sampling_counter_zero (job : DecrementJob) (v : Local) (S : Store)
    (input : Bits) (hb : S (decrementBank job)=input) (ht : S .counterTemporary=[])
    (hz : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input=0) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.decrement job .borrow) v S)
      (sourceConfig (afterDecrement job) (putCounter v (false,none))
        (Function.update S (decrementBank job) (List.replicate input.length true)))
      (10*(1+input.length)^2) := by
  obtain ⟨hr,hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.decrement_zero input (getCounter v) hz
  have hinj : Function.Injective (pair (decrementBank job) .counterTemporary) := by
    cases job <;> exact setup_pair_injective _ _ (by decide)
  have hbefore : ∀ k,S (pair (decrementBank job) .counterTemporary k)=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair input [] k := by intro k; fin_cases k <;> assumption
  have he := setup_framed_call _ hinj (Label.decrement job) (afterDecrement job)
    getCounter putCounter sampling_get_put_counter sampling_put_put_counter sampling_put_get_counter
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.program (fun _ => rfl) .borrow v S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair input [])
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair (List.replicate input.length true) []) (false,none)
    (2*input.length+2) _ hbefore hr hc
  rw [sampling_counter_frame job S _ ht] at he
  exact he

theorem sampling_transfer (ports : Fin 2 → Bank) (hinj : Function.Injective ports)
    (labels : Fin 1 → Label) (returnTo : Label)
    (hcode : ∀ l,setupSource (labels l)=
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt ports labels returnTo getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l))
    (v : Local) (S : Store) (xs ys : Bits)
    (hb : ∀ k,S (ports k)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair xs ys k) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (labels 0) v S)
      (sourceConfig returnTo (putIO v none)
        (writePair S (ports 0) (ports 1) [] (xs.reverse++ys)))
      (xs.length*(2*(xs.length+ys.length)+5)+3) := by
  have he := setup_framed_call ports hinj labels returnTo getIO putIO
    setup_get_put_io setup_put_put_io setup_put_get_io
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram hcode 0 v S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair xs ys)
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] (xs.reverse++ys)) none (xs.length+1) _ hb
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run xs ys (getIO v)) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock xs ys (getIO v)).le
  have hf : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame ports S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] (xs.reverse++ys))=
      writePair S (ports 0) (ports 1) [] (xs.reverse++ys) := by
    apply setup_frame_eq _ hinj
    · intro k
      have h01 : ports 0≠ports 1 := fun h => (by decide : (0 : Fin 2)≠1) (hinj h)
      fin_cases k <;> simp [writePair,h01]
    · intro b hb'
      simp only [writePair,Function.update_of_ne (Ne.symm (hb' 0)),
        Function.update_of_ne (Ne.symm (hb' 1))]
  simpa only [hf] using he

theorem sampling_single_frame (S : Store) (bank : Bank) (bits : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (drainCode bank) S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack bits)=
      Function.update S bank bits := by
  have hinj : Function.Injective (drainCode bank) := fun _ _ _ => Subsingleton.elim _ _
  apply setup_frame_eq _ hinj
  · intro k
    simp [drainCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack]
  · intro b hb
    have hne : b≠bank := Ne.symm (hb 0)
    simp only [Function.update_of_ne hne]

def samplingNormalizationCost (bits : Bits) : ℕ :=
  ((bits.length*(2*bits.length+5)+3)+20*(1+bits.length)^2)+
    ((Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue bits).bits.length*
      (2*(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue bits).bits.length+5)+3)

theorem sampling_normalization_cost (bits : Bits) :
    samplingNormalizationCost bits≤100*(1+bits.length)^2 := by
  have hlen := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize.canonical_length bits
  have hmul := Nat.mul_le_mul hlen (show
    2*(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue bits).bits.length+5≤2*bits.length+5 by omega)
  dsimp only [samplingNormalizationCost]
  nlinarith only [hmul,Nat.zero_le bits.length,Nat.zero_le (bits.length^2)]

/-- These are the three actual normalize states of the frozen controller:
reverse, trim with BinaryNormalize.program, then restore. No host binary
decoder is invoked by the running machine. -/
theorem sampling_normalize (job : NormalizeJob) (v : Local) (S : Store) (bits : Bits)
    (hb : S (normalizeBank job)=bits) (ht : S .trim=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.normalizeReverse job 0) v S)
      (sourceConfig (afterNormalize job) (putIO v none)
        (Function.update S (normalizeBank job)
          (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue bits).bits)) (100*(1+bits.length)^2) := by
  have hne : normalizeBank job≠Bank.trim := by cases job <;> decide
  have hinj := setup_pair_injective (normalizeBank job) .trim hne
  let S₁ := writePair S (normalizeBank job) .trim [] bits.reverse
  have h₁ := sampling_transfer (pair (normalizeBank job) .trim) hinj
    (Label.normalizeReverse job) (.normalizeTrim job 0) (fun _ => rfl) v S bits []
    (by intro k; fin_cases k <;> assumption)
  have h₁' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.normalizeReverse job 0) v S)
      (sourceConfig (.normalizeTrim job 0) (putIO v none) S₁)
      (bits.length*(2*bits.length+5)+3) := by
    simpa only [pair,List.append_nil,List.length_nil,Nat.add_zero,Matrix.cons_val,S₁] using h₁
  obtain ⟨ticks,w,hr,hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize.complete bits.reverse (getIO (putIO v none))
  have hread : ∀ k,S₁ (drainCode .trim k)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack bits.reverse k := by
    intro k
    simp [S₁,writePair,drainCode,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack]
  have htrim_inj : Function.Injective (drainCode Bank.trim) :=
    fun _ _ _ => Subsingleton.elim _ _
  have h₂ := setup_framed_call (drainCode .trim) htrim_inj
    (Label.normalizeTrim job) (.normalizeRestore job 0) getIO putIO
    setup_get_put_io setup_put_put_io setup_put_get_io
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryNormalize.program (fun _ => rfl) 0 (putIO v none) S₁
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack bits.reverse)
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue bits).bits.reverse)
    w ticks (20*(1+bits.length)^2) hread
    (by simpa only [List.reverse_reverse] using hr)
    (by simpa only [List.length_reverse] using hc)
  let S₂ := Function.update S₁ .trim
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue bits).bits.reverse
  have h₂' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.normalizeTrim job 0) (putIO v none) S₁)
      (sourceConfig (.normalizeRestore job 0) (putIO v w) S₂)
      (20*(1+bits.length)^2) := by
    rw [sampling_single_frame] at h₂
    simpa only [setup_put_put_io] using h₂
  have hinj' := setup_pair_injective Bank.trim (normalizeBank job) (Ne.symm hne)
  have h₃ := sampling_transfer (pair .trim (normalizeBank job)) hinj'
    (Label.normalizeRestore job) (afterNormalize job) (fun _ => rfl)
    (putIO v w) S₂ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue bits).bits.reverse []
    (by intro k; fin_cases k <;> simp [S₂,S₁,writePair,pair,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair,hne])
  have hf : writePair S₂ .trim (normalizeBank job) []
      ((Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue bits).bits.reverse.reverse++[])=
      Function.update S (normalizeBank job) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue bits).bits := by
    funext b
    by_cases hbank : b=normalizeBank job
    · subst b
      simp [writePair]
    · by_cases htrim : b=Bank.trim
      · subst b
        simp [writePair,S₂,S₁,Ne.symm hne,ht]
      · simp [writePair,S₂,S₁,hbank,htrim]
  have h₃' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.normalizeRestore job 0) (putIO v w) S₂)
      (sourceConfig (afterNormalize job) (putIO v none)
        (Function.update S (normalizeBank job) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue bits).bits))
      ((Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue bits).bits.length*
        (2*(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue bits).bits.length+5)+3) := by
    change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource
      (sourceConfig (.normalizeRestore job 0) (putIO v w) S₂)
      (sourceConfig (afterNormalize job) (putIO (putIO v w) none)
        (writePair S₂ .trim (normalizeBank job) []
          ((Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue bits).bits.reverse.reverse++[])))
      ((Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue bits).bits.reverse.length*
        (2*((Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue bits).bits.reverse.length+[].length)+5)+3) at h₃
    rw [hf] at h₃
    simpa only [setup_put_put_io,List.length_reverse,List.length_nil,Nat.add_zero] using h₃
  exact ((h₁'.trans h₂').trans h₃').mono (sampling_normalization_cost bits)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController
