module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochDiffusion

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Coherent tape execution and the measured material label
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped BigOperators

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

open Qatlib.Foundations.PureStateMath

/-- The tensor Hadamard squares to the identity. -/
private theorem hadamard_square (m : ℕ) : HadamardN m * HadamardN m = 1 := by
  have h := hadamardN_unitary m
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at h
  have hs : (HadamardN m)ᴴ = HadamardN m := by
    ext x y
    simp only [Matrix.conjTranspose_apply, RCLike.star_def, hadamardN_conj]
    rw [hadamardN_apply, hadamardN_apply]
    simp only [Bool.and_comm]
  simpa only [hs] using h

/-- The all-zero row of the tensor Hadamard has constant normalized entries. -/
private theorem hadamard_zero (m : ℕ) (x : Reg m) :
    HadamardN m (ZeroStr m) x = (Real.sqrt ((2^m : ℕ) : ℝ) : ℂ)⁻¹ := by
  have hs : Real.sqrt ((2 : ℝ)^m) = (Real.sqrt 2)^m := by
    clear x
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  rw [hadamardN_apply_zero_left, Nat.cast_pow, Nat.cast_ofNat, hs, Complex.ofReal_pow, inv_pow]

/-- The all-zero sign flip subtracts twice the zero-address projection. -/
private theorem reflection_as_sub {m : ℕ} (f : Reg m → ℂ) :
    (fun a => wireSign (decide (a = ZeroStr m)) * f a) =
      f - ((2 : ℂ) * f (ZeroStr m)) • Qatlib.Foundations.PureStateMath.Ket (ZeroStr m) := by
  funext a
  by_cases h : a = ZeroStr m <;> simp [h, wireSign, Qatlib.Foundations.PureStateMath.Ket]
  ring

/-- Uniform amplitudes and reflection agree with the sign convention of the
actual emitted zero-phase gate. Each block implements minus the usual Grover
step, a global phase which does not change any outcome probability. -/
@[expose] public noncomputable def executedGrover {m : ℕ} (label : Option (Fin (2^m)))
    (f : Reg m → ℂ) : Reg m → ℂ :=
  let g := fun a => wireSign (decide (label = some (rawAddress m a))) * f a
  fun x => g x - 2 * ((2^m : ℕ) : ℂ)⁻¹ * ∑ a, g a

/-- The real gate list performs marking followed by diffusion, with the word
and scratch fully restored after every block. -/
public theorem groverIR_execute {m : ℕ} (label : Option (Fin (2^m))) (f : Reg m → ℂ) :
    coherentRun label (groverIR m) (cleanLift f) = cleanLift (executedGrover label f) := by
  unfold groverIR
  rw [coherentRun_append, coherentRun_append, coherentRun_append, markIR_execute,
    uniformIR_clean, zeroPhaseIR_execute, uniformIR_clean]
  congr 1
  let g := fun a => wireSign (decide (label = some (rawAddress m a))) * f a
  rw [reflection_as_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    hadamard_square, Matrix.one_mulVec]
  have hm := applyGate_hadamardN_ket_zero m
  change (HadamardN m).mulVec (Qatlib.Foundations.PureStateMath.Ket (ZeroStr m)) = Uniform (Reg m) at hm
  rw [hm]
  have hmass : (((Real.sqrt ((2^m : ℕ) : ℝ) : ℂ)⁻¹)^2) = (((2^m : ℕ) : ℂ)⁻¹) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  funext i
  simp only [Uniform, card_reg, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, executedGrover]
  congr 1
  change 2 * ((HadamardN m).mulVec g (ZeroStr m)) * _ = _
  simp only [Matrix.mulVec, dotProduct, hadamard_zero, ← Finset.mul_sum]
  rw [← hmass]
  ring

/-- The emitted repeated blocks execute the corresponding iterated map. -/
public theorem repeatedGroverIR_execute {m : ℕ} (label : Option (Fin (2^m))) (r : ℕ)
    (f : Reg m → ℂ) :
    coherentRun label ((List.replicate r (groverIR m)).flatten) (cleanLift f) =
      cleanLift ((executedGrover label)^[r] f) := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ, List.flatten_cons, coherentRun_append, groverIR_execute, ih,
      Function.iterate_succ_apply]

/-- The tape scheduler stops its coherent interpreter at the first address
measurement and exposes exactly the remaining classical instructions. -/
@[expose] public def splitMeasurement (tape : List SearchInstruction) :
    List SearchInstruction × List SearchInstruction :=
  match tape with
  | [] => ([], [])
  | .measureAddress :: rest => ([], rest)
  | op :: rest => let (before, suffix) := splitMeasurement rest; (op :: before, suffix)

/-- A prefix with no measurement executes in full before the scheduler stops. -/
private theorem split_no_measure (before suffix : List SearchInstruction)
    (h : .measureAddress ∉ before) :
    splitMeasurement (before ++ .measureAddress :: suffix) = (before, suffix) := by
  induction before with
  | nil => rfl
  | cons op before ih =>
    have hne : op ≠ .measureAddress := fun he => h (he ▸ List.mem_cons_self)
    have htail : .measureAddress ∉ before := fun hp => h (List.mem_cons_of_mem _ hp)
    cases op <;> simp_all [splitMeasurement, List.cons_append]

/-- The emitted program has one coherent prefix followed by measurement and verification. -/
private theorem circuit_measurement_split (m : ℕ) :
    splitMeasurement (blochSearchIR m) =
      (uniformIR m ++ (List.replicate (searchRounds (2^m)) (groverIR m)).flatten,
        [.rawXor, .acceptWordBit 13]) := by
  unfold blochSearchIR
  apply split_no_measure
  simp [uniformIR, groverIR, zeroPhaseIR]

/-- Interpret the instructions after measurement on the classical address
and the measured branch's word. The accepting instruction looks at the bit
in the word loaded by the tape. -/
@[expose] public noncomputable def measuredRun {m : ℕ} (label : Option (Fin (2^m)))
    (address : Reg m) : List SearchInstruction → ℕ → Option (Fin (2^m))
  | [], _ => none
  | .rawXor :: rest, word =>
    measuredRun label address rest (word ^^^ materialWord label (representativePoint (rawAddress m address)))
  | .acceptWordBit i :: _, word => if word.testBit i then some (rawAddress m address) else none
  | _ :: rest, word => measuredRun label address rest word

/-- The tape's returned label when a given address is measured. -/
@[expose] public noncomputable def returnedLabel {m : ℕ} (label : Option (Fin (2^m))) (address : Reg m) :
    Option (Fin (2^m)) :=
  measuredRun label address (splitMeasurement (blochSearchIR m)).2 0

/-- The output of the final physical read is a mark only when the measured
address really contains the distinguishing bit. -/
public theorem returnedLabel_eq {m : ℕ} (label : Option (Fin (2^m))) (address : Reg m) :
    returnedLabel label address =
      if label = some (rawAddress m address) then some (rawAddress m address) else none := by
  simp only [returnedLabel, circuit_measurement_split, measuredRun, materialWord_representative]
  rw [← readRepresentative, (readRepresentative_mark label _).2]
  split <;> simp_all

/-- Amplitude in the clean branch at the tape's measurement boundary. -/
@[expose] public noncomputable def measuredAmplitude {m : ℕ} (label : Option (Fin (2^m)))
    (a : Reg m) : ℂ :=
  coherentRun label (splitMeasurement (blochSearchIR m)).1 (cleanLift (Qatlib.Foundations.PureStateMath.Ket (ZeroStr m)))
    (a, 0, fun _ => false)

/-- The tape prepares the uniform state and executes exactly its declared
number of sign-adjusted Grover blocks before any measurement. -/
public theorem measuredAmplitude_iterate {m : ℕ} (label : Option (Fin (2^m))) :
    measuredAmplitude label = (executedGrover label)^[searchRounds (2^m)] (Uniform (Reg m)) := by
  funext a
  unfold measuredAmplitude
  rw [circuit_measurement_split, coherentRun_append, uniformIR_clean, repeatedGroverIR_execute]
  have h := applyGate_hadamardN_ket_zero m
  change (HadamardN m).mulVec (Qatlib.Foundations.PureStateMath.Ket (ZeroStr m)) = Uniform (Reg m) at h
  rw [h]
  simp [cleanLift]

/-- The Born probability of any returned-label predicate, after executing
the full emitted tape on the unknown material. -/
@[expose] public noncomputable def returnedProbability {m : ℕ} (label : Option (Fin (2^m)))
    (accept : Option (Fin (2^m)) → Prop) : ℝ := by
  classical
  exact ∑ a : Reg m, if accept (returnedLabel label a) then ‖measuredAmplitude label a‖^2 else 0

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
