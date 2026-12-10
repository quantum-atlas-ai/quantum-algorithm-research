module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.ExecutionTape
public import Qatlib.Concepts.UnbiasedBases.ThreeBasis.MiddleWindowFixedWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

The clock instructions on the detector tape lower to bounded-width
fixed-primitive words. The segment contract applies to the matrices of
the emitted words and to the auxiliary-wire leakage.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.ClockNative

open InverseFourier
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.FixedGateSynthesis
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.MiddleWindowFixedWord

/-- Use checked physical wire addresses and the negative Fourier phase. -/
def localize (b : ℕ) : Gate → Option (LocalQFTGate b)
  | .hadamard i => if hi : i < b then some (.h ⟨i,hi⟩) else none
  | .controlledPhase i j d =>
    if hi : i < b then
      if hj : j < b then some (.cp ⟨i,hi⟩ ⟨j,hj⟩ d true) else none
    else none

theorem read_bijective (b : ℕ) : Function.Bijective
    (fun r : Bits b => (fun i : Fin b => readBit b r i) : Bits b → Reg b) := by
  induction b with
  | zero =>
    constructor
    · intro x y _
      exact Subsingleton.elim x y
    · intro f
      exact ⟨(), funext fun i => Fin.elim0 i⟩
  | succ b ih =>
    constructor
    · rintro ⟨p,r⟩ ⟨q,s⟩ h
      have h₀ : p = q := congrFun h 0
      have ht : r = s := ih.1 (funext fun i => congrFun h i.succ)
      exact Prod.ext h₀ ht
    · intro f
      obtain ⟨r,hr⟩ := ih.2 (fun i => f i.succ)
      refine ⟨(f 0,r), ?_⟩
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · exact congrFun hr j

/-- Interpret the same physical clock wire order as the fixed-gate library. -/
noncomputable def register (b : ℕ) : Bits b ≃ Reg b :=
  Equiv.ofBijective (fun r i => readBit b r i.val) (read_bijective b)

private theorem read_set (b : ℕ) (r : Bits b) (i j : ℕ) (c : Bool) (hi : i < b) (hj : j < b) :
    readBit b (setBit b r i c) j = if j = i then c else readBit b r j := by
  induction b generalizing i j with
  | zero => omega
  | succ b ih =>
    cases i <;> cases j <;> simp [setBit, readBit]
    exact ih r.2 _ _ (by omega) (by omega)

private theorem register_update (b : ℕ) (r : Bits b) (i : Fin b) (c : Bool) :
    register b (setBit b r i.val c) = Function.update (register b r) i c := by
  funext j
  change readBit b (setBit b r i.val c) j.val = Function.update (register b r) i c j
  rw [read_set b r i.val j.val c i.isLt j.isLt, Function.update_apply]
  by_cases h : j = i
  · subst j
    simp
  · have hv : j.val ≠ i.val := fun hh => h (Fin.ext hh)
    rw [ite_eq_right h, ite_eq_right hv]
    rfl

private theorem local_hadamard {b : ℕ} (i : Fin b) (f : Bits b → ℂ) (r : Bits b) :
    Matrix.mulVec (localGateMatrix (.h i)) (fun w => f ((register b).symm w)) (register b r) =
      (Gate.hadamard i.val).apply f r := by
  classical
  let r₀ := register b r
  let u := Function.update r₀ i false
  let v := Function.update r₀ i true
  have huv : u ≠ v := by
    intro h
    have hh := congrFun h i
    simp [u,v] at hh
  have hset : (Finset.univ.filter (fun t : Reg b => ∀ j, j ≠ i → r₀ j = t j)) = {u,v} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h
      cases ht : t i
      · left
        funext j
        by_cases hj : j = i
        · subst j; simp [u, ht]
        · simp [u, hj, h j hj]
      · right
        funext j
        by_cases hj : j = i
        · subst j; simp [v, ht]
        · simp [v, hj, h j hj]
    · rintro (rfl | rfl) j hj <;> simp [u,v,hj]
  change (∑ t, localGateMatrix (.h i) r₀ t * f ((register b).symm t)) = _
  simp only [localGateMatrix_h, ite_mul, zero_mul]
  rw [← Finset.sum_filter, hset, Finset.sum_pair huv]
  have hu : u = register b (setBit b r i.val false) := (register_update b r i false).symm
  have hv : v = register b (setBit b r i.val true) := (register_update b r i true).symm
  have huf : u i = false := by simp [u]
  have hvf : v i = true := by simp [v]
  rw [huf, hvf, hu, hv, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  change Hadamard (readBit b r i.val) false * f (setBit b r i.val false) +
    Hadamard (readBit b r i.val) true * f (setBit b r i.val true) = _
  unfold Gate.apply
  cases h : readBit b r i.val <;>
    simp only [h, Device.sign, Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul,
      hadamard_ff, hadamard_ft, hadamard_tf, hadamard_tt, one_div, Complex.ofReal_inv] <;> ring

/-- The matrix request at each emitted address is the ideal clock
    instruction, on every state of the original clock register. -/
theorem localize_apply {b : ℕ} {g : Gate} {G : LocalQFTGate b}
    (h : localize b g = some G) (f : Bits b → ℂ) (r : Bits b) :
    Matrix.mulVec (localGateMatrix G) (fun w => f ((register b).symm w)) (register b r) =
      g.apply f r := by
  cases g with
  | hadamard i =>
    simp only [localize] at h
    split at h
    · cases h
      exact local_hadamard _ f r
    · contradiction
  | controlledPhase i j d =>
    simp only [localize] at h
    split at h
    · split at h
      · cases h
        rw [localGateMatrix, Matrix.mulVec_diagonal, Equiv.symm_apply_apply]
        change (if readBit b r i && readBit b r j then
          Complex.exp (dyadicPhaseAngle d true * Complex.I) else 1) * f r = _
        cases h₀ : readBit b r i <;> cases h₁ : readBit b r j <;>
          simp [h₀, h₁, Gate.apply, bit, phasor_zero]
        left
        simp only [dyadicPhaseAngle, PhaseEstimation.phasor]
        congr 1
        push_cast
        ring
      · contradiction
    · contradiction

def clockGate (b : ℕ) : ExecutionTape.Step → Option (LocalQFTGate b)
  | .clock g => localize b g
  | _ => none

def clockCodes (b : ℕ) : List (LocalQFTGate b) :=
  (ExecutionTape.program b).filterMap (clockGate b)

/-- Every segment is an emitted word over the same fixed basic gates. -/
def segments (S : ScalarPhaseSynthesizer) (b k : ℕ) : List SynthAnswer :=
  (clockCodes b).map (fun g => nextSegment (transportSynth S) b g k)

private theorem step_localized (b : ℕ) (g : Gate) (h : (localize b g).isSome) :
    (localize (b+1) g.shift).isSome := by
  cases g <;> simp only [Gate.shift, localize] at *
  · split at h <;> simp_all
  · split at h <;> simp_all

private theorem preparation_localized (b : ℕ) (g : Gate) (h : g ∈ FourierOutcome.preparation b) :
    (localize b g).isSome := by
  induction b generalizing g with
  | zero => simp [FourierOutcome.preparation] at h
  | succ b ih =>
    simp only [FourierOutcome.preparation, List.mem_append, List.mem_map, List.mem_singleton] at h
    rcases h with ⟨g,h,rfl⟩ | rfl
    · exact step_localized b g (ih _ h)
    · simp [localize]

private theorem tape_localized (b : ℕ) (g : Gate) (h : g ∈ tape b) :
    (localize b g).isSome := by
  induction b generalizing g with
  | zero => simp [tape] at h
  | succ b ih =>
    simp only [tape, phaseTape, List.mem_append, List.mem_map,
      List.mem_singleton, List.mem_range] at h
    rcases h with (⟨g,h,rfl⟩ | ⟨i,hi,rfl⟩) | rfl
    · exact step_localized b g (ih _ h)
    · simp [localize, hi]
    · simp [localize]

private theorem preparation_length (b : ℕ) : (FourierOutcome.preparation b).length = b := by
  induction b with
  | zero => rfl
  | succ b ih => simp [FourierOutcome.preparation, ih]

theorem clockCodes_eq (b : ℕ) :
    clockCodes b = (FourierOutcome.preparation b ++ tape b).filterMap (localize b) := by
  have hclock (p : List Gate) :
      ((p.map ClockCircuit.Instruction.clock).flatMap ExecutionTape.lower).filterMap (clockGate b) =
        p.filterMap (localize b) := by
    induction p with
    | nil => rfl
    | cons g p ih =>
      change ((ExecutionTape.Step.clock g) :: ((p.map ClockCircuit.Instruction.clock).flatMap
        ExecutionTape.lower)).filterMap (clockGate b) = _
      cases h : localize b g <;> simp [clockGate, h, ih]
  have hwalk (wires : List ℕ) :
      ((wires.map ClockCircuit.Instruction.reflection).flatMap ExecutionTape.lower).filterMap
        (clockGate b) = [] := by
    induction wires with
    | nil => rfl
    | cons i l ih => simpa [ExecutionTape.lower, clockGate] using ih
  simp [clockCodes, ExecutionTape.program, ClockCircuit.program, hclock, hwalk]

/-- Address validation retains exactly the clock preparation and inverse
    Fourier gates present in the actual execution schedule. -/
theorem clockCodes_length (b : ℕ) : 2*(clockCodes b).length = b*(b+3) := by
  have hl (l : List Gate) (h : ∀ g ∈ l, (localize b g).isSome) :
      (l.filterMap (localize b)).length = l.length := by
    induction l with
    | nil => rfl
    | cons g l ih =>
      have hg := h g (by simp)
      cases he : localize b g with
      | none => simp [he] at hg
      | some x =>
        simp [he, ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
  rw [clockCodes_eq, hl]
  · simp only [List.length_append, preparation_length]
    calc 2 * (b + (tape b).length) = 2*b + 2*(tape b).length := by ring
      _ = b*(b+3) := by rw [tape_length]; ring
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact preparation_localized b g h
    · exact tape_localized b g h

private theorem segment_length (S : ScalarPhaseSynthesizer) (C : ℕ)
    (hC : ∀ neg e k, 4 ≤ e → 1 ≤ k → (S.emit neg e k).length ≤ C*(e+k)^4)
    (b k : ℕ) (hk : 1 ≤ k) (g : LocalQFTGate b) :
    (nextSegment (transportSynth S) b g k).word.length ≤ 22+C*(2*(k+1))^4 := by
  cases g with
  | h i =>
    change 1 ≤ _
    omega
  | swap i j =>
    change 1 ≤ _
    omega
  | cp i j e neg =>
    by_cases he : 4 ≤ e
    · rw [nextSegment_cp_ge4 _ _ _ _ _ _ he]
      change (transportEmit S b i j e neg k).length ≤ _
      by_cases hf : k+2 ≤ e
      · simp [transportEmit_far S i j e neg k hf]
      · rw [transportEmit_middle S i j e neg k hf, andConjugate_length]
        have hcompute := andWord_length i j
        have hphase := (hC neg e k he hk).trans (Nat.mul_le_mul_left C
          (Nat.pow_le_pow_left (by omega : e+k ≤ 2*(k+1)) 4))
        omega
    · rw [nextSegment_cp_lt4 _ _ _ _ _ _ he]
      simp [effectiveEmit, show e ≤ 3 by omega]
      change 1 ≤ _
      omega

/-- One choice of synthesizer and one length constant work for every
    clock in the defect family, with at most one ancilla per segment.
    The gate bound is on the emitted words themselves. -/
theorem uniform_clock_synthesis :
    ∃ (S : ScalarPhaseSynthesizer) (C : ℕ), ∀ (b k : ℕ), 1 ≤ k →
      (∀ g ∈ clockCodes b, Accepts b g k (nextSegment (transportSynth S) b g k) ∧
        (nextSegment (transportSynth S) b g k).width ≤ b+1) ∧
      2*((segments S b k).map (fun a => a.word.length)).sum ≤ b*(b+3)*(22+C*(2*(k+1))^4) := by
  obtain ⟨S,C,hC⟩ := sk_scalar_synthesizer_exists
  refine ⟨S,C,fun b k hk => ⟨fun g _ => ⟨
    transported_segment_accepted_of_positive_precision S b g k hk,
    transported_segment_extra_wires_le_one S b g k⟩, ?_⟩⟩
  let M := 22+C*(2*(k+1))^4
  have h (l : List (LocalQFTGate b)) :
      (l.map (fun g => (nextSegment (transportSynth S) b g k).word.length)).sum ≤ l.length*M := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
      exact add_le_add (segment_length S C hC b k hk i) ih |>.trans_eq (Nat.add_comm _ _)
  have hh := Nat.mul_le_mul_left 2 (h (clockCodes b))
  rw [← Nat.mul_assoc, clockCodes_length] at hh
  simpa [segments, List.map_map, Function.comp_def, M] using hh

/-- Public precision with room in the detector's total error budget. -/
def precision (b : ℕ) : ℕ := 2*b+8

/-- The sum of the individual clock segment error budgets is at most
    one part in 128, uniformly in the clock width. -/
theorem clock_error_budget (b : ℕ) :
    ((clockCodes b).length : ℝ) * tolerance (precision b) ≤ 1/128 := by
  have hb : b ≤ 2^b := by
    induction b with
    | zero => decide
    | succ b ih =>
      have hh : 1 ≤ (2 : ℕ)^b := Nat.one_le_pow' b 1
      rw [pow_succ]
      omega
  have hu : 1 ≤ (2 : ℕ)^b := Nat.one_le_pow' b 1
  have hbb : b+3 ≤ 4*2^b := by omega
  have hprod := Nat.mul_le_mul hb hbb
  have he : 2*(clockCodes b).length ≤ 4*2^(2*b) := by
    rw [clockCodes_length, mul_comm 2 b, pow_mul, pow_two]
    nlinarith only [hprod]
  have hle : ((clockCodes b).length : ℝ) ≤ 2 * (2 : ℝ) ^ (2*b) := by
    have hh : (clockCodes b).length ≤ 2*2^(2*b) := by omega
    exact_mod_cast hh
  calc
    _ ≤ (2 * (2 : ℝ)^(2*b))*tolerance (precision b) :=
      mul_le_mul_of_nonneg_right hle (by unfold tolerance; positivity)
    _ = 1/128 := by
      rw [precision, tolerance, pow_add, inv_pow]
      field_simp
      norm_num

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.ClockNative
