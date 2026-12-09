module

public import QuantumAlgorithmResearch.SumQLSMinimumEnergyLift.SumQLSClassicalStack

/-!

# Uniform bounded-error decision from the executable lift compiler

The controller has fixed preprocessing, gate-word assembly, and measurement
postprocessing. Native gate interpretation is separate from the classical
execution and only the measured data register is given to the verifier.

Classical preparation and measurement processing share the counted transition
semantics of the packet and codec programs. The budget holds for every physical
measurement trace, and the quantum acceptance probability uses the identical
measurement predicate.
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

open scoped BigOperators
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace SumQLSSat.Encoded

/-- A normalized 3-CNF bit string is in the language exactly when it parses and
its decoded formula is satisfiable. Malformed strings are outside the language. -/
def Encoded3SAT : List Bool → Prop := fun xs =>
  ∃ p, parse3CNF xs = some p ∧ ∃ s, Satisfies p.formula s

/-- The verifier reads only the supported variables of each clause. -/
def verifyBits {n m : Nat} (F : Formula n m) (s : Assignment n) : Bool :=
  (List.finRange m).all fun j =>
    !((F j).support.sort.attach.all fun i =>
      s i.val == (F j).badBit ⟨i.val, (Finset.mem_sort _).mp i.property⟩)

/-- The machine's Boolean acceptance test is the same event as the SAT readout proof. -/
theorem verifyBits_correct {n m : Nat} (F : Formula n m) (s : Assignment n) :
    verifyBits F s = true ↔ Satisfies F s := by
  have hc (j : Fin m) :
      ((F j).support.sort.attach.all fun i =>
        s i.val == (F j).badBit ⟨i.val, (Finset.mem_sort _).mp i.property⟩) = true ↔
        (F j).bad s := by
    rw [List.all_eq_true]
    constructor
    · intro h i
      exact beq_iff_eq.mp (h ⟨i.val, (Finset.mem_sort _).mpr i.property⟩ (by simp))
    · intro h i _
      exact beq_iff_eq.mpr (h ⟨i.val, (Finset.mem_sort _).mp i.property⟩)
  unfold verifyBits Satisfies
  rw [List.all_eq_true]
  constructor
  · intro h j
    have hj := h j (by simp)
    rwa [Bool.not_eq_true', ← Bool.not_eq_true, hc j] at hj
  · intro h j _
    rw [Bool.not_eq_true', ← Bool.not_eq_true, hc j]
    exact h j

/-- Read the physical suffix of a measured register. The caller knows the label and
workspace widths and performs no arithmetic on amplitudes. -/
def verifyMeasured {n m : Nat} (F : Formula n m) (prefixWidth : Nat)
    (bits : List Bool) : Bool :=
  (bits.length == prefixWidth + n) &&
    verifyBits F (fun i => bits[prefixWidth + i.val]?.getD false)

/-- The measured suffix of the full physical register is exactly the assignment used
in the Boolean verification and in the marginal Born law. -/
theorem verifyMeasured_full {n l a : Nat} (F : Formula n (2 ^ l))
    (j : Fin (2 ^ l)) (s : Assignment n) (w : Assignment a) :
    verifyMeasured F (l + a) (List.ofFn (fullRegister l n a ((j, s), w))) = verifyBits F s := by
  have hv (i : Fin n) :
      (List.ofFn (fullRegister l n a ((j, s), w)))[l + a + i.val]?.getD false = s i := by
    have hi : l + a + i.val < (List.ofFn (fullRegister l n a ((j, s), w))).length := by
      simp only [List.length_ofFn]
      have := i.isLt
      omega
    rw [List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]
    change fullRegister l n a ((j, s), w) (Fin.natAdd (l + a) i) = s i
    simp [fullRegister, packedRegister, Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow]
  unfold verifyMeasured
  simp only [List.length_ofFn, BEq.rfl, Bool.true_and]
  exact congrArg (verifyBits F) (funext hv)

/-- A decision can return immediately, run a single native circuit with first-wire readout,
or run five fresh copies of a native circuit with the Boolean clause verifier. -/
inductive Decision
  | terminal (accept : Bool)
  | direct (w : Nat) (word : List FiniteGateCode)
  | checked (n l a : Nat) (check : Formula n (2 ^ l)) (word : List FiniteGateCode)

/-- Each native execution starts on a fresh all-zero register. -/
def Decision.shots : Decision → List (Nat × List FiniteGateCode)
  | .terminal _ => []
  | .direct w gs => [(w + 1, gs)]
  | .checked n l a _ gs => List.replicate 5 (l + a + n, gs)

/-- Each shot executes exactly the list of finite native instructions in the decision. -/
noncomputable def Decision.gates (d : Decision) : Nat :=
  (d.shots.map fun (w, gs) => GateCount (finiteCodeCircuit w gs)).sum

/-- Every addressed instruction must be legal on its actual shot register. -/
def Decision.Legal (d : Decision) : Prop :=
  ∀ shot ∈ d.shots, finiteWordLegal shot.1 shot.2 = true

/-- Born probability of the five independent trials with the executable classical check. -/
noncomputable def checkedProbability {n l a : Nat} (F : Formula n (2 ^ l))
    (gs : List FiniteGateCode) : ℝ :=
  let p := basisLaw (reducedDensity (l := l) (n := n) (a := a) (circuitState _ gs))
  ∑ samples : Fin 5 → Fin (2 ^ l) × Assignment n,
    if ∃ i, verifyBits F (samples i).2 = true then ∏ i, p (samples i) else 0

/-- The wrapper's actual five-shot circuit and Boolean check give the native probability. -/
theorem checkedProbability_native {n l a : Nat} (F : Formula n (2 ^ l))
    (gs : List FiniteGateCode) :
    checkedProbability (a := a) F (gs ++ squareRootDecoderWord (l + a) n) =
      nativeSATProbability (a := a) F gs := by
  simp only [checkedProbability, verifyBits_correct, nativeSATProbability, acceptFive]

/-- Actual acceptance of the decision's circuit and classical measurement rule. -/
noncomputable def Decision.probability : Decision → ℝ
  | .terminal b => if b then 1 else 0
  | .direct w gs =>
    ∑ s : Assignment (w + 1),
      if s 0 then Complex.normSq (circuitState _ gs s) else 0
  | .checked _ _ a F gs => checkedProbability (a := a) F gs


/-- Fixed controller programs. Both modes link a bit-stack machine to metered
classical code and the same native gate interpreter. -/
inductive Controller
  | native (program : BitStack.Machine) (clock : Clock)
  | lift (program : BitStack.Machine) (clock : Clock)

/-- The classical interpreter retains raw rows for sequential verification. -/
inductive Schedule
  | terminal (accept : Bool)
  | direct (w : Nat) (word : List FiniteGateCode)
  | checkedRows (p : Classical.InputRows) (positive : 0 < p.clauses.length)
      (l a : Nat) (word : List FiniteGateCode)

/-- Build a schedule using only the parsed rows, register sizes, and gate word.
The input-size bound is used in the budget proof. -/
def Schedule.checked {s : Nat} (p : Classical.Input s) (positive : 0 < p.parsed.clauses.length)
    (l a : Nat) (word : List FiniteGateCode) : Schedule :=
  .checkedRows p.toInputRows positive l a word

/-- View a schedule in the circuit semantics of the native readout theorem. -/
def Schedule.decision : Schedule → Decision
  | .terminal b => .terminal b
  | .direct w gs => .direct w gs
  | .checkedRows p hm l a gs => .checked p.n l a (padFormula (fun j => p.clauses[j]) hm l) gs

/-- Physical width shared by all shots of one schedule. -/
def Schedule.width : Schedule → Nat
  | .terminal _ => 0
  | .direct w _ => w + 1
  | .checkedRows p _ l a _ => l + a + p.n


open SumQLSSat.Classical in
/-- Emit the physical requests. Five copies of the request share the same word
pointer, and each request calls for a fresh register. -/
def Schedule.requests : Schedule → Classical.Eval (List (Nat × List FiniteGateCode))
  | .terminal _ => op []
  | .direct w gs => op [(w + 1, gs)]
  | .checkedRows p _ l a gs => do
    let prefixWidth ← add l a
    let width ← add prefixWidth p.n
    let shot ← op (width, gs)
    op [shot, shot, shot, shot, shot]

/-- The metered requests are the native shots in the circuit semantics. -/
@[simp] theorem Schedule.requests_value (r : Schedule) :
    r.requests.value = r.decision.shots := by
  cases r <;> simp [Schedule.requests, Schedule.decision, Decision.shots]

/-- The request program pays for the register counter and constructing the five requests. -/
@[simp] theorem requests_checked_steps {s : Nat} (p : Classical.Input s) (l a : Nat)
    (hm : 0 < p.parsed.clauses.length) (gs : List FiniteGateCode) :
    (Schedule.checked p hm l a gs).requests.steps = a + p.n + 4 := by
  simp [Schedule.checked, Schedule.requests]
  omega

/-- Each supplied sample fits the physical width and the schedule has at most five shots. -/
def Schedule.Fits (r : Schedule) (samples : List (List Bool)) : Prop :=
  samples.length ≤ 5 ∧ ∀ bs ∈ samples, bs.length ≤ r.width

open SumQLSSat.Classical in
/-- Check one sample with the counted sequential verifier. -/
def observed (p : Classical.InputRows) (l a : Nat) (bs : List Bool) :
    Classical.Eval Bool := do
  let offset ← add l a
  verifyRows p offset bs

/-- Each counted check agrees on the same physical measurement, including ill-sized samples. -/
theorem observed_spec {s : Nat} (p : Classical.Input s) (l a : Nat)
    (hm : 0 < p.parsed.clauses.length) (hp : p.parsed.clauses.length ≤ 2 ^ l)
    (bs : List Bool) :
    (observed p.toInputRows l a bs).value = verifyMeasured (padFormula p.parsed.formula hm l) (l + a) bs := by
  apply Bool.eq_iff_iff.mpr
  simp only [observed, Classical.value_bind, Classical.add_value]
  change (Classical.verify p (l + a) bs).value = true ↔ _ = true
  simp only [Classical.verify_value,
    verifyMeasured, Bool.and_eq_true, beq_iff_eq, verifyBits_correct, padFormula_satisfies _ hm hp]
  rfl

open SumQLSSat.Classical in
/-- Process every shot even when an early shot is accepted. -/
def checkSamples (f : List Bool → Classical.Eval Bool) : List (List Bool) → Classical.Eval Bool
  | [] => op false
  | bs :: rest => do
    let _ ← op ()
    let b ← f bs
    let tail ← checkSamples f rest
    op (b || tail)

/-- Accept if any of the observations succeeds. -/
@[simp] theorem checkSamples_value (f : List Bool → Classical.Eval Bool) (ss : List (List Bool)) :
    (checkSamples f ss).value = ss.any fun bs => (f bs).value := by
  induction ss with
  | nil => rfl
  | cons bs ss ih => simp [checkSamples, ih]

/-- The postprocessor charges both traversal and the check for every supplied shot. -/
theorem checkSamples_steps (f : List Bool → Classical.Eval Bool) (ss : List (List Bool))
    (b : Nat) (h : ∀ bs ∈ ss, (f bs).steps ≤ b) :
    (checkSamples f ss).steps ≤ ss.length * (b + 2) + 1 := by
  induction ss with
  | nil => simp [checkSamples]
  | cons bs ss ih =>
    have hb := h bs (by simp)
    have hs := ih fun x hx => h x (by simp [hx])
    simp only [checkSamples, Classical.steps_bind, Classical.steps_op, List.length_cons,
      Nat.succ_mul]
    omega

open SumQLSSat.Classical in
/-- Execute the measurement part of the fixed controller. -/
def Schedule.finish : Schedule → List (List Bool) → Classical.Eval Bool
  | .terminal b, _ => op b
  | .direct _ _, [] => op false
  | .direct _ _, bs :: _ => bitAt bs 0
  | .checkedRows p _ l a _, ss => checkSamples (observed p l a) ss

/-- The five-shot acceptance event uses exactly the native clause test. -/
theorem finish_checked {s : Nat} (p : Classical.Input s) (l a : Nat)
    (hm : 0 < p.parsed.clauses.length) (hp : p.parsed.clauses.length ≤ 2 ^ l)
    (gs : List FiniteGateCode) (ss : List (List Bool)) :
    ((Schedule.checked p hm l a gs).finish ss).value =
      ss.any (verifyMeasured (padFormula p.parsed.formula hm l) (l + a)) := by
  simp [Schedule.checked, Schedule.finish, observed_spec p l a hm hp]

/-- A full native measurement supplies exactly the assignment in the marginal law. -/
theorem finish_native {s : Nat} (p : Classical.Input s) (l a : Nat)
    (hm : 0 < p.parsed.clauses.length) (hp : p.parsed.clauses.length ≤ 2 ^ l)
    (gs : List FiniteGateCode) (samples : Fin 5 → Fin (2 ^ l) × Assignment p.n)
    (work : Fin 5 → Assignment a) :
    ((Schedule.checked p hm l a gs).finish (List.ofFn fun i =>
      List.ofFn (fullRegister l p.n a (samples i, work i)))).value = true ↔
      ∃ i, Satisfies (padFormula p.parsed.formula hm l) (samples i).2 := by
  rw [finish_checked p l a hm hp, List.any_eq_true]
  have hv (i : Fin 5) :
      verifyMeasured (padFormula p.parsed.formula hm l) (l + a)
        (List.ofFn (fullRegister l p.n a (samples i, work i))) =
        verifyBits (padFormula p.parsed.formula hm l) (samples i).2 :=
    verifyMeasured_full _ (samples i).1 (samples i).2 (work i)
  constructor
  · rintro ⟨bs, hbs, hb⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hbs
    exact ⟨i, verifyBits_correct _ _ |>.mp (by rwa [hv i] at hb)⟩
  · rintro ⟨i, hi⟩
    exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, by
      rw [hv i]
      exact (verifyBits_correct _ _).mpr hi⟩

/-- Maximum postprocessor bound in the physical dimensions, for any fitting samples. -/
theorem finish_steps {s : Nat} (p : Classical.Input s) (l a : Nat)
    (hm : 0 < p.parsed.clauses.length) (gs : List FiniteGateCode) (ss : List (List Bool))
    (h : (Schedule.checked p hm l a gs).Fits ss) :
    ((Schedule.checked p hm l a gs).finish ss).steps ≤
      5 * (a + p.n + 3 * (l + a + p.n) +
        p.raw.length * (64 * (l + a + p.n + 1) + 1) + 7) + 1 := by
  obtain ⟨hcount, hwidth⟩ := h
  let b := a + p.n + 3 * (l + a + p.n) +
    p.raw.length * (64 * (l + a + p.n + 1) + 1) + 5
  have hscan := checkSamples_steps (observed p.toInputRows l a) ss b (fun bs hb => by
    have hw : bs.length ≤ l + a + p.n := hwidth bs hb
    have hv := Classical.verify_steps p (l + a) bs
    simp only [observed, Classical.steps_bind, Classical.add_steps, Classical.add_value]
    change (Classical.verifyRows p.toInputRows (l + a) bs).steps ≤ _ at hv
    dsimp only [b]
    omega)
  exact hscan.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (b + 2) hcount) 1)


/-- The full register samples for the five calls have exactly the scheduled width. -/
theorem physical_fits {s : Nat} (p : Classical.Input s) (l a : Nat)
    (hm : 0 < p.parsed.clauses.length) (gs : List FiniteGateCode)
    (samples : Fin 5 → Fin (2 ^ l) × Assignment p.n) (work : Fin 5 → Assignment a) :
    (Schedule.checked p hm l a gs).Fits
      (List.ofFn fun i => List.ofFn (fullRegister l p.n a (samples i, work i))) := by
  refine ⟨by simp, ?_⟩
  intro bs h
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
  simp [Schedule.checked, Schedule.width]

/-- Born probability of the metered hybrid schedule. The checked branch uses the
full register of each independent shot and runs the actual measurement program. -/
noncomputable def Schedule.probability : Schedule → ℝ
  | .terminal b => if b then 1 else 0
  | .direct w gs =>
    ∑ sample : Assignment (w + 1),
      if ((Schedule.direct w gs).finish [List.ofFn sample]).value then
        Complex.normSq (circuitState _ gs sample) else 0
  | .checkedRows p hm l a gs =>
    ∑ samples : Fin 5 → Fin (2 ^ l) × Assignment p.n, ∑ work : Fin 5 → Assignment a,
      if ((Schedule.checkedRows p hm l a gs).finish
        (List.ofFn fun i => List.ofFn (fullRegister l p.n a (samples i, work i)))).value then
        ∏ i, Complex.normSq (circuitState _ gs (fullRegister l p.n a (samples i, work i)))
      else 0

/-- Summing over the discarded work bits gives the native reduced-state probability,
with the same acceptance rule on each of the five measured registers. -/
theorem probability_checked {s : Nat} (p : Classical.Input s) (l a : Nat)
    (hm : 0 < p.parsed.clauses.length) (hp : p.parsed.clauses.length ≤ 2 ^ l)
    (gs : List FiniteGateCode) :
    (Schedule.checked p hm l a gs).probability =
      checkedProbability (a := a) (padFormula p.parsed.formula hm l) gs := by
  unfold Schedule.probability checkedProbability
  refine Finset.sum_congr rfl fun samples _ => ?_
  let F : Formula p.n (2 ^ l) := padFormula p.parsed.formula hm l
  let ψ := circuitState (l + a + p.n) gs
  change (∑ work : Fin 5 → Assignment a,
    if ((Schedule.checked p hm l a gs).finish
      (List.ofFn fun i => List.ofFn (fullRegister l p.n a (samples i, work i)))).value
    then ∏ i, Complex.normSq (ψ (fullRegister l p.n a (samples i, work i))) else 0) =
      if ∃ i, verifyBits F (samples i).2 = true then
        ∏ i, basisLaw (reducedDensity (l := l) (n := p.n) (a := a) ψ) (samples i)
      else 0
  have hf (work : Fin 5 → Assignment a) :
      ((Schedule.checked p hm l a gs).finish
        (List.ofFn fun i => List.ofFn (fullRegister l p.n a (samples i, work i)))).value = true ↔
      ∃ i, Satisfies F (samples i).2 := finish_native p l a hm hp gs samples work
  simp only [hf, verifyBits_correct, basisLaw_reducedDensity]
  by_cases h : ∃ i, Satisfies F (samples i).2
  · simp only [ite_eq_left h]
    exact (Fintype.prod_sum (fun (i : Fin 5) (w : Assignment a) =>
      Complex.normSq (ψ (fullRegister l p.n a (samples i, w))))).symm
  · simp only [ite_eq_right h, Finset.sum_const_zero]

/-- The measured execution has its original decision and its counted preparation. -/
abbrev Outcome := Classical.Eval Schedule

/-- Interpret a completed preparation as a quantum decision. -/
def Outcome.decision (r : Outcome) : Decision := r.value.decision

/-- Actual preparation and postprocessor time on one measurement trace. -/
def Outcome.classical (r : Outcome) (samples : List (List Bool)) : Nat :=
  r.steps + r.value.requests.steps + (r.value.finish samples).steps

open SumQLSSat.Classical in
/-- Run the complete fixed lift wrapper on a raw input string. -/
def runLift (M : BitStack.Machine) (clock : Clock) (xs : List Bool) : Outcome := do
  let parsed ← parse xs
  match parsed with
  | none => op (.terminal false)
  | some p =>
    match hr : p.raw with
    | [] => op (.terminal true)
    | first :: tail =>
      let packet ← encode p.n first tail
      let reply ← call M clock packet.bits
      match reply with
      | none => op (.terminal false)
      | some out =>
        let decoded ← decode out
        match decoded with
        | none => op (.terminal false)
        | some (a, gs) =>
          let offset ← add packet.labels a
          let word ← splice offset p.n gs
          op (.checked p (by simp [hr]) packet.labels a word)

open SumQLSSat.Classical in
/-- Run a fixed classical controller in the shared transition semantics. -/
def Controller.run (C : Controller) (xs : List Bool) : Outcome :=
  match C with
  | .lift M clock => runLift M clock xs
  | .native M clock => do
    let reply ← call M clock xs
    match reply with
    | none => op (.terminal false)
    | some out =>
      let r ← decode out
      match r with
      | none => op (.terminal false)
      | some (a, gs) => op (.direct a gs)

/-- Uniform BQP with metered preparation and measurement programs and native
gate execution. The same polynomial bounds the total on every fitting trace. -/
def UniformBQP : Set (List Bool → Prop) := fun L =>
  ∃ C : Controller, ∃ p : Clock, ∀ xs : List Bool,
    let r := C.run xs
    r.decision.Legal ∧
      (∀ samples, r.value.Fits samples →
        r.classical samples + r.decision.gates ≤ p.time xs.length) ∧
      (L xs → 2 / 3 ≤ r.value.probability) ∧
      (¬ L xs → r.value.probability ≤ 1 / 3)

/-- A common scale for the input and the entire compiler countdown. -/
def runScale (p : Clock) (s : Nat) : Nat :=
  ((p.coefficient + 1) * 281 ^ (p.degree + 1)) * (s + 1) ^ (2 * (p.degree + 1))

/-- Common polynomial for preparation, decoding, the five checks and all quantum gates. -/
def decisionClock (p : Clock) : Clock :=
  ⟨100000 * (p.degree + 1) * ((p.coefficient + 1) * 281 ^ (p.degree + 1)) ^ 2,
    4 * (p.degree + 1)⟩

/-- Express the one clock in terms of the common scale. -/
theorem decisionClock_time (p : Clock) (s : Nat) :
    (decisionClock p).time s = 100000 * (p.degree + 1) * runScale p s ^ 2 := by
  simp only [decisionClock, Clock.time, runScale, Nat.mul_pow, ← Nat.pow_mul]
  rw [show 2 * (p.degree + 1) * 2 = 4 * (p.degree + 1) by omega, Nat.mul_assoc]

/-- The common scale controls the input bit size. -/
theorem input_le_scale (p : Clock) (s : Nat) : s + 1 ≤ runScale p s := by
  have h := Nat.pow_le_pow_right (show 0 < s + 1 by omega)
    (show 1 ≤ 2 * (p.degree + 1) by omega)
  rw [pow_one] at h
  exact h.trans (Nat.le_mul_of_pos_left _ (by positivity))

/-- The packet length estimate converts every unary clock operation to the common scale. -/
theorem power_le_scale (p : Clock) (s len : Nat)
    (h : len ≤ (2 * s + 1) * (12 * s + 140)) :
    (p.coefficient + 1) * (len + 1) ^ (p.degree + 1) ≤ runScale p s := by
  have h₁ := Nat.mul_le_mul (show 2 * s + 1 ≤ 2 * (s + 1) by omega)
    (show 12 * s + 140 ≤ 140 * (s + 1) by omega)
  have h₂ : len + 1 ≤ 281 * (s + 1) ^ 2 := by nlinarith
  have hp := Nat.mul_le_mul_left (p.coefficient + 1) (Nat.pow_le_pow_left h₂ (p.degree + 1))
  simpa only [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc, runScale] using hp

/-- Invalid and empty inputs have only the parser and terminal transitions. -/
theorem terminal_budget (p : Clock) (xs : List Bool) :
    (Classical.parse xs).steps + 3 ≤ (decisionClock p).time xs.length := by
  have hp := Classical.parse_steps xs
  have hs := input_le_scale p xs.length
  have h := Nat.pow_le_pow_left hs 2
  have hu : 1 ≤ runScale p xs.length ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hk := Nat.le_mul_of_pos_left (100000 * runScale p xs.length ^ 2)
    (show 0 < p.degree + 1 by omega)
  rw [decisionClock_time]
  nlinarith

/-- The measured full run is bounded by one polynomial for every fitting trace. -/
theorem complete_budget (clock : Clock) (M : BitStack.Machine) (xs : List Bool)
    (p : Classical.Input xs.length) (first : List Nat) (tail : List (List Nat))
    (hr : p.raw = first :: tail) (out : List Bool) (a : Nat) (gs : List FiniteGateCode)
    (r : (Classical.call M clock (Classical.encode p.n first tail).value.bits).value = some out)
    (hd : decodeLiftWord out = some (a, gs)) (ss : List (List Bool))
    (hm : 0 < p.parsed.clauses.length) :
    let packet := (Classical.encode p.n first tail).value
    let sch := Schedule.checked p hm packet.labels a
      (gs ++ squareRootDecoderWord (packet.labels + a) p.n)
    sch.Fits ss →
    (Classical.parse xs).steps + (Classical.encode p.n first tail).steps +
      (Classical.call M clock packet.bits).steps + (Classical.decode out).steps +
      (Classical.add packet.labels a).steps + (Classical.splice (packet.labels + a) p.n gs).steps +
      1 + sch.requests.steps + (sch.finish ss).steps + sch.decision.gates ≤ (decisionClock clock).time xs.length := by
  dsimp only
  intro hfits
  let s := xs.length
  let input := (Classical.encode p.n first tail).value.bits
  let l := (Classical.encode p.n first tail).value.labels
  let u := runScale clock s
  have hs : s + 1 ≤ u := input_le_scale clock s
  have hu : 1 ≤ u := by omega
  have hu₂ : u ≤ u ^ 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < u by omega) (by decide : 1 ≤ 2)
  have hss := Nat.pow_le_pow_left hs 2
  have hb := (Classical.encode_spec p first tail hr)
  have hl : l ≤ s := by
    rw [show l = _ from hb.1]
    exact (binary_padding_bounds hm).1.trans (by simpa using p.m_le)
  have hlen : input.length ≤ (2 * s + 1) * (12 * s + 140) := by
    simpa only [input, hb.2] using paddedLiftBits_length p.parsed hm
  have hpow := power_le_scale clock s input.length hlen
  change _ ≤ u at hpow
  have htime : clock.time input.length ≤ u := by
    refine (Nat.mul_le_mul (show clock.coefficient ≤ clock.coefficient + 1 by omega)
      (Nat.pow_le_pow_right (show 0 < input.length + 1 by omega)
        (show clock.degree ≤ clock.degree + 1 by omega))).trans hpow
  rw [Classical.call_value] at r
  cases hrun : BitStack.run M input (clock.time input.length) with
  | none => simp [input, hrun] at r
  | some result =>
    obtain ⟨out', steps⟩ := result
    have he : out' = out := by simpa only [input, hrun, Option.map_some, Option.some.injEq] using r
    subst out'
    have hout := (BitStack.run_budget M input out _ _ hrun).1
    have ht := (BitStack.run_budget M input out _ _ hrun).2.trans htime
    have hsize := decodeLiftWord_size out a gs hd
    have hparse := Classical.parse_steps xs
    have henc := Classical.encode_steps p first tail hr
    have hcall : (Classical.call M clock input).steps ≤ 20 * (clock.degree + 1) * u := by
      exact (Classical.call_steps M clock input).trans (by
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (20 * (clock.degree + 1)) hpow)
    have hdecode := Classical.decode_steps out
    have hf := finish_steps p l a hm (gs ++ squareRootDecoderWord (l + a) p.n) ss hfits
    have hw : l + a + p.n + 1 ≤ 3 * u := by have := p.n_le; omega
    have hp := Nat.mul_le_mul (show p.raw.length ≤ u by have := p.m_le; omega)
      (show 64 * (l + a + p.n + 1) + 1 ≤ 193 * u by omega)
    simp only [requests_checked_steps]
    simp only [Schedule.checked, Schedule.decision, Decision.gates, Decision.shots, List.map_replicate,
      List.sum_replicate, nsmul_eq_mul, Classical.add_steps, Classical.splice_steps]
    change _ + 5 * GateCount (finiteCodeCircuit (l + a + p.n)
      (gs ++ squareRootDecoderWord (l + a) p.n)) ≤ _
    rw [nativeSAT_gateCount, decisionClock_time]
    change (Classical.parse xs).steps + (Classical.encode p.n first tail).steps +
      (Classical.call M clock input).steps + (Classical.decode out).steps + (a + 1) +
      (2 * p.n + 2 * gs.length + 2) + 1 + (a + p.n + 4) +
      ((Schedule.checked p hm l a (gs ++ squareRootDecoderWord (l + a) p.n)).finish ss).steps +
      5 * (gs.length + p.n) ≤ 100000 * (clock.degree + 1) * u ^ 2
    have hc := Nat.mul_le_mul_left (clock.degree + 1) hu₂
    have hd' := Nat.le_mul_of_pos_left (100000 * u ^ 2) (show 0 < clock.degree + 1 by omega)
    change (Classical.parse xs).steps ≤ 128 * (s + 1) ^ 2 at hparse
    nlinarith

/-- The parsed input language is the satisfiability language of the actual input run. -/
theorem encoded3SAT_parse {xs : List Bool} {p : Classical.Input xs.length}
    (h : (Classical.parse xs).value = some p) :
    Encoded3SAT xs ↔ ∃ a, Satisfies p.parsed.formula a := by
  have hp : parse3CNF xs = some p.parsed := by rw [← Classical.parse_spec, h]; rfl
  simp [Encoded3SAT, hp]

/-- The actual metered run is a legal native decision with a single trace-wise clock,
success above two thirds on satisfiable inputs and zero probability otherwise. -/
theorem encoded3SAT_decider (C : SquareRootLiftCompiler) (xs : List Bool) :
    let r := (Controller.lift C.machine C.clock).run xs
    r.decision.Legal ∧
      (∀ samples, r.value.Fits samples →
        r.classical samples + r.decision.gates ≤ (decisionClock C.clock).time xs.length) ∧
      (Encoded3SAT xs → 2 / 3 < r.value.probability) ∧
      (¬ Encoded3SAT xs → r.value.probability = 0) := by
  dsimp only
  cases hparse : (Classical.parse xs).value with
  | none =>
    have hn := hparse
    have hp : parse3CNF xs = none := by rw [← Classical.parse_spec, hn]; rfl
    simp [Controller.run, runLift, hparse, Outcome.decision, Outcome.classical,
      Schedule.decision, Schedule.finish, Schedule.requests, Classical.op, Decision.Legal, Decision.gates, Decision.shots, Schedule.probability,
      Encoded3SAT, hp, terminal_budget, Nat.add_assoc]
  | some p =>
    have hsat := encoded3SAT_parse hparse
    simp only [Controller.run, runLift, Outcome.decision, Outcome.classical,
      Classical.value_bind, Classical.steps_bind, hparse]
    split
    · rename_i hr
      have hs : Encoded3SAT xs := hsat.mpr ⟨fun _ => false, fun j => by
        have hj := j.isLt
        simp [hr] at hj⟩
      simp [Schedule.decision, Schedule.finish, Schedule.requests,
        Classical.op, Decision.Legal, Decision.gates, Decision.shots, Schedule.probability,
        hs, terminal_budget, Nat.add_assoc, show (2 / 3 : ℝ) < 1 by norm_num]
    · rename_i first tail hr
      have hm : 0 < p.parsed.clauses.length := by simp [hr]
      let l := Nat.clog 2 p.parsed.clauses.length
      let F : Formula p.n (2 ^ l) := padFormula p.parsed.formula hm l
      let packet := (Classical.encode p.n first tail).value
      have hh := Classical.encode_spec p first tail hr
      have hpacket : packet.bits = liftBits F := hh.2
      have hl : packet.labels = l := hh.1
      obtain ⟨out, steps, a, gs, hrun, hd, hg, y, hy, hrow, herr, hprep⟩ := C.correct F
      have hcall : (Classical.call C.machine C.clock packet.bits).value = some out := by
        simp [Classical.call_value, hpacket, hrun]
      have hv : (∃ s, Satisfies F s) ↔ ∃ s, Satisfies p.parsed.formula s :=
        exists_congr (padFormula_satisfies _ hm (binary_padding_bounds hm).2.1)
      have hnative := nativeSAT_correct F gs hg y hy hrow herr hprep
      change finiteWordLegal (l + a + p.n) gs = true at hg
      have hlegal : finiteWordLegal (l + a + p.n)
          (gs ++ squareRootDecoderWord (l + a) p.n) = true := by
        simpa only [finiteWordLegal, List.all_append, Bool.and_eq_true] using
          And.intro hg (squareRootDecoderWord_matrix (l + a) p.n).1
      change (Classical.call C.machine C.clock
        (Classical.encode p.n first tail).value.bits).value = some out at hcall
      simp only [Classical.value_bind, Classical.steps_bind, hcall, Classical.decode_value, hd,
        Classical.add_value, Classical.splice_value,
        Classical.value_op, Classical.steps_op, Schedule.decision]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hl' := hh.1
        simpa [l, hl', Schedule.checked, Decision.Legal, Decision.shots] using hlegal
      · intro ss hfits
        have h := complete_budget C.clock C.machine xs p first tail hr out a gs hcall hd ss hm hfits
        simpa only [Outcome.decision, Schedule.decision, Nat.add_assoc] using h
      · intro h
        change 2 / 3 < (Schedule.checked p hm packet.labels a
          (gs ++ squareRootDecoderWord (packet.labels + a) p.n)).probability
        rw [hl, probability_checked p l a hm (binary_padding_bounds hm).2.1]
        change 2 / 3 < checkedProbability (a := a) F (gs ++ squareRootDecoderWord (l + a) p.n)
        rw [checkedProbability_native F gs]
        exact hnative.2.1 (hv.mpr (hsat.mp h))
      · intro h
        change (Schedule.checked p hm packet.labels a
          (gs ++ squareRootDecoderWord (packet.labels + a) p.n)).probability = 0
        rw [hl, probability_checked p l a hm (binary_padding_bounds hm).2.1]
        change checkedProbability (a := a) F (gs ++ squareRootDecoderWord (l + a) p.n) = 0
        rw [checkedProbability_native F gs]
        exact hnative.2.2 fun he => h (hsat.mpr (hv.mp he))

/-- An executable uniform lift compiler puts the binary language in the metered class. -/
theorem encoded3SAT_mem_uniformBQP (C : SquareRootLiftCompiler) : Encoded3SAT ∈ UniformBQP := by
  refine ⟨.lift C.machine C.clock, decisionClock C.clock, fun xs => ?_⟩
  obtain ⟨hl, hb, hy, hn⟩ := encoded3SAT_decider C xs
  exact ⟨hl, hb, fun h => (hy h).le, fun h => by rw [hn h]; norm_num⟩

/-- Under nonmembership in the same metered model, no such fixed lift compiler exists. -/
theorem no_squareRootLiftCompiler (h : Encoded3SAT ∉ UniformBQP) :
    ¬ Nonempty SquareRootLiftCompiler := fun ⟨C⟩ => h (encoded3SAT_mem_uniformBQP C)

end SumQLSSat.Encoded
