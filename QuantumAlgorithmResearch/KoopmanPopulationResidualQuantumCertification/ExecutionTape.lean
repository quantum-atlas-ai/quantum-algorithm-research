module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.IdealDetector
public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.XorNative
public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.FlaggedTransport
public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.PreparedReflection
public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.PhaseMark
public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.InputStart
public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.InputReflection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The ideal execution and the raw-query count consume one tape. Each
transport instruction acts by the reversible XOR word on padded binary
addresses, and is then read back on valid seed addresses.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.ExecutionTape

open scoped BigOperators Classical
open PhaseEstimation InverseFourier LCUWalk PhysicalDetector ProjectedModes IdealDetector

/-- Selector operations and the reversible word carried by SELECT. The
    Boolean tag selects the forward or adjoint phase convention. -/
inductive Step
  | clock (gate : InverseFourier.Gate)
  | prepare (wire : ℕ)
  | select (wire : ℕ) (adjoint : Bool) (word : List DeviceXor.Gate)
  | reflectInput (wire : ℕ)
  | reflectOutput (wire : ℕ)

def lower : ClockCircuit.Instruction → List Step
  | .clock g => [.clock g]
  | .reflection i =>
    [.reflectInput i, .prepare i, .select i false DeviceXor.backward, .prepare i,
      .reflectOutput i, .prepare i, .select i true DeviceXor.forward, .prepare i]

/-- The tape emitted for every defect at the public clock width. -/
def program (b : ℕ) : List Step :=
  (ClockCircuit.program b).flatMap lower

/-- The expanded tape contains eight commands per controlled reflection
    and the public preparation and inverse Fourier commands. -/
theorem program_length (b : ℕ) :
    2*(program b).length + 16 = 16*2^b + b*(b+3) := by
  have hc (l : List InverseFourier.Gate) :
      ((l.map ClockCircuit.Instruction.clock).flatMap lower).length = l.length := by
    induction l with
    | nil => rfl
    | cons g l ih => simp [lower, ih]
  have hw (l : List ℕ) :
      ((l.map ClockCircuit.Instruction.reflection).flatMap lower).length = 8*l.length := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [lower, ih]; omega
  have hp (k : ℕ) : (FourierOutcome.preparation k).length = k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [FourierOutcome.preparation, ih]
  have hcontrol := FourierOutcome.controls_length b
  have hfourier := tape_length b
  simp only [program, ClockCircuit.program, List.flatMap_append, List.length_append, hp, hc, hw]
  have hpoly : b*(b+3) = b*(b+1)+2*b := by ring
  omega

def queries : Step → List DeviceXor.Gate
  | .select _ _ word => word
  | _ => []

/-- Wire zero is the clock control and wires one through three are
    the three selector bits. The transport runs on selector zero. -/
def labelConditions (j : Fin 8) : List PrefixControl.Condition :=
  [⟨0,true⟩,⟨1,j.val.testBit 2⟩,⟨2,j.val.testBit 1⟩,⟨3,j.val.testBit 0⟩]

def selectConditions : List PrefixControl.Condition := labelConditions 0

/-- The switches use the selector tree's most-significant-bit-first
    layout and require no access to the device definition. -/
def selectInputs (clock : Bool) (j : Fin 8) (wire : ℕ) : Bool :=
  match wire with
  | 0 => clock
  | 1 => j.val.testBit 2
  | 2 => j.val.testBit 1
  | 3 => j.val.testBit 0
  | _ => false

theorem selectInputs_selector (clock : Bool) (j : Fin 8) (i : Fin 3) :
    selectInputs clock j (i.val+1) = readBit 3 ((outputIndex 3).symm j) i.val := by
  cases clock <;> fin_cases j <;> fin_cases i <;> decide

theorem selectEnabled (clock : Bool) (j : Fin 8) :
    selectConditions.all (PrefixControl.Condition.holds (selectInputs clock j)) =
      (clock && decide (j = 0)) := by
  fin_cases j <;> cases clock <;> decide

theorem labelEnabled (clock : Bool) (j target : Fin 8) :
    (labelConditions target).all (PrefixControl.Condition.holds (selectInputs clock j)) =
      (clock && decide (j = target)) := by
  fin_cases target <;> fin_cases j <;> cases clock <;> decide

/-- The plus sign on selector zero is produced by two controlled
    negative phases, one on the clock and one on clock and selector. -/
def outputMarks : List (List PrefixControl.Condition × PhaseMark.Phase) :=
  [([⟨0,true⟩],.z),(selectConditions,.z)]

/-- The phases for SELECT depend only on the public signs and direction. -/
def selectMarks (x y : ℚ) (adjoint : Bool) : List (List PrefixControl.Condition × PhaseMark.Phase) :=
  (if 0 ≤ x then [(labelConditions 1,.z)] else []) ++
    [(labelConditions 2, if adjoint == decide (0 ≤ y) then .s else .sAdjoint),
      (labelConditions 4,.z)]

/-- The raw SELECT trace carries its emitted flag operations and
    controlled XOR and exchange primitives. -/
def controlledTransportWord (width : ℕ) : Step → List (FlaggedTransport.Gate width)
  | .select _ _ word => FlaggedTransport.compile width selectConditions word
  | _ => []

private theorem transport_program_length (b w : ℕ) :
    ((program b).flatMap (controlledTransportWord w)).length =
      (24+6*w)*(FourierOutcome.controls b).length := by
  have hw (l : List ℕ) :
      ((((l.map ClockCircuit.Instruction.reflection).flatMap lower).flatMap
        (controlledTransportWord w))).length = (24+6*w)*l.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.flatMap_cons, List.flatMap_append, List.length_append, ih,
        List.length_cons]
      have hf : (FlaggedTransport.compile w selectConditions DeviceXor.forward).length = 12+3*w := by
        rw [FlaggedTransport.compile_length]
        simp [selectConditions, labelConditions, DeviceXor.forward]
      have hb : (FlaggedTransport.compile w selectConditions DeviceXor.backward).length = 12+3*w := by
        rw [FlaggedTransport.compile_length]
        simp [selectConditions, labelConditions, DeviceXor.backward]
      simp [lower, controlledTransportWord, hf, hb, Nat.mul_add]
      omega
  have hc (l : List InverseFourier.Gate) :
      (((l.map ClockCircuit.Instruction.clock).flatMap lower).flatMap (controlledTransportWord w)) =
        [] := by
    induction l with
    | nil => rfl
    | cons i l ih => simpa [lower, controlledTransportWord] using ih
  simpa only [program, ClockCircuit.program, List.flatMap_append, hc, List.nil_append,
    List.append_nil] using hw (FourierOutcome.controls b)

/-- The full controlled transport has four device calls and
    `20 + 6*w` basic gates per scheduled walk step. -/
theorem controlledTransport_length (b w : ℕ) :
    ((program b).flatMap (controlledTransportWord w)).length =
      (24+6*w)*(2^b-1) := by
  rw [transport_program_length]
  congr 1
  have h := FourierOutcome.controls_length b
  omega

private theorem lower_queries (i : ℕ) :
    (lower (.reflection i)).flatMap queries = DeviceXor.backward ++ DeviceXor.forward := rfl

private theorem program_transport_count (b : ℕ) (g : DeviceXor.Gate) :
    ((program b).flatMap queries).count g = 2*(FourierOutcome.controls b).length := by
  have h (wires : List ℕ) :
      let t := ((wires.map ClockCircuit.Instruction.reflection).flatMap lower).flatMap queries
      t.count g = 2*wires.length := by
    induction wires with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.flatMap_cons, List.flatMap_append, lower_queries,
        List.count_append, ih, List.length_cons]
      cases g <;> simp [DeviceXor.forward, DeviceXor.backward] <;> omega
  have hclk (p : List InverseFourier.Gate) :
      (((p.map ClockCircuit.Instruction.clock).flatMap lower).flatMap queries) = [] := by
    induction p with
    | nil => rfl
    | cons i p ih => simpa [lower,queries] using ih
  simp only [program, ClockCircuit.program, List.flatMap_append, hclk, List.nil_append,
    List.append_nil]
  exact h _

/-- The raw query count is read directly from the SELECT operands of
    the same instructions interpreted at execution. -/
theorem program_queries (b : ℕ) :
    ((program b).flatMap queries).count .xorForward +
      ((program b).flatMap queries).count .xorInverse + 4 = 4*2^b := by
  rw [program_transport_count, program_transport_count]
  have hw := FourierOutcome.controls_length b
  omega

/-- The same query count holds after emitting the local gates inside
    SELECT and reading only the actual native query instructions. -/
theorem native_program_queries (b w : ℕ) :
    let q := (XorNative.compile w ((program b).flatMap queries)).filterMap XorNative.queryDirection
    q.count .xorForward + q.count .xorInverse + 4 = 4*2^b := by
  have h (l : List DeviceXor.Gate) :
      (l.filter (fun g => g != .swapWords)).count .xorForward = l.count .xorForward ∧
      (l.filter (fun g => g != .swapWords)).count .xorInverse = l.count .xorInverse := by
    induction l with
    | nil => decide
    | cons g l ih => cases g <;> simp [ih.1, ih.2]
  dsimp only
  rw [XorNative.compile_queries, (h _).1, (h _).2]
  exact program_queries b

/-- Reading query directions from the actual controlled transport
    word gives the same total paid oracle calls. -/
theorem controlledTransport_queries (b w : ℕ) :
    let q := ((program b).flatMap (controlledTransportWord w)).filterMap
      FlaggedTransport.queryDirection
    q.count .xorForward + q.count .xorInverse + 4 = 4*2^b := by
  have h (l : List Step) :
      ((l.flatMap (controlledTransportWord w)).filterMap FlaggedTransport.queryDirection) =
        ((l.flatMap queries).filter (fun g => g != .swapWords)) := by
    induction l with
    | nil => rfl
    | cons g l ih =>
      cases g <;>
        simp [controlledTransportWord, queries, FlaggedTransport.compile_queries, ih]
  rw [h, ← XorNative.compile_queries w]
  exact native_program_queries b w

/-- The scratch exchanges in the SELECT core have this exact CNOT count
    before imposing the clock and selector controls. -/
theorem transport_cnot_count (b w : ℕ) :
    (XorNative.compile w ((program b).flatMap queries)).countP XorNative.isCnot =
      6*w*(2^b-1) := by
  rw [XorNative.compile_cnot_count, program_transport_count]
  have hw : (FourierOutcome.controls b).length = 2^b-1 := by
    have h := FourierOutcome.controls_length b
    omega
  rw [hw]
  ring

noncomputable section

abbrev Vertex (n : ℕ) := MGGVertex n
abbrev Label (L : ℕ) := MGGSlot × Fin L

variable {n L b : ℕ}

/-- The row of the actual controlled XOR permutation is read by
    reversing its basis trajectory with clean workspace. -/
def readTransport (defect : Vertex n → Label L → Bool) (word : List DeviceXor.Gate)
    (clock : Bool) (j : Fin 8) (f : Seed (Vertex n) (Label L) → ℂ)
    (s : Seed (Vertex n) (Label L)) : ℂ :=
  let before := FlaggedTransport.execute (paddedTransport defect) (selectInputs clock j)
    (FlaggedTransport.compile _ selectConditions word.reverse)
    (fun _ => false, (seedEncode n L s,fun _ => false))
  ∑ t, if seedEncode n L t = before.2.1 then f t else 0

private theorem readTransport_inactive (defect : Vertex n → Label L → Bool)
    (word : List DeviceXor.Gate) (clock : Bool) (j : Fin 8)
    (he : (clock && decide (j = 0)) = false)
    (f : Seed (Vertex n) (Label L) → ℂ) (s : Seed (Vertex n) (Label L)) :
    readTransport defect word clock j f s = f s := by
  rw [readTransport, FlaggedTransport.compile_execute, selectEnabled, he]
  simp [(seedEncode n L).injective.eq_iff]

/-- For a SELECT word, look up the input amplitude using the inverse
    trajectory of its reversible Boolean tape. Each elementary XOR and
    the word swap are involutive, so inverse execution reverses the list. -/
def transported (defect : Vertex n → Label L → Bool) (word : List DeviceXor.Gate)
    (f : Seed (Vertex n) (Label L) → ℂ) (s : Seed (Vertex n) (Label L)) : ℂ :=
  readTransport defect word true 0 f s

theorem transported_select (defect : Vertex n → Label L → Bool)
    (f : Seed (Vertex n) (Label L) → ℂ) (s : Seed (Vertex n) (Label L)) :
    transported defect DeviceXor.backward f s = f (margulisTransport n L defect s) := by
  unfold transported readTransport
  rw [FlaggedTransport.compile_execute, selectEnabled,
    show (true && decide ((0 : Fin 8) = 0)) = true by decide, ite_eq_left rfl,
    show DeviceXor.backward.reverse = DeviceXor.forward by rfl, (padded_raw_transport defect s).1]
  simp [(seedEncode n L).injective.eq_iff]

theorem transported_unselect (defect : Vertex n → Label L → Bool)
    (f : Seed (Vertex n) (Label L) → ℂ) (s : Seed (Vertex n) (Label L)) :
    transported defect DeviceXor.forward f s = f ((margulisTransport n L defect).symm s) := by
  unfold transported readTransport
  rw [FlaggedTransport.compile_execute, selectEnabled,
    show (true && decide ((0 : Fin 8) = 0)) = true by decide, ite_eq_left rfl,
    show DeviceXor.forward.reverse = DeviceXor.backward by rfl, (padded_raw_transport defect s).2]
  simp [(seedEncode n L).injective.eq_iff]

def selectStep (defect : Vertex n → Label L → Bool) (x y : ℝ)
    (adjoint : Bool) (word : List DeviceXor.Gate) (f : Joint (Seed (Vertex n) (Label L))) :
    Joint (Seed (Vertex n) (Label L)) :=
  fun j s => match j.val with
    | 0 => transported defect word (f j) s
    | 1 => -ProjectedLCU.realSign x * f j s
    | 2 => (if adjoint then ProjectedLCU.realSign y * Complex.I
          else -ProjectedLCU.realSign y * Complex.I) * f j s
    | 4 => -f j s
    | _ => f j s

theorem selectStep_eq (defect : Vertex n → Label L → Bool) (x y : ℝ)
    (f : Joint (Seed (Vertex n) (Label L))) :
    selectStep defect x y false DeviceXor.backward f =
      ProjectedLCU.select (margulisTransport n L defect) x y f := by
  funext j s
  fin_cases j <;> simp [selectStep, ProjectedLCU.select, transported_select]

theorem unselectStep_eq (defect : Vertex n → Label L → Bool) (x y : ℝ)
    (f : Joint (Seed (Vertex n) (Label L))) :
    selectStep defect x y true DeviceXor.forward f =
      unselect (margulisTransport n L defect) x y f := by
  funext j s
  fin_cases j <;> simp [selectStep, unselect, transported_unselect]

/-- SELECT's transport uses the same flag word on both active and
    inactive clock and selector coordinates. The phase factors act on
    their designated selector labels. -/
def selectAt (defect : Vertex n → Label L → Bool) (x y : ℝ) (clock adjoint : Bool)
    (word : List DeviceXor.Gate) (f : Joint (Seed (Vertex n) (Label L))) :
    Joint (Seed (Vertex n) (Label L)) :=
  fun j s =>
    let a := readTransport defect word clock j (f j) s
    if clock then
      match j.val with
      | 1 => -ProjectedLCU.realSign x * a
      | 2 => (if adjoint then ProjectedLCU.realSign y * Complex.I
            else -ProjectedLCU.realSign y * Complex.I) * a
      | 4 => -a
      | _ => a
    else a

theorem selectAt_eq (defect : Vertex n → Label L → Bool) (x y : ℝ) (clock adjoint : Bool)
    (word : List DeviceXor.Gate) (f : Joint (Seed (Vertex n) (Label L))) :
    selectAt defect x y clock adjoint word f =
      if clock then selectStep defect x y adjoint word f else f := by
  funext j s
  cases clock
  · have hi := readTransport_inactive defect word false j (by simp) (f j) s
    simp [selectAt, hi]
  · by_cases h : j = 0
    · subst j
      rfl
    · have hi := readTransport_inactive defect word true j (by simp [h]) (f j) s
      simp only [ite_true, selectAt, selectStep, hi]
      fin_cases j <;> first | exact (h rfl).elim | rfl

abbrev State (b n L : ℕ) := ClockCircuit.State b (Seed (Vertex n) (Label L))

def onWire (i : ℕ) (op : Joint (Seed (Vertex n) (Label L)) → Joint (Seed (Vertex n) (Label L)))
    (f : State b n L) : State b n L :=
  fun r => if readBit b r i then op (f r) else f r

def step (defect : Vertex n → Label L → Bool) (x y : ℝ) (α : ℂ) (f : State b n L) :
    Step → State b n L
  | .clock g => ClockCircuit.liftGate g f
  | .prepare i => onWire i (jointPrepare x y) f
  | .select i adjoint word => fun r => selectAt defect x y (readBit b r i) adjoint word (f r)
  | .reflectInput i => onWire i (inputReflect α) f
  | .reflectOutput i => onWire i outputReflect f

theorem lower_run (defect : Vertex n → Label L → Bool) (x y : ℝ) (α : ℂ) (f : State b n L)
    (i : ClockCircuit.Instruction) :
    (lower i).foldl (step defect x y α) f =
      ClockCircuit.step (margulisTransport n L defect) x y α f i := by
  cases i with
  | clock g => rfl
  | reflection i =>
    funext r
    by_cases h : readBit b r i = true <;>
      simp [lower, step, onWire, ClockCircuit.step, ClockCircuit.control, LCUWalk.walk, selectAt_eq,
        lcu, lcuInverse, h, selectStep_eq, unselectStep_eq]

/-- Execute the tape that supplies the raw query count. -/
def run (defect : Vertex n → Label L → Bool) (x y : ℝ) (α : ℂ) : State b n L :=
  (program b).foldl (step defect x y α) (ClockCircuit.start α)

theorem run_eq (defect : Vertex n → Label L → Bool) (x y : ℝ) (α : ℂ) :
    run (b := b) defect x y α = ClockCircuit.run (margulisTransport n L defect) x y α := by
  have h (t : List ClockCircuit.Instruction) (f : State b n L) :
      (t.flatMap lower).foldl (step defect x y α) f =
        t.foldl (ClockCircuit.step (margulisTransport n L defect) x y α) f := by
    induction t generalizing f with
    | nil => rfl
    | cons i t ih =>
      rw [List.flatMap_cons, List.foldl_append, lower_run, ih, List.foldl_cons]
  exact h _ _

private theorem step_smul (defect : Vertex n → Label L → Bool) (x y : ℝ) (α c : ℂ)
    (f : State b n L) (g : Step) :
    step defect x y α (c • f) g = c • step defect x y α f g := by
  funext r j s
  cases g with
  | clock gate =>
    cases gate <;> simp only [step, ClockCircuit.liftGate, Gate.apply, Pi.smul_apply, smul_eq_mul] <;> ring
  | prepare i =>
    simp only [step, onWire, Pi.smul_apply, smul_eq_mul]
    split
    · change ProjectedLCU.prepare x y (fun a => c*f r a s) j = c*ProjectedLCU.prepare x y (fun a => f r a s) j
      simpa only [mul_comm c] using prepare_mul x y (fun a => f r a s) c j
    · rfl
  | select i adjoint word =>
    have hs (clock : Bool) (f' : Seed (Vertex n) (Label L) → ℂ) :
        readTransport defect word clock j (c • f') s =
          c * readTransport defect word clock j f' s := by
      unfold readTransport
      simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro t _
      split <;> simp
    simp only [step, selectAt, Pi.smul_apply, smul_eq_mul, hs]
    cases readBit b r i <;> cases adjoint <;> fin_cases j <;> simp <;> ring
  | reflectInput i =>
    have hs : adjointSeed α (fun v => c*f r 0 v) s.1 = c*adjointSeed α (f r 0) s.1 := by
      simp only [adjointSeed, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    simp only [step, onWire, Pi.smul_apply, smul_eq_mul]
    by_cases h : readBit b r i = true
    · rw [ite_eq_left h, ite_eq_left h]
      change inputReflect α (fun j s => c*f r j s) j s = c * inputReflect α (f r) j s
      simp only [inputReflect, inputProject, zeroSeed, embedding, hs]
      ring
    · rw [ite_eq_right h, ite_eq_right h]
      rfl
  | reflectOutput i =>
    simp only [step, onWire, Pi.smul_apply, smul_eq_mul]
    by_cases h : readBit b r i = true
    · rw [ite_eq_left h, ite_eq_left h]
      change outputReflect (fun j s => c*f r j s) j s = c * outputReflect (f r) j s
      by_cases hj : j = 0 <;> simp [outputReflect,hj]
    · rw [ite_eq_right h, ite_eq_right h]
      rfl

private theorem fold_smul (defect : Vertex n → Label L → Bool) (x y : ℝ) (α c : ℂ)
    (word : List Step) (f : State b n L) :
    word.foldl (step defect x y α) (c • f) = c • word.foldl (step defect x y α) f := by
  induction word generalizing f with
  | nil => rfl
  | cons g word ih => simpa only [List.foldl_cons, step_smul] using ih (step defect x y α f g)

def runMarks (clock : Bool) (j : Fin 8)
    (marks : List (List PrefixControl.Condition × PhaseMark.Phase)) (a : ℂ) : ℂ :=
  marks.foldl (fun current (cs,p) => PhaseMark.run (selectInputs clock j) cs p current) a

private theorem markLabel (clock : Bool) (j target : Fin 8) (p : PhaseMark.Phase) (a : ℂ) :
    PhaseMark.run (selectInputs clock j) (labelConditions target) p a =
      if (clock && decide (j = target)) then p.value*a else a := by
  rw [PhaseMark.run_eq, labelEnabled]

private theorem outputMarks_eq (clock : Bool) (j : Fin 8) (a : ℂ) :
    runMarks clock j outputMarks a = if clock then if j = 0 then a else -a else a := by
  have h : ([⟨0,true⟩] : List PrefixControl.Condition).all
      (PrefixControl.Condition.holds (selectInputs clock j)) = clock := by cases clock <;> rfl
  unfold runMarks outputMarks
  simp only [List.foldl_cons, List.foldl_nil, selectConditions, markLabel]
  rw [PhaseMark.run_eq, h]
  cases clock <;> by_cases hj : j = 0 <;> simp [hj, PhaseMark.Phase.value]

private theorem selectMarks_eq (x y : ℚ) (clock adjoint : Bool) (j : Fin 8) (a : ℂ) :
    runMarks clock j (selectMarks x y adjoint) a =
      if clock then
        match j.val with
        | 1 => -ProjectedLCU.realSign (x : ℝ) * a
        | 2 => (if adjoint then ProjectedLCU.realSign (y : ℝ) * Complex.I
              else -ProjectedLCU.realSign (y : ℝ) * Complex.I) * a
        | 4 => -a
        | _ => a
      else a := by
  have hx : (0 : ℝ) ≤ (x : ℝ) ↔ 0 ≤ x := by exact_mod_cast (Iff.rfl : 0 ≤ x ↔ 0 ≤ x)
  have hy : (0 : ℝ) ≤ (y : ℝ) ↔ 0 ≤ y := by exact_mod_cast (Iff.rfl : 0 ≤ y ↔ 0 ≤ y)
  by_cases h₁ : 0 ≤ x <;> by_cases h₂ : 0 ≤ y <;> cases clock <;> cases adjoint <;>
    fin_cases j <;> simp [runMarks,selectMarks,markLabel,hx,hy,h₁,h₂,ProjectedLCU.realSign,
      PhaseMark.Phase.value]

/-- Execute the selector reflection using the preparation tree on each
    seed slice. The transport and clock use the original schedule. -/
def rationalStep (defect : Vertex n → Label L → Bool) (x y : ℚ)
    (f : State b n L) : Step → State b n L
  | .prepare i => onWire i (fun u j s =>
    PreparedReflection.selector x y (fun a => u (outputIndex 3 a) s)
      ((outputIndex 3).symm j)) f
  | .select i adjoint word => fun r j s =>
    let clock := readBit b r i
    runMarks clock j (selectMarks x y adjoint) (readTransport defect word clock j (f r j) s)
  | .reflectOutput i => fun r j s => runMarks (readBit b r i) j outputMarks (f r j s)
  | .reflectInput i => fun r => InputReflection.onInput (readBit b r i) (f r)
  | .clock g => ClockCircuit.liftGate g f

theorem rationalStep_eq (defect : Vertex n → Label L → Bool) (x y : ℚ) (α : ℂ)
    (hs : |(x : ℝ)|+|(y : ℝ)| ≤ 3)
    (hα : (Fintype.card (Label L × (Bool × Bool)) : ℝ)*Complex.normSq α = 1)
    (f : State b n L) (g : Step) :
    rationalStep defect x y f g = step defect x y α f g := by
  cases g <;> try rfl
  case prepare i =>
    have hh (u : Joint (Seed (Vertex n) (Label L))) :
        (fun j s => PreparedReflection.selector x y (fun a => u (outputIndex 3 a) s)
          ((outputIndex 3).symm j)) = jointPrepare x y u := by
      funext j s
      simpa only [Equiv.apply_symm_apply, jointPrepare] using
        PreparedReflection.selector_eq x y hs (fun a => u a s) ((outputIndex 3).symm j)
    funext r
    change (if readBit b r i then
      (fun j s => PreparedReflection.selector x y (fun a => f r (outputIndex 3 a) s)
        ((outputIndex 3).symm j)) else f r) = _
    rw [hh]
    rfl
  case select i adjoint word =>
    funext r j s
    exact selectMarks_eq x y _ adjoint j _
  case reflectOutput i =>
    funext r j s
    change runMarks (readBit b r i) j outputMarks (f r j s) = _
    rw [outputMarks_eq]
    cases h : readBit b r i <;> simp [step, onWire, outputReflect, h]
  case reflectInput i =>
    funext r
    exact InputReflection.onInput_eq α hα _ _

/-- Actual branch rotations for rational public selector weights. -/
def runRational (defect : Vertex n → Label L → Bool) (x y : ℚ) : State b n L :=
  (program b).foldl (rationalStep defect x y) (InputStart.start b n L)

theorem runRational_eq (defect : Vertex n → Label L → Bool) (x y : ℚ) (α : ℂ)
    (hs : |(x : ℝ)|+|(y : ℝ)| ≤ 3)
    (hα : (Fintype.card (Label L × (Bool × Bool)) : ℝ)*Complex.normSq α = 1) :
    InputStart.phase L α • runRational (b := b) defect x y = run defect x y α := by
  have hh : rationalStep (b := b) defect x y = step defect x y α := by
    funext f g
    exact rationalStep_eq defect x y α hs hα f g
  rw [runRational, run, hh, InputStart.start_eq b n L α, fold_smul]

/-- Public rejection or a Born measurement of the actual ideal tape. -/
def observed (defect : Vertex n → Label L → Bool) (x y : ℝ) (α : ℂ) (τ : ℝ) (ht : 0 < τ) : ℝ :=
  if rejectsPublicly ((x : ℂ)+(y : ℂ)*Complex.I) τ then 0
  else Synthesis.chance (event (phaseBits τ ht) τ) (pack (run defect x y α))

/-- On the whole defect class, the measured ideal tape has both promises,
    and the query bound applies to that same tape. -/
theorem full_tape_detector (hn : 3 ≤ n) (flip : Vertex n → Vertex n) (hflip : Function.Involutive flip)
    (α : ℂ) (x y τ : ℝ) (ht : 0 < τ) (htop : τ ≤ 1/16)
    (hα : (Fintype.card (Label L × (Bool × Bool)) : ℝ)*Complex.normSq α = 1) :
    let b := phaseBits τ ht
    let z : ℂ := (x : ℂ)+(y : ℂ)*Complex.I
    let q := (XorNative.compile (seedWidth n L) ((program b).flatMap queries)).filterMap
      XorNative.queryDirection
    q.count .xorForward + q.count .xorInverse + 4 = 4*2^b ∧
    τ*(2 : ℝ)^b < 2*(34*(32*Real.pi)) ∧
    ∀ defect : Vertex n → Label L → Bool,
      let e := whitenedSnapshotEnergy α z (fun a : Label L => lazySlot n a.1) defect flip
      ((∃ c, coeffNorm c = 1 ∧ e c ≤ τ^2) → 2/3 ≤ observed defect x y α τ ht) ∧
      ((∀ c, coeffNorm c = 1 → (2*τ)^2 ≤ e c) → 2/3 ≤ 1-observed defect x y α τ ht) := by
  classical
  dsimp only
  refine ⟨native_program_queries _ _, phaseBits_upper τ ht htop, fun defect => ?_⟩
  let z : ℂ := (x : ℂ)+(y : ℂ)*Complex.I
  let p := margulisTransport n L defect
  let _ : Nonempty (Vertex n) := ⟨⟨⟨0,by omega⟩,⟨0,by omega⟩⟩⟩
  by_cases hguard : rejectsPublicly z τ
  · rw [observed, ite_eq_left hguard]
    refine ⟨?_, by norm_num⟩
    rintro ⟨f,hf,he⟩
    rw [whitenedSnapshotEnergy_eq _ _ _ _ _ hflip] at he
    exact ((outside_near_no_low hn α z τ ht htop defect f hf hα hguard).not_ge he).elim
  · obtain ⟨hx,hs⟩ := near_selector x y τ ht htop hguard
    let m := modes p x y α hs hα
    let basis := (coefficientInput.trans (coefficients m.basis))
    let sigma := fun i => 4 * Real.sqrt (m.eigenvalue i)
    let obs := Synthesis.chance (event (phaseBits τ ht) τ)
      (pack (ClockCircuit.run (b := phaseBits τ ht) p x y α))
    have hnorm := mode_norm p x y α hs hα
    have hrange (j : Index (Vertex n)) : 0 ≤ sigma j ∧ sigma j ≤ 4 := by
      obtain ⟨_,he⟩ := m.eigenvalue_range (outputProject_symmetric p x y hs)
        (outputProject_idempotent p x y hs) j
      refine ⟨by dsimp [sigma]; positivity, ?_⟩
      have hh := Real.sqrt_le_sqrt he
      rw [Real.sqrt_one] at hh
      dsimp only [sigma]
      linarith
    rw [observed, ite_eq_right hguard, run_eq]
    obtain ⟨yes,no,_,_,_⟩ := margulis_frequency_detector hn defect flip hflip α x y τ
      hx ht htop basis (singularMass basis) sigma obs hα hnorm
      (mode_energy x y α hs hα flip hflip defect)
      (singularMass_unit basis hnorm) (singularMass_total basis hnorm)
      (singularMass_centered basis hnorm) hrange (by
        dsimp only [basis,sigma,m]
        rw [show obs = _ from projected_chance p x y α hs hα τ, sub_self, abs_zero]
        norm_num)
    exact ⟨yes,no⟩

/-- Public rejection or the Born measurement of the tape that expands
    every selector into its branch rotations. -/
def observedRational (defect : Vertex n → Label L → Bool) (x y : ℚ)
    (τ : ℝ) (ht : 0 < τ) : ℝ :=
  if rejectsPublicly (((x : ℝ) : ℂ)+((y : ℝ) : ℂ)*Complex.I) τ then 0
  else Synthesis.chance (event (phaseBits τ ht) τ) (pack (runRational defect x y))

theorem observedRational_eq (defect : Vertex n → Label L → Bool) (x y : ℚ) (α : ℂ)
    (τ : ℝ) (ht : 0 < τ) (htop : τ ≤ 1/16)
    (hα : (Fintype.card (Label L × (Bool × Bool)) : ℝ)*Complex.normSq α = 1) :
    observedRational defect x y τ ht = observed defect x y α τ ht := by
  unfold observedRational observed
  split_ifs with hg
  · rfl
  · obtain ⟨_,hs⟩ := near_selector (x : ℝ) (y : ℝ) τ ht htop hg
    rw [← runRational_eq defect x y α hs hα, Synthesis.chance_eq_sum, Synthesis.chance_eq_sum]
    apply Finset.sum_congr rfl
    intro a _
    change (if event (phaseBits τ ht) τ a then Complex.normSq (runRational defect x y a.1 a.2.1 a.2.2)
      else 0) =
        if event (phaseBits τ ht) τ a then
          Complex.normSq (InputStart.phase L α * runRational defect x y a.1 a.2.1 a.2.2)
        else 0
    rw [map_mul, InputStart.phase_unit L α hα, one_mul]

/-- The expanded selector and controlled transport retain the detector
    guarantees over the whole defect class and expose the native query
    and transport instruction ledgers before selecting a defect. -/
theorem full_rational_tape_detector (hn : 3 ≤ n) (flip : Vertex n → Vertex n)
    (hflip : Function.Involutive flip) (α : ℂ) (x y : ℚ) (τ : ℝ) (ht : 0 < τ)
    (htop : τ ≤ 1/16)
    (hα : (Fintype.card (Label L × (Bool × Bool)) : ℝ)*Complex.normSq α = 1) :
    let b := phaseBits τ ht
    let z : ℂ := ((x : ℝ) : ℂ)+((y : ℝ) : ℂ)*Complex.I
    let w := seedWidth n L
    let t := (program b).flatMap (controlledTransportWord w)
    let q := t.filterMap FlaggedTransport.queryDirection
    q.count .xorForward + q.count .xorInverse + 4 = 4*2^b ∧
    t.length = (24+6*w)*(2^b-1) ∧
    τ*(2 : ℝ)^b < 2*(34*(32*Real.pi)) ∧
    ∀ defect : Vertex n → Label L → Bool,
      let e := whitenedSnapshotEnergy α z (fun a : Label L => lazySlot n a.1) defect flip
      ((∃ c, coeffNorm c = 1 ∧ e c ≤ τ^2) → 2/3 ≤ observedRational defect x y τ ht) ∧
      ((∀ c, coeffNorm c = 1 → (2*τ)^2 ≤ e c) → 2/3 ≤ 1-observedRational defect x y τ ht) := by
  dsimp only
  obtain ⟨_,hb,hd⟩ := full_tape_detector hn flip hflip α (x : ℝ) (y : ℝ) τ ht htop hα
  refine ⟨controlledTransport_queries _ _, controlledTransport_length _ _, hb, fun defect => ?_⟩
  rw [observedRational_eq defect x y α τ ht htop hα]
  exact hd defect

end

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.ExecutionTape
