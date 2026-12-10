module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.ClockNative
public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.InputReflection
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!

Flatten the whole detector schedule, including the arithmetic in
input reflection, into one addressed circuit word. Query letters
and local primitives carry separate tags for direct accounting.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.NativeWord

open ExecutionTape
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum (LocalQFTGate)
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.FixedGateSynthesis
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.MiddleWindowFixedWord

inductive Gate (w : ℕ)
  | clock {width : ℕ} (gate : LocalQFTGate width)
  | start (gate : PreparationNative.PreparedOpcode)
  | selector (clock : ℕ) (gate : PreparationNative.PreparedOpcode)
  | transport (clock : ℕ) (gate : FlaggedTransport.Gate w)
  | phase (clock : ℕ) (gate : PhaseMark.Gate)
  | input (clock : ℕ) (gate : InputReflection.Opcode)

def Gate.query {w : ℕ} : Gate w → Option DeviceXor.Gate
  | .transport _ g => FlaggedTransport.queryDirection g
  | _ => none

def Gate.fixedClock {w : ℕ} : Gate w → Prop
  | .clock g => IsFixedPrim g
  | _ => True

def markWord (marks : List (List PrefixControl.Condition × PhaseMark.Phase)) : List PhaseMark.Gate :=
  marks.flatMap fun (cs,p) => PhaseMark.compile cs p

/-- The paid primitive addresses keep their scope under each clock
    wire. This lowering never inspects or simulates the device. -/
def lower (S : MiddleWindowSynthesizer) (rotations : PreparationNative.RotationWords)
    (b w L prec : ℕ) (x y : ℚ) : Step → List (Gate w)
  | .clock g =>
    match ClockNative.localize b g with
    | none => []
    | some G => (nextSegment S b G prec).word.map .clock
  | .prepare i => (PreparationNative.emitSelector rotations x y).map (.selector i)
  | .select i adjoint raw =>
    (FlaggedTransport.compile w selectConditions raw).map (.transport i) ++
      (markWord (selectMarks x y adjoint)).map (.phase i)
  | .reflectOutput i => (markWord outputMarks).map (.phase i)
  | .reflectInput i => (InputReflection.nativeWord rotations w L).map (.input i)

/-- The seed initializer and every subsequent instruction share one
    ordered circuit, with queries retained in execution order. -/
def emit (S : MiddleWindowSynthesizer) (rotations : PreparationNative.RotationWords)
    (b n L prec : ℕ) (x y : ℚ) : List (Gate (LCUWalk.seedWidth n L)) :=
  (InputStart.nativeWord rotations n L).map Gate.start ++
    (ExecutionTape.program b).flatMap (lower S rotations b (LCUWalk.seedWidth n L) L prec x y)

private theorem map_query_clock {w r : ℕ} (l : List (LocalQFTGate r)) :
    ((l.map (Gate.clock (w := w))).filterMap Gate.query) = [] := by
  induction l with
  | nil => rfl
  | cons g l ih => exact ih

private theorem map_query_transport {w : ℕ} (i : ℕ) (l : List (FlaggedTransport.Gate w)) :
    ((l.map (Gate.transport i)).filterMap Gate.query) = l.filterMap FlaggedTransport.queryDirection := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    simp only [List.map_cons,List.filterMap_cons,Gate.query]
    rw [ih]

private theorem lower_queries (S : MiddleWindowSynthesizer) (r : PreparationNative.RotationWords)
    (b w L p : ℕ) (x y : ℚ) (g : Step) :
    (lower S r b w L p x y g).filterMap Gate.query =
      (controlledTransportWord w g).filterMap FlaggedTransport.queryDirection := by
  cases g with
  | clock g =>
    cases h : ClockNative.localize b g with
    | none => simp [lower,h,controlledTransportWord]
    | some j =>
      simp only [lower,h,controlledTransportWord,List.filterMap_nil]
      exact map_query_clock _
  | prepare i => simp [lower,controlledTransportWord,Gate.query]
  | select i adj raw =>
    simp only [lower,List.filterMap_append,controlledTransportWord,map_query_transport]
    have he : ((markWord (selectMarks x y adj)).map (Gate.phase (w := w) i)).filterMap
        Gate.query = [] := by simp [Gate.query]
    rw [he,List.append_nil]
  | reflectOutput i => simp [lower,controlledTransportWord,Gate.query]
  | reflectInput i => simp [lower,controlledTransportWord,Gate.query]

/-- The query count is extracted from the whole emitted word and
    holds uniformly before choosing the device. -/
theorem emit_queries (S : MiddleWindowSynthesizer) (r : PreparationNative.RotationWords)
    (b n L p : ℕ) (x y : ℚ) :
    let q := (emit S r b n L p x y).filterMap Gate.query
    q.count .xorForward+q.count .xorInverse+4 = 4*2^b := by
  have he (w : ℕ) (l : List Step) :
      (l.flatMap (lower S r b w L p x y)).filterMap Gate.query =
        (l.flatMap (controlledTransportWord w)).filterMap FlaggedTransport.queryDirection := by
    induction l with
    | nil => rfl
    | cons g l ih =>
      simp only [List.flatMap_cons,List.filterMap_append,lower_queries,ih]
  have hs (l : List PreparationNative.PreparedOpcode) (w : ℕ) :
      (l.map (Gate.start (w := w))).filterMap Gate.query = [] := by simp [Gate.query]
  simpa only [emit,List.filterMap_append,hs,List.nil_append,he] using
    controlledTransport_queries b (LCUWalk.seedWidth n L)

def basicGateCount {w : ℕ} (word : List (Gate w)) : ℕ :=
  word.countP (fun g => g.query.isNone)

private theorem counts_partition {w : ℕ} (word : List (Gate w)) :
    basicGateCount word + (word.filterMap Gate.query).length = word.length := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    cases h : g.query <;> simp [basicGateCount,h] at ih ⊢ <;> omega

private theorem query_letters {w : ℕ} (word : List (Gate w)) :
    let q := word.filterMap Gate.query
    q.length = q.count .xorForward+q.count .xorInverse := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    have hn : g.query ≠ some .swapWords := by
      cases g with
      | transport _ t =>
        cases t with
        | query inv _ => cases inv <;> simp [Gate.query,FlaggedTransport.queryDirection]
        | flag _ => simp [Gate.query,FlaggedTransport.queryDirection]
        | toffoli _ _ _ => simp [Gate.query,FlaggedTransport.queryDirection]
      | clock _ | start _ | selector _ _ | phase _ _ | input _ _ => simp [Gate.query]
    cases h : g.query with
    | none => simpa only [List.filterMap_cons_none h] using ih
    | some q =>
      cases q with
      | swapWords => exact (hn h).elim
      | xorForward | xorInverse => simp [h]; omega

/-- The flattened word's basic gate and query ledgers partition
    the emitted instructions exactly. -/
theorem emit_paid_counts (S : MiddleWindowSynthesizer) (r : PreparationNative.RotationWords)
    (b n L p : ℕ) (x y : ℚ) :
    let word := emit S r b n L p x y
    (word.filterMap Gate.query).length = 4*(2^b-1) ∧
      basicGateCount word+4*(2^b-1) = word.length := by
  let word := emit S r b n L p x y
  have hf := emit_queries S r b n L p x y
  have hs := query_letters word
  have hpos : 1 ≤ (2 : ℕ)^b := Nat.one_le_pow' _ 1
  have hq : (word.filterMap Gate.query).length = 4*(2^b-1) := by
    change (word.filterMap Gate.query).count .xorForward+
      (word.filterMap Gate.query).count .xorInverse+4 = 4*2^b at hf
    dsimp only at hs
    omega
  refine ⟨hq,?_⟩
  rw [← hq]
  exact counts_partition word

/-- The only opcode whose parameters could represent a variable
    rotation is checked against the fixed clock vocabulary. -/
theorem fixed_clock_word (S : ScalarPhaseSynthesizer) (r : PreparationNative.RotationWords)
    (b n L p : ℕ) (hp : 1 ≤ p) (x y : ℚ) (g : Gate (LCUWalk.seedWidth n L))
    (hg : g ∈ emit (transportSynth S) r b n L p x y) : g.fixedClock := by
  simp only [emit,List.mem_append] at hg
  rcases hg with hstart | hstep
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hstart
    trivial
  · obtain ⟨step,_,hn⟩ := List.mem_flatMap.mp hstep
    cases step with
    | clock j =>
      cases h : ClockNative.localize b j with
      | none => simp [lower,h] at hn
      | some G =>
        simp only [lower,h] at hn
        obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hn
        exact (transported_segment_accepted_of_positive_precision S b G p hp).2.1 f hf
    | prepare i =>
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hn
      trivial
    | select i adj raw =>
      simp only [lower,List.mem_append] at hn
      rcases hn with h | h
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
        trivial
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
        trivial
    | reflectInput i =>
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hn
      trivial
    | reflectOutput i =>
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hn
      trivial

private theorem input_mark_bound (x y : ℚ) (adjoint : Bool) :
    (markWord (selectMarks x y adjoint)).length ≤ 33 := by
  by_cases hx : 0 ≤ x <;>
    simp [markWord,selectMarks,hx,PhaseMark.compile_length,labelConditions]

private theorem output_mark_length : (markWord outputMarks).length = 16 := by
  simp [markWord,outputMarks,selectConditions,labelConditions,PhaseMark.compile_length]

def reflectionBudget (w L units : ℕ) : ℕ :=
  let d := InputReflection.labelWidth L
  248*w^2+110*w+151+2*d+d*(d+1)*(2*d+max 1 units)+4*(33+14*(8+max 1 units))

/-- Allocate a clock and its auxiliary, the selector, the four
    arithmetic banks with shared work, the XOR destination, and
    one reusable prefix bank. -/
def spaceBudget (b w L : ℕ) : ℕ :=
  b+1+3+SeedConversion.workspace w+w+max w (InputReflection.labelWidth L+5)

/-- The public allocation is quadratic in the packed seed width. -/
theorem space_allocation (b w L : ℕ) (h : InputReflection.labelWidth L ≤ w) :
    spaceBudget b w L ≤ b+20*w^2+12*w+11 := by
  have hh := (SeedConversion.conversion_ledger w).2
  have hm : max w (InputReflection.labelWidth L+5) ≤ w+5 := max_le (by omega) (by omega)
  unfold spaceBudget
  omega

/-- Every nonempty grid has room for the decompressed label bits
    in its packed-width arithmetic bank. -/
theorem seed_space (b n L : ℕ) (hn : 0 < n) :
    let w := LCUWalk.seedWidth n L
    spaceBudget b w L ≤ b+20*w^2+12*w+11 := by
  apply space_allocation
  apply Nat.clog_mono_right
  have hh : 1 ≤ n*n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hn.ne' hn.ne')
  exact (Nat.one_mul _).symm.trans_le (Nat.mul_le_mul_right _ hh)

private theorem lower_reflection (S : MiddleWindowSynthesizer)
    (r : PreparationNative.RotationWords) (b w L p units : ℕ) (x y : ℚ) (i : ℕ)
    (hs : |(x : ℝ)|+|(y : ℝ)| ≤ 3)
    (hr : ∀ q rev, 0 ≤ q → q ≤ 1 → (r q rev).length ≤ units) :
    ((ExecutionTape.lower (.reflection i)).flatMap (lower S r b w L p x y)).length ≤
      reflectionBudget w L units := by
  have hprep := PreparationNative.selector_native_length r units x y hs hr
  have hinput := InputReflection.nativeWord_length r w L units hr
  have hf : (FlaggedTransport.compile w selectConditions DeviceXor.forward).length = 12+3*w := by
    simp [FlaggedTransport.compile_length, selectConditions,labelConditions,DeviceXor.forward]
  have hb : (FlaggedTransport.compile w selectConditions DeviceXor.backward).length = 12+3*w := by
    simp [FlaggedTransport.compile_length, selectConditions,labelConditions,DeviceXor.backward]
  have hpf := input_mark_bound x y false
  have hpb := input_mark_bound x y true
  simp only [ExecutionTape.lower,List.flatMap_cons,List.flatMap_nil,List.append_nil,lower,
    List.length_append,List.length_map,output_mark_length,hf,hb,reflectionBudget]
  dsimp only at hinput
  omega

private theorem lower_clock (S : MiddleWindowSynthesizer)
    (r : PreparationNative.RotationWords) (b w L p : ℕ) (x y : ℚ) (l : List InverseFourier.Gate) :
    ((((l.map ClockCircuit.Instruction.clock).flatMap ExecutionTape.lower).flatMap
      (lower S r b w L p x y))).length =
      ((l.filterMap (ClockNative.localize b)).map (fun g => (nextSegment S b g p).word.length)).sum := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    cases h : ClockNative.localize b g <;>
      simp [ExecutionTape.lower,lower,h,ih]

/-- Gate and query length of the actual flattened word. The clock
    term can be replaced by the public polynomial clock bound. -/
theorem emit_length (S : ScalarPhaseSynthesizer) (r : PreparationNative.RotationWords)
    (b n L p units : ℕ) (x y : ℚ) (hs : |(x : ℝ)|+|(y : ℝ)| ≤ 3)
    (hr : ∀ q rev, 0 ≤ q → q ≤ 1 → (r q rev).length ≤ units) :
    let w := LCUWalk.seedWidth n L
    let clock := ((ClockNative.segments S b p).map (fun a => a.word.length)).sum
    2*(emit (transportSynth S) r b n L p x y).length ≤
      w*(w+1)*(2*w+max 1 units)+10+
        2*(clock+reflectionBudget w L units*(2^b-1)) := by
  let w := LCUWalk.seedWidth n L
  have hstart := InputStart.nativeWord_length r n L units hr
  let B := reflectionBudget w L units
  have hwalk (l : List ℕ) :
      ((((l.map ClockCircuit.Instruction.reflection).flatMap ExecutionTape.lower).flatMap
        (lower (transportSynth S) r b w L p x y))).length ≤ B*l.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have h := lower_reflection (transportSynth S) r b w L p units x y i hs hr
      simp only [List.map_cons,List.flatMap_cons,List.flatMap_append,List.length_append,
        List.length_cons,Nat.mul_add,Nat.mul_one]
      exact (Nat.add_le_add h ih).trans_eq (Nat.add_comm _ _)
  have hc : (FourierOutcome.controls b).length = 2^b-1 := by
    have h := FourierOutcome.controls_length b
    omega
  have hW := hwalk (FourierOutcome.controls b)
  rw [hc] at hW
  have hz :
      (((FourierOutcome.preparation b ++ InverseFourier.tape b).filterMap (ClockNative.localize b)).map
        (fun g => (nextSegment (transportSynth S) b g p).word.length)).sum =
      ((ClockNative.segments S b p).map (fun a => a.word.length)).sum := by
    simp only [ClockNative.segments,ClockNative.clockCodes_eq,List.map_map,Function.comp_def]
  simp only [List.filterMap_append,List.map_append,List.sum_append] at hz
  dsimp only at hstart ⊢
  simp only [emit,ExecutionTape.program,ClockCircuit.program,List.flatMap_append,List.length_append,
    List.length_map,lower_clock]
  change _ ≤ w*(w+1)*(2*w+max 1 units)+10+2*(_+B*(2^b-1))
  dsimp only [w,B] at hW ⊢
  omega

/-- Public word length bound with both synthesis constants chosen
    before the grid, precision, frequency or hidden defect. -/
theorem uniform_circuit_counts :
    ∃ (S : ScalarPhaseSynthesizer) (clockC rotationC : ℕ), ∀ p : ℕ, 1 ≤ p →
      ∃ r : PreparationNative.RotationWords,
      ∀ b n L (x y : ℚ), |(x : ℝ)|+|(y : ℝ)| ≤ 3 →
        let w := LCUWalk.seedWidth n L
        let U := rotationC*(p+1)^4
        let word := emit (transportSynth S) r b n L p x y
        let q := word.filterMap Gate.query
        q.count .xorForward+q.count .xorInverse+4 = 4*2^b ∧
        2*word.length ≤ w*(w+1)*(2*w+max 1 U)+10+
          b*(b+3)*(22+clockC*(2*(p+1))^4)+2*reflectionBudget w L U*(2^b-1) := by
  obtain ⟨S,K,hK⟩ := ClockNative.uniform_clock_synthesis
  obtain ⟨C,hC⟩ := PreparationNative.uniform_rotation_words
  refine ⟨S,K,C,fun p hp => ?_⟩
  obtain ⟨r,hr⟩ := hC p
  refine ⟨r,fun b n L x y hs => ⟨emit_queries _ r b n L p x y,?_⟩⟩
  have hl := emit_length S r b n L p _ x y hs (fun q v h₁ h₂ => (hr q v h₁ h₂).2)
  have hc := (hK b p hp).2
  have hmul (a g m : ℕ) : 2*(a+g*m) = 2*a+2*g*m := by ring
  dsimp only at hl ⊢
  rw [hmul] at hl
  omega

/-- One start tree and two passages through each reflection's label
    tree, plus the eight seven-rotation selector traversals. -/
def rotationBudget (b w L : ℕ) : ℕ :=
  let d := InputReflection.labelWidth L
  w*(w+1)+(56+d*(d+1))*(2^b-1)

/-- A logical preparation visit needs at most one approximation per
    request. Both the forward and adjoint visits are retained. -/
noncomputable def preparationRequests (L : ℕ) (x y : ℚ) : Step → ℕ
  | .prepare _ => 2*(PreparedReflection.selectorWord x y).length
  | .reflectInput _ =>
    2*(TreePreparation.emit (TreePreparation.rangeTree (InputReflection.labelWidth L)
      (InputReflection.labelSize L))).length
  | _ => 0

/-- The clock schedule and seed initializer account for every
    potentially approximated preparation request. -/
theorem preparation_requests (b n L : ℕ) (x y : ℚ) :
    let w := LCUWalk.seedWidth n L
    (TreePreparation.emit (TreePreparation.rangeTree w (InputStart.SeedSize n L))).length +
      ((ExecutionTape.program b).map (preparationRequests L x y)).sum ≤ rotationBudget b w L := by
  let d := InputReflection.labelWidth L
  let w := LCUWalk.seedWidth n L
  let D := 56+d*(d+1)
  have hs := TreePreparation.range_length w (InputStart.SeedSize n L)
  have hr := TreePreparation.range_length d (InputReflection.labelSize L)
  have hb (i : ℕ) : ((ExecutionTape.lower (.reflection i)).map (preparationRequests L x y)).sum ≤ D := by
    simp only [ExecutionTape.lower,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      preparationRequests,PreparedReflection.selector_length]
    change _ ≤ 56+d*(d+1)
    dsimp only [d] at hr ⊢
    omega
  have hc (l : List InverseFourier.Gate) :
      (((l.map ClockCircuit.Instruction.clock).flatMap ExecutionTape.lower).map
        (preparationRequests L x y)).sum = 0 := by
    induction l with
    | nil => rfl
    | cons i l ih => simpa [ExecutionTape.lower,preparationRequests] using ih
  have hw (l : List ℕ) :
      (((l.map ClockCircuit.Instruction.reflection).flatMap ExecutionTape.lower).map
        (preparationRequests L x y)).sum ≤ D*l.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons,List.flatMap_cons,List.map_append,List.sum_append,List.length_cons,
        Nat.mul_add,Nat.mul_one]
      exact (Nat.add_le_add (hb i) ih).trans_eq (Nat.add_comm _ _)
  have he : (FourierOutcome.controls b).length = 2^b-1 := by
    have h := FourierOutcome.controls_length b
    omega
  have hh := hw (FourierOutcome.controls b)
  rw [he] at hh
  simp only [ExecutionTape.program,ClockCircuit.program,List.flatMap_append,List.map_append,
    List.sum_append,hc,add_zero,zero_add]
  change _ ≤ w*(w+1)+D*(2^b-1)
  dsimp only [w] at hs ⊢
  omega

/-- Allocate precision once, from public widths and walk length. -/
def precision (b w L : ℕ) : ℕ :=
  ClockNative.precision b+Nat.clog 2 (rotationBudget b w L+1)

/-- The mathematical budget for clock approximations and three
    dyadic mesh units per rotation is below the state-error allowance. -/
theorem precision_budget (b w L : ℕ) :
    ((ClockNative.clockCodes b).length : ℝ) * tolerance (ClockNative.precision b) +
      (rotationBudget b w L : ℝ) * (3*tolerance (precision b w L)) ≤ 1/24 := by
  let R := rotationBudget b w L
  let k := Nat.clog 2 (R+1)
  have hnat : R ≤ 2^k := (Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)
  have hR : (R : ℝ) ≤ (2 : ℝ)^k := by exact_mod_cast hnat
  have htail : (R : ℝ)*((2 : ℝ)⁻¹)^k ≤ 1 := by
    rw [inv_pow,← div_eq_mul_inv,div_le_one (by positivity)]
    exact hR
  have hsmall : ((2 : ℝ)⁻¹)^(ClockNative.precision b) ≤ 1/256 := by
    rw [ClockNative.precision,pow_add]
    have h := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ ≤ 1) (n := 2*b)
    norm_num at ⊢
    linarith
  have hn : (0 : ℝ) ≤ ((2 : ℝ)⁻¹)^(ClockNative.precision b) := by positivity
  have hh : (R : ℝ)*(3*tolerance (precision b w L)) ≤ 3/256 := by
    change (R : ℝ)*(3*((2 : ℝ)⁻¹)^(ClockNative.precision b+k)) ≤ _
    rw [pow_add]
    calc
      _ = 3*(((2 : ℝ)⁻¹)^(ClockNative.precision b))*((R : ℝ)*((2 : ℝ)⁻¹)^k) := by ring
      _ ≤ 3*(((2 : ℝ)⁻¹)^(ClockNative.precision b))*1 :=
        mul_le_mul_of_nonneg_left htail (by positivity)
      _ ≤ _ := by linarith
  linarith [ClockNative.clock_error_budget b]

/-- Clock and preparation words can use the same public precision. -/
theorem common_precision_budget (b w L : ℕ) :
    ((ClockNative.clockCodes b).length : ℝ)*tolerance (precision b w L) +
      (rotationBudget b w L : ℝ)*(3*tolerance (precision b w L)) ≤ 1/24 := by
  have h : tolerance (precision b w L) ≤ tolerance (ClockNative.precision b) := by
    rw [precision,tolerance,tolerance,pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hn : (0 : ℝ) ≤ ((ClockNative.clockCodes b).length : ℝ) := Nat.cast_nonneg _
  refine (add_le_add_left (mul_le_mul_of_nonneg_left h hn) _).trans ?_
  exact precision_budget b w L

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.NativeWord
