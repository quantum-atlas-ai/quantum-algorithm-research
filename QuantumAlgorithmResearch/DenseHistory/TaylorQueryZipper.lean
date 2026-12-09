import QuantumAlgorithmResearch.DenseHistory.TaylorQueryPattern
import QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlWhole
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Constructive known-run splitting, exact two-branch reconstruction, and a real
finite mixed-word emitter with shared unmodified query tokens. No matrix is
read by splitWord/pairWords/emit. The emitter uses the existing finite-b
controlWord on known runs, not a matrix of an entire run as one known gate.

Physical order is outer at 0, old wire i at i+1, one reusable AND at N+1.
False runs execute X outer, controlled(falseRun), X outer in chronological
order. Both X tags are emitted and paid, even for empty terminal runs.
The alphabet still has Gaussian-rational rotate tags: it is not a fixed-gate
alphabet synthesis theorem. b is real finite precision; known-run control is
approximate, with the existing Whole 4*rotationCount/2^b bound, not exact.

This bounded module proves syntax and fees, not complete controlled semantics.
sharedOracle explicitly specifies the one common old source's spectator lift.
Equality of patterns alone NEVER certifies that two old words use that same
physical source port. The uniform-r/K Taylor consumer must instantiate both
old words with this same Q; the next coherent proof must consume Whole's
strong clean-AND law and this actual spectator interpretation per shared query.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorQueryZipper

open Matrix

abbrev Tag (N : ℕ) := TaylorFiniteInstructions.Instruction N
abbrev Token (N : ℕ) := TaylorQueryInstructions.Instruction N

def query {N : ℕ} (direction : Bool) : Token N :=
  if direction then .forward else .backward

/-- One final run is retained even when there is no query. -/
inductive Runs (N : ℕ) where
  | stop (run : List (Tag N))
  | more (run : List (Tag N)) (direction : Bool) (tail : Runs N)

def prepend {N : ℕ} (g : Tag N) : Runs N → Runs N
  | .stop run => .stop (g :: run)
  | .more run d tail => .more (g :: run) d tail

def splitWord {N : ℕ} : List (Token N) → Runs N
  | [] => .stop []
  | .known g :: word => prepend g (splitWord word)
  | .forward :: word => .more [] true (splitWord word)
  | .backward :: word => .more [] false (splitWord word)

def join {N : ℕ} : Runs N → List (Token N)
  | .stop run => run.map .known
  | .more run d tail => run.map .known ++ query d :: join tail

def directions {N : ℕ} : Runs N → List Bool
  | .stop _ => []
  | .more _ d tail => d :: directions tail

theorem join_prepend {N : ℕ} (g : Tag N) (s : Runs N) :
    join (prepend g s) = .known g :: join s := by
  cases s <;> rfl

theorem directions_prepend {N : ℕ} (g : Tag N) (s : Runs N) :
    directions (prepend g s) = directions s := by cases s <;> rfl

theorem join_splitWord {N : ℕ} (word : List (Token N)) : join (splitWord word) = word := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    cases g with
    | known g => rw [splitWord, join_prepend, ih]
    | forward =>
      simpa only [splitWord, join, query, if_true, List.map_nil, List.nil_append] using
        (congrArg (List.cons TaylorQueryInstructions.Instruction.forward) ih)
    | backward =>
      simpa only [splitWord, join, query, Bool.false_eq_true, if_false, List.map_nil, List.nil_append] using
        (congrArg (List.cons TaylorQueryInstructions.Instruction.backward) ih)

theorem directions_splitWord {N : ℕ} (word : List (Token N)) :
    directions (splitWord word) = TaylorQueryPattern.pattern word := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    cases g <;> simp [splitWord, directions_prepend, directions, TaylorQueryPattern.pattern, ih]

/-- One direction is stored for each pair of aligned known runs. -/
inductive Paired (N : ℕ) where
  | stop (onTrue onFalse : List (Tag N))
  | more (onTrue onFalse : List (Tag N)) (direction : Bool) (tail : Paired N)

def trueRuns {N : ℕ} : Paired N → Runs N
  | .stop t _ => .stop t
  | .more t _ d tail => .more t d (trueRuns tail)

def falseRuns {N : ℕ} : Paired N → Runs N
  | .stop _ f => .stop f
  | .more _ f d tail => .more f d (falseRuns tail)

/-- A total finite algorithm; incompatible query patterns return none. -/
def pair {N : ℕ} : Runs N → Runs N → Option (Paired N)
  | .stop t, .stop f => some (.stop t f)
  | .more t d ts, .more f e fs =>
      if d = e then (pair ts fs).map (Paired.more t f d) else none
  | _, _ => none

def pairWords {N : ℕ} (onTrue onFalse : List (Token N)) : Option (Paired N) :=
  pair (splitWord onTrue) (splitWord onFalse)

theorem pair_complete {N : ℕ} (t f : Runs N) (h : directions t = directions f) :
    ∃ z, pair t f = some z ∧ trueRuns z = t ∧ falseRuns z = f := by
  induction t generalizing f with
  | stop tr =>
    cases f with
    | stop fr => exact ⟨.stop tr fr, rfl, rfl, rfl⟩
    | more fr e fs => simp [directions] at h
  | more tr d ts ih =>
    cases f with
    | stop fr => simp [directions] at h
    | more fr e fs =>
      have hd : d = e := (List.cons.inj h).1
      have ht : directions ts = directions fs := (List.cons.inj h).2
      subst e
      obtain ⟨z, hz, hzt, hzf⟩ := ih fs ht
      refine ⟨.more tr fr d z, ?_, ?_, ?_⟩
      · simp [pair, hz]
      · simp only [trueRuns, hzt]
      · simp only [falseRuns, hzf]

/-- Exact full old lists, hence exact known-run positions; no successful
evaluation or semantic branch law is an input. -/
theorem pairWords_complete {N : ℕ} (t f : List (Token N))
    (h : TaylorQueryPattern.pattern t = TaylorQueryPattern.pattern f) :
    ∃ z, pairWords t f = some z ∧ join (trueRuns z) = t ∧ join (falseRuns z) = f := by
  have hd : directions (splitWord t) = directions (splitWord f) := by
    rw [directions_splitWord, directions_splitWord]
    exact h
  obtain ⟨z, hz, ht, hf⟩ := pair_complete (splitWord t) (splitWord f) hd
  exact ⟨z, hz, by rw [ht, join_splitWord], by rw [hf, join_splitWord]⟩

def sharedDirections {N : ℕ} : Paired N → List Bool
  | .stop _ _ => []
  | .more _ _ d tail => d :: sharedDirections tail

def knownSize {N : ℕ} (branch : Bool) : Paired N → ℕ
  | .stop t f => if branch then t.length else f.length
  | .more t f _ tail => (if branch then t.length else f.length) + knownSize branch tail

theorem pattern_join {N : ℕ} (s : Runs N) :
    TaylorQueryPattern.pattern (join s) = directions s := by
  induction s with
  | stop run => exact TaylorQueryPattern.pattern_known run
  | more run d tail ih =>
    cases d <;> simp [join, directions, TaylorQueryPattern.pattern_append,
      TaylorQueryPattern.pattern_known, query, TaylorQueryPattern.pattern, ih]

theorem shared_true {N : ℕ} (z : Paired N) : directions (trueRuns z) = sharedDirections z := by
  induction z with
  | stop t f => rfl
  | more t f d tail ih => simp only [trueRuns, directions, sharedDirections, ih]

theorem shared_false {N : ℕ} (z : Paired N) : directions (falseRuns z) = sharedDirections z := by
  induction z with
  | stop t f => rfl
  | more t f d tail ih => simp only [falseRuns, directions, sharedDirections, ih]

/-! Real finite-b known controls, with both X gates explicitly emitted. -/

def controlledRuns {N : ℕ} (t f : List (Tag N)) (b : ℕ) : List (Tag (N + 2)) :=
  (FiniteKnownControlWord.controlWord t b ++ [.x (FiniteKnownControlWord.outer N)]) ++
    (FiniteKnownControlWord.controlWord f b ++ [.x (FiniteKnownControlWord.outer N)])

def emit {N : ℕ} (b : ℕ) : Paired N → List (Token (N + 2))
  | .stop t f => (controlledRuns t f b).map .known
  | .more t f d tail => (controlledRuns t f b).map .known ++ query d :: emit b tail

theorem controlledRuns_length {N : ℕ} (t f : List (Tag N)) (b : ℕ) :
    (controlledRuns t f b).length ≤ 31 * (t.length + f.length) + 2 := by
  have ht := FiniteKnownControlWord.controlWord_length_le t b
  have hf := FiniteKnownControlWord.controlWord_length_le f b
  simp only [controlledRuns, List.length_append, List.length_singleton]
  omega

theorem controlledRuns_legal {N : ℕ} (t f : List (Tag N)) (b : ℕ) :
    reflectionLegal ((controlledRuns t f b).map TaylorFiniteInstructions.interpret) := by
  have hx : reflectionLegal
      (([.x (FiniteKnownControlWord.outer N)] : List (Tag (N + 2))).map
        TaylorFiniteInstructions.interpret) := by
    intro g hg
    have he : g = TaylorFiniteInstructions.interpret (.x (FiniteKnownControlWord.outer N)) := by
      simpa only [List.map_singleton, List.mem_singleton] using hg
    subst g
    change PauliX ∈ Matrix.unitaryGroup Bool ℂ
    exact pauliX_unitary
  simp only [controlledRuns, List.map_append, reflectionLegal_append]
  exact ⟨⟨FiniteKnownControlWord.controlWord_legal t b, hx⟩,
    ⟨FiniteKnownControlWord.controlWord_legal f b, hx⟩⟩

private theorem legal_append {N : ℕ} (u v : List (Token N))
    (hu : TaylorQueryInstructions.Legal u) (hv : TaylorQueryInstructions.Legal v) :
    TaylorQueryInstructions.Legal (u ++ v) := by
  intro g hg
  exact (List.mem_append.mp hg).elim (hu g) (hv g)

theorem emit_legal {N : ℕ} (z : Paired N) (b : ℕ) : TaylorQueryInstructions.Legal (emit b z) := by
  induction z with
  | stop t f => exact TaylorQueryInstructions.legal_known _ (controlledRuns_legal t f b)
  | more t f d tail ih =>
    apply legal_append _ _ (TaylorQueryInstructions.legal_known _ (controlledRuns_legal t f b))
    intro g hg
    rcases List.mem_cons.mp hg with hg | hg
    · subst g
      cases d <;> trivial
    · exact ih g hg

theorem emit_pattern {N : ℕ} (z : Paired N) (b : ℕ) :
    TaylorQueryPattern.pattern (emit b z) = sharedDirections z := by
  induction z with
  | stop t f => exact TaylorQueryPattern.pattern_known _
  | more t f d tail ih =>
    cases d <;> simp [emit, sharedDirections, TaylorQueryPattern.pattern_append,
      TaylorQueryPattern.pattern_known, query, TaylorQueryPattern.pattern, ih]

private theorem known_gateCount {N : ℕ} (word : List (Tag N)) :
    TaylorQueryInstructions.gateCount (word.map .known) = word.length := by
  induction word with
  | nil => rfl
  | cons g word ih => simpa only [List.map_cons, TaylorQueryInstructions.gateCount,
      List.length_cons] using congrArg (fun n => n + 1) ih

theorem true_knownSize {N : ℕ} (z : Paired N) :
    TaylorQueryInstructions.gateCount (join (trueRuns z)) = knownSize true z := by
  induction z with
  | stop t f => simpa only [join, trueRuns, knownSize, if_true] using known_gateCount t
  | more t f d tail ih =>
    cases d <;> simp [join, trueRuns, knownSize, TaylorQueryInstructions.gateCount_append,
      known_gateCount, query, TaylorQueryInstructions.gateCount, ih]

theorem false_knownSize {N : ℕ} (z : Paired N) :
    TaylorQueryInstructions.gateCount (join (falseRuns z)) = knownSize false z := by
  induction z with
  | stop t f => simpa only [join, falseRuns, knownSize, Bool.false_eq_true, if_false] using known_gateCount f
  | more t f d tail ih =>
    cases d <;> simp [join, falseRuns, knownSize, TaylorQueryInstructions.gateCount_append,
      known_gateCount, query, TaylorQueryInstructions.gateCount, ih]

theorem emit_gate_bound {N : ℕ} (z : Paired N) (b : ℕ) :
    TaylorQueryInstructions.gateCount (emit b z) ≤
      31 * (knownSize true z + knownSize false z) + 2 * ((sharedDirections z).length + 1) := by
  induction z with
  | stop t f =>
    simpa only [emit, known_gateCount, knownSize, if_true, Bool.false_eq_true, if_false,
      sharedDirections, List.length_nil] using controlledRuns_length t f b
  | more t f d tail ih =>
    have hr := controlledRuns_length t f b
    cases d <;>
      simp only [emit, TaylorQueryInstructions.gateCount_append, known_gateCount, query,
        if_true, Bool.false_eq_true, if_false, TaylorQueryInstructions.gateCount,
        knownSize, sharedDirections, List.length_cons] <;> omega

theorem pattern_length {N : ℕ} (word : List (Token N)) :
    (TaylorQueryPattern.pattern word).length = TaylorQueryInstructions.queryCount word := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    cases g <;>
      simp only [TaylorQueryPattern.pattern, List.length_cons, TaylorQueryInstructions.queryCount,
        TaylorQueryInstructions.forwardCount, TaylorQueryInstructions.backwardCount] at ih ⊢ <;> omega

/-- Every shared direction is one paid token; no outer control is placed on it. -/
theorem emit_queries {N : ℕ} (z : Paired N) (b : ℕ) :
    TaylorQueryInstructions.queryCount (emit b z) = (sharedDirections z).length := by
  rw [← pattern_length, emit_pattern]

theorem emit_true_pattern {N : ℕ} (z : Paired N) (b : ℕ) :
    TaylorQueryPattern.pattern (emit b z) = TaylorQueryPattern.pattern (join (trueRuns z)) := by
  rw [emit_pattern, pattern_join, shared_true]

theorem emit_false_pattern {N : ℕ} (z : Paired N) (b : ℕ) :
    TaylorQueryPattern.pattern (emit b z) = TaylorQueryPattern.pattern (join (falseRuns z)) := by
  rw [emit_pattern, pattern_join, shared_false]

/-- Actual finite compiler result; incompatibility is reported, not padded
with an uncontrolled or differently directed query. -/
def produce {N : ℕ} (t f : List (Token N)) (b : ℕ) : Option (List (Token (N + 2))) :=
  (pairWords t f).map (emit b)

theorem produce_spec {N : ℕ} (t f : List (Token N)) (b : ℕ)
    (h : TaylorQueryPattern.pattern t = TaylorQueryPattern.pattern f) :
    ∃ word, produce t f b = some word ∧ TaylorQueryInstructions.Legal word ∧
      TaylorQueryPattern.pattern word = TaylorQueryPattern.pattern t ∧
      TaylorQueryInstructions.queryCount word = TaylorQueryInstructions.queryCount t ∧
      TaylorQueryInstructions.gateCount word ≤
        31 * (TaylorQueryInstructions.gateCount t + TaylorQueryInstructions.gateCount f) +
          2 * (TaylorQueryInstructions.queryCount t + 1) := by
  obtain ⟨z, hz, ht, hf⟩ := pairWords_complete t f h
  have hp : TaylorQueryPattern.pattern (emit b z) = TaylorQueryPattern.pattern t :=
    (emit_true_pattern z b).trans (congrArg TaylorQueryPattern.pattern ht)
  have hq : TaylorQueryInstructions.queryCount (emit b z) = TaylorQueryInstructions.queryCount t := by
    simpa only [pattern_length] using congrArg List.length hp
  have hkt : knownSize true z = TaylorQueryInstructions.gateCount t :=
    (true_knownSize z).symm.trans (congrArg TaylorQueryInstructions.gateCount ht)
  have hkf : knownSize false z = TaylorQueryInstructions.gateCount f :=
    (false_knownSize z).symm.trans (congrArg TaylorQueryInstructions.gateCount hf)
  have hd : (sharedDirections z).length = TaylorQueryInstructions.queryCount t :=
    (emit_queries z b).symm.trans hq
  have hg := emit_gate_bound z b
  rw [hkt, hkf, hd] at hg
  exact ⟨emit b z, by simp [produce, hz], emit_legal z b, hp, hq, hg⟩

/-- Proof-side interpretation of the SAME old Q on wires i+1; outer and last
AND are spectators. This does not read Q during the emitted-word constructor,
manufacture a controlled unknown Q, or identify distinct source ports. -/
noncomputable def sharedOracle {N : ℕ} (Q : Matrix (Reg N) (Reg N) ℂ) :
    Matrix (Reg (N + 2)) (Reg (N + 2)) ℂ :=
  TaylorQueryPrefixLift.matrixLift (N + 1) 1
    (relabelGate (FinitePauliControlPrefix.readEquiv N).symm (parallelOracle (J := Bool) Q))

/-! Exact residual scope: pairWords_complete proves lossless reconstruction of
both original finite lists; emit has actual finite controlled-run tags, shared
query pattern, and the full 31*(Gtrue+Gfalse)+2*(Q+1) known-tag upper ledger.
No coherent semantics, rotation-error sum, or source-port equality theorem is
claimed for emit yet. The next proof must use Whole.controlWord_intertwining
and its finite-b referenceWord_error, transport false runs through the paid
X gates, prove sharedOracle's complete action on the same cleanFrame N, and
telescope their product. Only the new last AND starts clean; all old work and
outer/data coherence must remain arbitrary. A uniform Taylor r/K adapter must
also verify its common old Q/port, in addition to the actual pattern equality
already available from TaylorQueryPattern.
The Gaussian-rational rotate alphabet and finite-b emission are retained;
31 is an emitted-tag bound, not a bound on synthesis into a fixed alphabet. -/

end QuantumAlgorithmResearch.DenseHistory.TaylorQueryZipper
