module

public import QuantumAlgorithmResearch.QlsParallelDepth.ControlledRead
public import QuantumAlgorithmResearch.QlsParallelDepth.ControlWord
public import QuantumAlgorithmResearch.QlsParallelDepth.BellBank

/-!

The same physical prefix controls ordinary gates, original location and
value queries, and the explicit inverse walk. A shared tape can surround
the SELECT body with a computed guard and with guarded Bell bridges.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.SignedSelect

open PhysicalTape

/-- Physical scratch wires may be reused between serial controlled
instructions. Address ports remain the ones of the original instruction. -/
structure ControlPort (n aw vw : ℕ) where
  flag : Fin n
  phase : Fin n
  location : Register n aw
  value : Register n vw

/-- Every case emits the concrete control routine for its opcode. -/
def instruction {n aw slots vw : ℕ} (c : ControlPort n aw vw) :
    Op n aw slots vw → Tape n aw slots vw
  | .gate g => serial (ControlWord.gate c.flag c.phase g)
  | .query (.row i j t) => ControlledRead.location false i j c.flag c.location t
  | .query (.col i j t) => ControlledRead.location true i j c.flag c.location t
  | .query (.value i j t) => ControlledRead.value i j c.flag c.value t

/-- An original serial word is coherently enabled by the indicated
flag. Each controlled query emits a read, a local copy, and a read. -/
def enabled {n aw slots vw : ℕ} (c : ControlPort n aw vw) (word : List (Op n aw slots vw)) :
    Tape n aw slots vw :=
  word.flatMap (instruction c)

/-- The negative direction is obtained from the adjoint of the same
walk word, so query operands and their count survive the reversal. -/
def both {n aw slots vw : ℕ} (fwd rev : ControlPort n aw vw) (word : List (Op n aw slots vw)) :
    Tape n aw slots vw :=
  enabled fwd word ++ enabled rev (word.reverse.map Op.inverse)

theorem instruction_gates {n aw slots vw : ℕ} (c : ControlPort n aw vw)
    (op : Op n aw slots vw) :
    (PhysicalTape.resources (instruction c op)).1 =
      match op with
      | .gate g => ControlWord.gateCost g
      | .query (.row ..) | .query (.col ..) => 15 * aw
      | .query (.value ..) => 15 * vw := by
  cases op with
  | gate g => simp [instruction, serial_resources, ControlWord.gate_length]
  | query r =>
    cases r <;> simp [instruction, ControlledRead.location, ControlledRead.value,
      ControlledRead.resources]

theorem instruction_queries {n aw slots vw : ℕ} (c : ControlPort n aw vw)
    (op : Op n aw slots vw) :
    (PhysicalTape.resources (instruction c op)).2.1 = 2 * op.units.2 := by
  cases op with
  | gate g => simp [instruction, Op.units, serial_resources]
  | query r =>
    cases r <;> simp [instruction, ControlledRead.location, ControlledRead.value,
      ControlledRead.resources, Op.units]

theorem enabled_queries {n aw slots vw : ℕ} (c : ControlPort n aw vw) (word : List (Op n aw slots vw)) :
    (PhysicalTape.resources (enabled c word)).2.1 = 2 * (word.map (fun op => op.units.2)).sum := by
  induction word with
  | nil => rfl
  | cons op tail ih =>
    change (PhysicalTape.resources (instruction c op ++ enabled c tail)).2.1 = _
    simp [resources_append, instruction_queries, ih, Nat.mul_add]

theorem both_queries {n aw slots vw : ℕ} (fwd rev : ControlPort n aw vw)
    (word : List (Op n aw slots vw)) :
    (PhysicalTape.resources (both fwd rev word)).2.1 = 4 * (word.map (fun op => op.units.2)).sum := by
  have hh (op : Op n aw slots vw) : op.inverse.units.2 = op.units.2 := by cases op <;> rfl
  simp [both, resources_append, enabled_queries, List.map_map, Function.comp_def, hh]
  omega

/-- The fixed gates in a controlled instruction have the intended
action when read back from the common tape, including on an inactive
control with arbitrary destination data. -/
theorem gate_action {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (c : ControlPort n aw vw) (g : FixedGates.Gate n)
    (h : ControlWord.Legal c.flag c.phase g) (x : Reg n) (hx : x c.phase = false) :
    PhysicalTape.run D (instruction c (.gate g)) (Ket x) =
      if x c.flag then ApplyGate ((Op.gate (aw := aw) (slots := slots) (vw := vw) g).matrix D) (Ket x)
      else Ket x := by
  rw [instruction, run_serial, ControlWord.gate_correct _ _ _ h x hx]
  rfl


/-- The scratch prepared for a controlled read is disjoint from both
address ports and from the caller's answer. -/
def ReadPorts {n r a w : ℕ} (i : Register n r) (j : Register n a) (c : Fin n)
    (s t : Register n w) : Prop :=
  PortsDisjoint i j s ∧ PortsDisjoint i j t ∧
  c ∉ Set.range s ∧ c ∉ Set.range t ∧ Disjoint (Set.range s) (Set.range t)

def Admissible {n aw slots vw : ℕ} (c : ControlPort n aw vw) : Op n aw slots vw → Prop
  | .gate g => ControlWord.Legal c.flag c.phase g
  | .query (.row i j t) | .query (.col i j t) => ReadPorts i j c.flag c.location t
  | .query (.value i j t) => ReadPorts i j c.flag c.value t

/-- The scratch wires are physical input bits initialized to zero.
Only the phase case or the addressed query case uses them. -/
def Clean {n aw vw : ℕ} (c : ControlPort n aw vw) (x : Reg n) : Prop :=
  x c.phase = false ∧ (∀ i, x (c.location i) = false) ∧ (∀ i, x (c.value i) = false)

private theorem toggle_zero {n w : ℕ} (t : Register n w) (x : Reg n) :
    toggle t 0 x = x := by
  funext i
  by_cases h : i ∈ Set.range t
  · obtain ⟨j, rfl⟩ := h
    rw [toggle_at]
    simp
  · exact toggle_off t 0 x i h

/-- The emitters for controlled gates and for all three original
read directions have one exact basis-column specification. -/
theorem instruction_correct {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (c : ControlPort n aw vw) (op : Op n aw slots vw)
    (h : Admissible c op) (x : Reg n) (hx : Clean c x) :
    PhysicalTape.run D (instruction c op) (Ket x) =
      if x c.flag then ApplyGate (op.matrix D) (Ket x) else Ket x := by
  cases op with
  | gate g => exact gate_action D c g h x hx.1
  | query q =>
    cases q with
    | row i j t =>
      obtain ⟨hs, ht, hc, hc', hst⟩ := h
      rw [instruction, ControlledRead.location_correct D false i j c.flag c.location t
        hs ht hc hc' hst x hx.2.1]
      by_cases hf : x c.flag = true
      · rw [ite_eq_left hf, ite_eq_left hf]
        exact (applyGate_permMatrix_ket ((Read.row i j t).involutive D ht) x).symm
      · rw [ite_eq_right hf, ite_eq_right hf, toggle_zero]
    | col i j t =>
      obtain ⟨hs, ht, hc, hc', hst⟩ := h
      rw [instruction, ControlledRead.location_correct D true i j c.flag c.location t
        hs ht hc hc' hst x hx.2.1]
      by_cases hf : x c.flag = true
      · rw [ite_eq_left hf, ite_eq_left hf]
        exact (applyGate_permMatrix_ket ((Read.col i j t).involutive D ht) x).symm
      · rw [ite_eq_right hf, ite_eq_right hf, toggle_zero]
    | value i j t =>
      obtain ⟨hs, ht, hc, hc', hst⟩ := h
      rw [instruction, ControlledRead.value_correct D i j c.flag c.value t
        hs ht hc hc' hst x hx.2.2]
      by_cases hf : x c.flag = true
      · rw [ite_eq_left hf, ite_eq_left hf]
        exact (applyGate_permMatrix_ket ((Read.value i j t).involutive D ht) x).symm
      · rw [ite_eq_right hf, ite_eq_right hf, toggle_zero]


/-- A raw walk instruction must leave every wire reserved for its
control block alone. -/
def Keeps {n aw slots vw : ℕ} (c : ControlPort n aw vw) (op : Op n aw slots vw) : Prop :=
  c.flag ∉ op.support ∧ c.phase ∉ op.support ∧
    (∀ i, c.location i ∉ op.support) ∧ (∀ i, c.value i ∉ op.support)

private def Supported {n aw vw : ℕ} (c : ControlPort n aw vw) (b : Bool)
    (ψ : QState (Reg n)) : Prop :=
  ∀ x, ¬ (x c.flag = b ∧ Clean c x) → ψ x = 0

private theorem apply_supported {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (c : ControlPort n aw vw) (b : Bool) (op : Op n aw slots vw)
    (h : Keeps c op) (ψ : QState (Reg n)) (hψ : Supported c b ψ) :
    Supported c b (ApplyGate (op.matrix D) ψ) := by
  intro y hy
  unfold ApplyGate Matrix.mulVec dotProduct
  apply Finset.sum_eq_zero
  intro x _
  change op.matrix D y x * ψ x = 0
  by_cases hx : x c.flag = b ∧ Clean c x
  · have hzero : op.matrix D y x = 0 := by
      by_contra hn
      have hbit (i : Fin n) (hi : i ∉ op.support) : y i = x i := by
        by_contra hp
        exact hn (op.matrix_off D i hi y x hp)
      exact hy ⟨(hbit _ h.1).trans hx.1, (hbit _ h.2.1).trans hx.2.1,
        fun i => (hbit _ (h.2.2.1 i)).trans (hx.2.2.1 i),
        fun i => (hbit _ (h.2.2.2 i)).trans (hx.2.2.2 i)⟩
    rw [hzero, zero_mul]
  · rw [hψ x hx, mul_zero]

private theorem instruction_state {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (c : ControlPort n aw vw) (b : Bool) (op : Op n aw slots vw)
    (h : Admissible c op) (ψ : QState (Reg n)) (hψ : Supported c b ψ) :
    PhysicalTape.run D (instruction c op) ψ = ApplyGate (if b then op.matrix D else 1) ψ := by
  rw [PhysicalTape.run_matrix]
  funext y
  unfold ApplyGate Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x c.flag = b ∧ Clean c x
  · congr 1
    have he := instruction_correct D c op h x hx.2
    rw [hx.1, PhysicalTape.run_matrix, apply_ket] at he
    cases b with
    | false =>
      simpa [PhysicalTape.apply_ket, Matrix.one_apply, Qatlib.Foundations.PureStateMath.Ket] using congrFun he y
    | true =>
      simpa [PhysicalTape.apply_ket] using congrFun he y
  · simp [hψ x hx]

/-- The compiled control of an entire raw word has the correct effect
on arbitrary superpositions in either flag fibre. The hypotheses are
wire disjointness and initialized scratches on the actual input. -/
theorem enabled_correct {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (c : ControlPort n aw vw)
    (word : List (Op n aw slots vw)) (b : Bool) (ψ : QState (Reg n))
    (h : ∀ op ∈ word, Admissible c op ∧ Keeps c op)
    (hψ : ∀ x, ¬ (x c.flag = b ∧ Clean c x) → ψ x = 0) :
    PhysicalTape.run D (enabled c word) ψ =
      if b then ApplyGate (wordMatrix D word) ψ else ψ := by
  induction word generalizing ψ with
  | nil => cases b <;> simp [enabled, PhysicalTape.run, wordMatrix]
  | cons op tail ih =>
    obtain ⟨ha, hk⟩ := h op List.mem_cons_self
    have ht : ∀ u ∈ tail, Admissible c u ∧ Keeps c u :=
      fun u hu => h u (List.mem_cons_of_mem _ hu)
    change PhysicalTape.run D (instruction c op ++ enabled c tail) ψ = _
    rw [PhysicalTape.run_append, instruction_state D c b op ha ψ hψ]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ite_false, applyGate_one]
      simpa using ih ψ ht hψ
    | true =>
      simpa [wordMatrix, applyGate_mul] using
        ih (ApplyGate (op.matrix D) ψ) ht (apply_supported D c true op hk ψ hψ)

/-- Compute a ticket interval flag, execute the guarded bridges and
signed lane schedule, and uncompute the guards. All five blocks share
one tape and one resource interpreter. -/
def surround {n aw slots vw : ℕ} (guard : List (FixedGates.Gate n))
    (c : Fin n) (bridges : List (Fin n × Fin n)) (body : Tape n aw slots vw) : Tape n aw slots vw :=
  let G := serial guard
  let B := serial (BellBank.word c bridges)
  G ++ B ++ body ++ PhysicalTape.adjoint B ++ PhysicalTape.adjoint G

/-- Ordinary work and physical depth include both uses of each bridge
and guard. Query work is exactly the query work of the emitted body. -/
theorem surround_resources {n aw slots vw : ℕ} (guard : List (FixedGates.Gate n))
    (c : Fin n) (bridges : List (Fin n × Fin n)) (body : Tape n aw slots vw) :
    let internal := PhysicalTape.resources body
    let localWork := 2 * guard.length + 60 * bridges.length
    PhysicalTape.resources (surround guard c bridges body) =
      (localWork + internal.1, internal.2.1, localWork + internal.2.2) := by
  dsimp only
  simp only [surround, resources_append, adjoint_resources, serial_resources, BellBank.word_length]
  simp only [Prod.mk.injEq]
  exact ⟨by omega, by omega, by omega⟩

end QuantumAlgorithmResearch.QlsParallelDepth.SignedSelect
