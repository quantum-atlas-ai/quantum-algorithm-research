module

public import QuantumAlgorithmResearch.QlsParallelDepth.FixedGates
public import QuantumAlgorithmResearch.QlsParallelDepth.PointRouting

/-!

A common physical instruction alphabet for sparse point access and ordinary gates.
The oracle operands specify all address and answer wires. The matrix interpretation
is separate from circuit generation and from the resource count.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.PhysicalTape

open FixedGates

/-- A bit string stored on a subset of the physical register. -/
abbrev Register (n w : ℕ) := Fin w ↪ Fin n

/-- The operands of one coherent XOR point read. -/
inductive Read (n aw slots vw : ℕ)
  | row : Register n aw → Register n slots → Register n aw → Read n aw slots vw
  | col : Register n aw → Register n slots → Register n aw → Read n aw slots vw
  | value : Register n aw → Register n aw → Register n vw → Read n aw slots vw

/-- Every instruction is either one fixed ordinary gate or one original
sparse-access query. -/
inductive Op (n aw slots vw : ℕ)
  | gate : Gate n → Op n aw slots vw
  | query : Read n aw slots vw → Op n aw slots vw

/-- One copy of the physical qubits allows only disjoint operations in a
parallel layer. The support of a query includes its address controls. -/
def Read.support {n aw slots vw : ℕ} : Read n aw slots vw → Finset (Fin n)
  | .row i s a | .col i s a => (Finset.univ.map i ∪ Finset.univ.map s) ∪ Finset.univ.map a
  | .value i j a => (Finset.univ.map i ∪ Finset.univ.map j) ∪ Finset.univ.map a

def Op.support {n aw slots vw : ℕ} : Op n aw slots vw → Finset (Fin n)
  | .gate (.h i) | .gate (.x i) | .gate (.t i) | .gate (.tInv i) => {i}
  | .gate (.cx i j) => {i, j}
  | .query r => r.support

/-- Ensure that all the port wires of one read are distinct. -/
def PortsDisjoint {n a b c : ℕ} (i : Register n a) (j : Register n b) (r : Register n c) : Prop :=
  Disjoint (Set.range i) (Set.range j) ∧
  Disjoint (Set.range i) (Set.range r) ∧ Disjoint (Set.range j) (Set.range r)

def Read.Legal {n aw slots vw : ℕ} : Read n aw slots vw → Prop
  | .row i j r | .col i j r => PortsDisjoint i j r
  | .value i j r => PortsDisjoint i j r

def Op.Legal {n aw slots vw : ℕ} : Op n aw slots vw → Prop
  | .gate (.cx i j) => i ≠ j
  | .gate _ => True
  | .query r => r.Legal

/-- A tape schedules disjoint elementary instructions in each round. -/
abbrev Tape (n aw slots vw : ℕ) := List (List (Op n aw slots vw))

def Tape.Legal {n aw slots vw : ℕ} (tape : Tape n aw slots vw) : Prop :=
  ∀ layer ∈ tape, (∀ op ∈ layer, op.Legal) ∧
    layer.Pairwise (fun i j => Disjoint i.support j.support)

/-- One unit of gate work or one unit of query work, according to the
actual opcode. -/
def Op.units {n aw slots vw : ℕ} : Op n aw slots vw → ℕ × ℕ
  | .gate _ => (1, 0)
  | .query _ => (0, 1)

def countLayer {n aw slots vw : ℕ} (layer : List (Op n aw slots vw))
    (initial : ℕ × ℕ) : ℕ × ℕ :=
  layer.foldl (fun (g, q) op => (g + op.units.1, q + op.units.2)) initial

def countTape {n aw slots vw : ℕ} (tape : Tape n aw slots vw)
    (initial : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  tape.foldl (fun (g, q, d) layer =>
    let (g', q') := countLayer layer (g, q)
    (g', q', d + 1)) initial

/-- Count the ordinary operations and the query operations together in a
single traversal of the emitted instruction stream. -/
def resources {n aw slots vw : ℕ} (tape : Tape n aw slots vw) : ℕ × ℕ × ℕ :=
  countTape tape (0, 0, 0)

private theorem countLayer_eq {n aw slots vw : ℕ} (layer : List (Op n aw slots vw)) (g q : ℕ) :
    countLayer layer (g, q) =
      (g + (layer.map (fun op => op.units.1)).sum, q + (layer.map (fun op => op.units.2)).sum) := by
  induction layer generalizing g q with
  | nil => simp [countLayer]
  | cons op tail ih =>
    change countLayer tail (g + op.units.1, q + op.units.2) = _
    rw [ih]
    simp only [List.map_cons, List.sum_cons, Nat.add_assoc]

private theorem countTape_eq {n aw slots vw : ℕ} (tape : Tape n aw slots vw) (g q d : ℕ) :
    countTape tape (g, q, d) =
      (g + (tape.map (fun layer => (layer.map (fun op => op.units.1)).sum)).sum,
        q + (tape.map (fun layer => (layer.map (fun op => op.units.2)).sum)).sum,
        d + tape.length) := by
  induction tape generalizing g q d with
  | nil => simp [countTape]
  | cons layer tail ih =>
    change countTape tail ((countLayer layer (g, q)).1, (countLayer layer (g, q)).2, d + 1) = _
    rw [countLayer_eq, ih]
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_assoc]
    rw [Nat.add_comm 1 tail.length]

/-- The measured resources are the opcode sums and physical depth. -/
theorem resources_eq {n aw slots vw : ℕ} (tape : Tape n aw slots vw) :
    resources tape = ((tape.map (fun layer => (layer.map (fun op => op.units.1)).sum)).sum,
      (tape.map (fun layer => (layer.map (fun op => op.units.2)).sum)).sum, tape.length) := by
  simp [resources, countTape_eq]

theorem resources_append {n aw slots vw : ℕ} (p q : Tape n aw slots vw) :
    resources (p ++ q) =
      ((resources p).1 + (resources q).1, (resources p).2.1 + (resources q).2.1,
        (resources p).2.2 + (resources q).2.2) := by
  simp only [resources_eq, List.map_append, List.sum_append, List.length_append]

/-- An ordinary subword can be included verbatim as serial singleton
layers. -/
def serial {n aw slots vw : ℕ} (word : List (Gate n)) : Tape n aw slots vw :=
  word.map fun op => [.gate op]

theorem serial_resources {n aw slots vw : ℕ} (word : List (Gate n)) :
    resources (serial (aw := aw) (slots := slots) (vw := vw) word) = (word.length, 0, word.length) := by
  induction word with
  | nil => rfl
  | cons g gs ih =>
    change resources ([[.gate g]] ++ serial gs : Tape n aw slots vw) = _
    rw [resources_append, ih]
    simp [show resources ([[.gate g]] : Tape n aw slots vw) = (1, 0, 1) from rfl,
      Nat.add_comm 1 gs.length]

/-- Read addressed bits in least-significant-bit order. -/
noncomputable def load {n w : ℕ} (p : Register n w) (x : Reg n) : BitVec w :=
  BitVec.ofNat w (∑ j : Fin w, if x (p j) then 2 ^ j.val else 0)

/-- The exact coherent XOR action on dirty answer bits, extended by
identity on the rest of the workspace. -/
noncomputable def toggle {n w : ℕ} (p : Register n w) (z : BitVec w) (x : Reg n) : Reg n :=
  fun wire => if h : ∃ j, p j = wire then x wire ^^ z.getLsb h.choose else x wire

theorem toggle_at {n w : ℕ} (p : Register n w) (z : BitVec w) (x : Reg n) (j : Fin w) :
    toggle p z x (p j) = (x (p j) ^^ z.getLsb j) := by
  have h : ∃ i, p i = p j := ⟨j, rfl⟩
  have hj : h.choose = j := p.injective h.choose_spec
  simp only [toggle, dite_eq_left h, hj]

theorem toggle_off {n w : ℕ} (p : Register n w) (z : BitVec w) (x : Reg n)
    (i : Fin n) (h : i ∉ Set.range p) : toggle p z x i = x i := by
  exact dite_eq_right h

theorem toggle_twice {n w : ℕ} (p : Register n w) (z : BitVec w) :
    Function.Involutive (toggle p z) := by
  intro x
  funext i
  by_cases h : i ∈ Set.range p
  · obtain ⟨j, rfl⟩ := h
    rw [toggle_at, toggle_at, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · rw [toggle_off _ _ _ _ h, toggle_off _ _ _ _ h]

private theorem load_toggle {n a b : ℕ} (src : Register n a) (dst : Register n b)
    (h : Disjoint (Set.range src) (Set.range dst)) (z : BitVec b) (x : Reg n) :
    load src (toggle dst z x) = load src x := by
  unfold load
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [toggle_off _ _ _ _ (fun hj => Set.disjoint_left.mp h ⟨j, rfl⟩ hj)]

/-- The original query tableaux, instantiated on an actual sparse
oracle input. -/
noncomputable def Read.step {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (op : Read n aw slots vw) (x : Reg n) : Reg n :=
  match op with
  | .row i s a => toggle a (D.row (load i x, (load s x).toFin)) x
  | .col i s a => toggle a (D.col (load i x, (load s x).toFin)) x
  | .value i j a => toggle a (D.value (load i x, load j x)) x

/-- Every legal point instruction is its own inverse, including when
the output register initially contains an arbitrary bit string. -/
theorem Read.involutive {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (op : Read n aw slots vw) (h : op.Legal) : Function.Involutive (op.step D) := by
  intro x
  cases op with
  | row i j a =>
    unfold Read.Legal PortsDisjoint at h
    simp only [Read.step, load_toggle _ _ h.2.1, load_toggle _ _ h.2.2]
    exact toggle_twice _ _ _
  | col i j a =>
    unfold Read.Legal PortsDisjoint at h
    simp only [Read.step, load_toggle _ _ h.2.1, load_toggle _ _ h.2.2]
    exact toggle_twice _ _ _
  | value i j a =>
    unfold Read.Legal PortsDisjoint at h
    simp only [Read.step, load_toggle _ _ h.2.1, load_toggle _ _ h.2.2]
    exact toggle_twice _ _ _

/-- Each emitted instruction has one matrix interpretation. -/
noncomputable def Op.matrix {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) :
    Op n aw slots vw → Matrix (Reg n) (Reg n) ℂ
  | .gate g => reflectionGateMatrix (denote g)
  | .query q => permMatrix (q.step D)

theorem Op.unitary {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (op : Op n aw slots vw)
    (h : op.Legal) : op.matrix D ∈ Matrix.unitaryGroup _ ℂ := by
  cases op with
  | query op => exact permMatrix_unitary (op.involutive D h)
  | gate g =>
    apply reflectionGateMatrix_mem_unitary
    cases g <;> simp_all [Op.Legal, denote, reflectionGateLegal,
      hadamard_unitary, pauliX_unitary, tGate_mem_unitary, tGateAdj_mem_unitary]


private theorem wire_off {n : ℕ} (t i : Fin n) (U : Matrix Bool Bool ℂ)
    (x y : Reg n) (hi : i ≠ t) (hxy : x i ≠ y i) : wireGate n t U x y = 0 := by
  rw [wireGate_apply, ite_eq_right (fun he => hxy (he i hi))]

private theorem Read.step_off {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (q : Read n aw slots vw)
    (x : Reg n) (i : Fin n) (hi : i ∉ q.support) : q.step D x i = x i := by
  have h {a b c : ℕ} (r₀ : Register n a) (r₁ : Register n b) (t : Register n c)
      (h : i ∉ ((Finset.univ.map r₀ ∪ Finset.univ.map r₁) ∪ Finset.univ.map t)) :
      i ∉ Set.range t := by
    rintro ⟨j, rfl⟩
    exact h (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩))
  cases q <;> exact toggle_off _ _ _ i (h _ _ _ hi)

/-- Physical instructions have zero matrix entries between basis states
that disagree outside their operand wires. -/
theorem Op.matrix_off {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (op : Op n aw slots vw)
    (i : Fin n) (hi : i ∉ op.support) (x y : Reg n) (hxy : x i ≠ y i) : op.matrix D x y = 0 := by
  cases op with
  | query q =>
    have h : x ≠ q.step D y := by
      intro he
      exact hxy ((congrFun he i).trans (q.step_off D y i hi))
    simp [Op.matrix, permMatrix, h]
  | gate g =>
    cases g with
    | h t | x t | t t | tInv t =>
      exact wire_off t i _ x y (by simpa [Op.support] using hi) hxy
    | cx c t =>
      have ht : i ≠ t := fun he => hi (by simp [Op.support, he])
      have h : x ≠ Function.update y t (y t ^^ y c) := by
        intro he
        exact hxy ((congrFun he i).trans (Function.update_of_ne ht _ _))
      simp [Op.matrix, denote, reflectionGateMatrix, cnotGate, permMatrix, h]

theorem apply_ket {n : ℕ} (U : Matrix (Reg n) (Reg n) ℂ) (x : Reg n) :
    ApplyGate U (Ket x) = fun y => U y x := by
  funext y
  simp [ApplyGate, Qatlib.Foundations.PureStateMath.Ket, Matrix.mulVec, dotProduct]

/-- Execute the emitted tape on every amplitude of a joint input state. -/
noncomputable def run {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (tape : Tape n aw slots vw) (x : QState (Reg n)) : QState (Reg n) :=
  tape.foldl (fun ψ layer => layer.foldl (fun ψ op => ApplyGate (op.matrix D) ψ) ψ) x

theorem run_append {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (p q : Tape n aw slots vw) (x : QState (Reg n)) :
    run D (p ++ q) x = run D q (run D p x) := by
  simp only [run, List.foldl_append]

/-- Including an ordinary word preserves its physical denotation. -/
theorem run_serial {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (word : List (Gate n)) (x : QState (Reg n)) :
    run D (serial word) x = FixedGates.run word x := by
  induction word generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [show g :: gs = [g] ++ gs from rfl, FixedGates.run_append]
    exact ih _


/-- Adjoint of one physical opcode. Original sparse XOR reads are
self-inverse, so the reverse tape charges the same oracle again. -/
def Op.inverse {n aw slots vw : ℕ} : Op n aw slots vw → Op n aw slots vw
  | .gate g => .gate (FixedGates.inverse g)
  | .query r => .query r

theorem Op.matrix_inverse {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (op : Op n aw slots vw)
    (h : op.Legal) : (op.inverse).matrix D = (op.matrix D)ᴴ := by
  cases op with
  | query r => exact (permMatrix_conjTranspose (r.involutive D h)).symm
  | gate g =>
    have hg : reflectionGateLegal (denote g) := by
      cases g <;> simp_all [Op.Legal, denote, reflectionGateLegal,
        hadamard_unitary, pauliX_unitary, tGate_mem_unitary, tGateAdj_mem_unitary]
    have ha : denote (FixedGates.inverse g) = reflectionGateAdjoint (denote g) :=
      List.cons.inj (adjoint_denote [g]) |>.1
    change reflectionGateMatrix (denote (FixedGates.inverse g)) = (reflectionGateMatrix (denote g))ᴴ
    rw [ha, reflectionGateAdjoint_matrix _ hg]

/-- Inversion reverses the emission order, keeping each original query
as one charged call. -/
def adjoint {n aw slots vw : ℕ} (tape : Tape n aw slots vw) : Tape n aw slots vw :=
  tape.reverse.map fun layer => layer.reverse.map Op.inverse

theorem adjoint_resources {n aw slots vw : ℕ} (tape : Tape n aw slots vw) :
    resources (adjoint tape) = resources tape := by
  have h (op : Op n aw slots vw) : op.inverse.units = op.units := by cases op <;> rfl
  simp [resources_eq, adjoint, List.map_map, Function.comp_def, h]

/-- Matrix of a list of physical instructions, in circuit application
order. This is a proof-level interpretation of the emitted word. -/
noncomputable def wordMatrix {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) :
    List (Op n aw slots vw) → Matrix (Reg n) (Reg n) ℂ
  | [] => 1
  | op :: rest => wordMatrix D rest * op.matrix D

theorem wordMatrix_append {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (p q : List (Op n aw slots vw)) :
    wordMatrix D (p ++ q) = wordMatrix D q * wordMatrix D p := by
  induction p with
  | nil => simp [wordMatrix]
  | cons op tail ih => simp [wordMatrix, ih, Matrix.mul_assoc]

/-- Matrix of the exact physical tape. Flattening is used only in
this noncomputable semantic definition. -/
noncomputable def matrix {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (tape : Tape n aw slots vw) : Matrix (Reg n) (Reg n) ℂ :=
  wordMatrix D tape.flatten

theorem run_matrix {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (tape : Tape n aw slots vw) (x : QState (Reg n)) : run D tape x = ApplyGate (matrix D tape) x := by
  have h (word : List (Op n aw slots vw)) (y : QState (Reg n)) :
      word.foldl (fun ψ op => ApplyGate (op.matrix D) ψ) y = ApplyGate (wordMatrix D word) y := by
    induction word generalizing y with
    | nil => simp [wordMatrix]
    | cons op tail ih => rw [List.foldl_cons, ih, wordMatrix, applyGate_mul]
  induction tape generalizing x with
  | nil => simp [run, matrix, wordMatrix]
  | cons layer tail ih =>
    change run D tail (layer.foldl (fun ψ op => ApplyGate (op.matrix D) ψ) x) = _
    rw [h, ih]
    change ApplyGate (wordMatrix D tail.flatten) (ApplyGate (wordMatrix D layer) x) =
      ApplyGate (wordMatrix D (layer ++ tail.flatten)) x
    rw [wordMatrix_append, applyGate_mul]

theorem matrix_unitary {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (tape : Tape n aw slots vw)
    (h : tape.Legal) : matrix D tape ∈ Matrix.unitaryGroup _ ℂ := by
  have aux (word : List (Op n aw slots vw)) (hl : ∀ op ∈ word, op.Legal) :
      wordMatrix D word ∈ Matrix.unitaryGroup _ ℂ := by
    induction word with
    | nil => exact (Matrix.unitaryGroup _ ℂ).one_mem
    | cons op tail ih =>
      exact (Matrix.unitaryGroup _ ℂ).mul_mem
        (ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))) (op.unitary D (hl op List.mem_cons_self))
  apply aux
  intro op hop
  obtain ⟨layer, hl, ho⟩ := List.mem_flatten.mp hop
  exact (h layer hl).1 op ho

private theorem wordMatrix_inverse {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (word : List (Op n aw slots vw))
    (h : ∀ op ∈ word, op.Legal) :
    wordMatrix D (word.reverse.map Op.inverse) = (wordMatrix D word)ᴴ := by
  induction word with
  | nil => simp [wordMatrix]
  | cons op tail ih =>
    rw [List.reverse_cons, List.map_append, wordMatrix_append,
      ih (fun q hq => h q (List.mem_cons_of_mem _ hq)), wordMatrix,
      Matrix.conjTranspose_mul]
    simp [wordMatrix, op.matrix_inverse D (h op List.mem_cons_self)]

/-- The counted physical inverse acts as the adjoint of the same
tape on the complete complex state space. -/
theorem matrix_adjoint {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (tape : Tape n aw slots vw)
    (h : tape.Legal) : matrix D (adjoint tape) = (matrix D tape)ᴴ := by
  have hn : (adjoint tape).flatten = tape.flatten.reverse.map Op.inverse := by
    clear h
    induction tape with
    | nil => rfl
    | cons layer tail ih =>
      have hc : adjoint (layer :: tail) = adjoint tail ++ [layer.reverse.map Op.inverse] := by
        simp [adjoint]
      rw [hc, List.flatten_append, ih]
      change tail.flatten.reverse.map Op.inverse ++ (layer.reverse.map Op.inverse ++ []) =
        (layer ++ tail.flatten).reverse.map Op.inverse
      rw [List.reverse_append, List.map_append, List.append_nil]
  unfold matrix
  rw [hn]
  apply wordMatrix_inverse
  intro op hop
  obtain ⟨layer, hl, ho⟩ := List.mem_flatten.mp hop
  exact (h layer hl).1 op ho

/-- Relabel a gate into an explicitly assigned subregister. -/
def liftGate {n m : ℕ} (w : Register m n) : Gate n → Gate m
  | .h i => .h (w i)
  | .x i => .x (w i)
  | .t i => .t (w i)
  | .tInv i => .tInv (w i)
  | .cx i j => .cx (w i) (w j)

/-- Relabelling preserves the same point tables and changes only the
physical locations of their argument and answer bits. -/
def Read.lift {n m aw slots vw : ℕ} (w : Register m n) :
    Read n aw slots vw → Read m aw slots vw
  | .row i j r => .row (i.trans w) (j.trans w) (r.trans w)
  | .col i j r => .col (i.trans w) (j.trans w) (r.trans w)
  | .value i j r => .value (i.trans w) (j.trans w) (r.trans w)

def Op.lift {n m aw slots vw : ℕ} (w : Register m n) :
    Op n aw slots vw → Op m aw slots vw
  | .gate g => .gate (liftGate w g)
  | .query r => .query (r.lift w)

theorem Op.lift_support {n m aw slots vw : ℕ} (w : Register m n) (op : Op n aw slots vw) :
    (op.lift w).support = op.support.map w := by
  cases op with
  | gate g => cases g <;> simp [Op.lift, Op.support, liftGate, Finset.map_insert]
  | query r =>
    cases r <;>
      simp only [Op.lift, Op.support, Read.lift, Read.support, Finset.map_union, Finset.map_map]

private theorem legal_ports_lift {n m a b c : ℕ} (w : Register m n)
    (i : Register n a) (j : Register n b) (r : Register n c) (h : PortsDisjoint i j r) :
    PortsDisjoint (i.trans w) (j.trans w) (r.trans w) := by
  have hd {s t : ℕ} (u : Register n s) (v : Register n t)
      (h : Disjoint (Set.range u) (Set.range v)) :
      Disjoint (Set.range (u.trans w)) (Set.range (v.trans w)) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact Set.disjoint_left.mp h ⟨x, rfl⟩ ⟨y, w.injective hy⟩
  exact ⟨hd _ _ h.1, hd _ _ h.2.1, hd _ _ h.2.2⟩

theorem Op.lift_legal {n m aw slots vw : ℕ} (w : Register m n) (op : Op n aw slots vw)
    (h : op.Legal) : (op.lift w).Legal := by
  cases op with
  | gate g =>
    cases g <;> simp_all [Op.Legal, Op.lift, liftGate, w.injective.ne_iff]
  | query r =>
    cases r <;> exact legal_ports_lift w _ _ _ h

/-- Allocating each instruction to its own lane is a genuine embedding
into a single register. No qubit is shared between two lanes. -/
def lane {lanes n : ℕ} (i : Fin lanes) : Register (lanes * n) n where
  toFun j := finProdFinEquiv (i, j)
  inj' _ _ h := congrArg Prod.snd (finProdFinEquiv.injective h)

/-- Repeat one physical step on all lanes of the shared register in
one layer. Each emitted operation is a separately metered instance. -/
def across {n aw slots vw : ℕ} (lanes : ℕ) (op : Op n aw slots vw) :
    List (Op (lanes * n) aw slots vw) :=
  List.ofFn fun i : Fin lanes => op.lift (lane i)

/-- The simultaneous operation layer is literally disjoint on the
shared global qubit register. -/
theorem across_disjoint {n aw slots vw : ℕ} (lanes : ℕ) (op : Op n aw slots vw) :
    (across lanes op).Pairwise (fun i j => Disjoint i.support j.support) := by
  unfold across
  rw [List.ofFn_eq_map, List.pairwise_map]
  apply (List.nodup_finRange lanes).imp
  intro i j h
  rw [Op.lift_support, Op.lift_support]
  refine Finset.disjoint_left.mpr ?_
  intro k hk hl
  obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hk
  obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hl
  exact h (congrArg Prod.fst (finProdFinEquiv.injective (hx.trans hy.symm)))

/-- Lanes at the same position in a serial program advance in parallel. -/
def parallel {n aw slots vw : ℕ} (lanes : ℕ) (word : List (Op n aw slots vw)) :
    Tape (lanes * n) aw slots vw :=
  word.map (across lanes)

theorem parallel_legal {n aw slots vw : ℕ} (lanes : ℕ) (word : List (Op n aw slots vw))
    (h : ∀ op ∈ word, op.Legal) : (parallel lanes word).Legal := by
  intro layer hl
  obtain ⟨op, ho, rfl⟩ := List.mem_map.mp hl
  refine ⟨?_, across_disjoint lanes op⟩
  intro g hg
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
  exact op.lift_legal (lane i) (h op ho)

/-- Track only rounds carrying an original query and the maximum
number of such queries in any physical layer. -/
def queryShape {n aw slots vw : ℕ} (tape : Tape n aw slots vw) : ℕ × ℕ :=
  tape.foldl (fun (depth, width) layer =>
    let k := (countLayer layer (0, 0)).2
    (depth + if k = 0 then 0 else 1, max width k)) (0, 0)

/-- An unchecked numerical depth tag is unnecessary: the query width
of each stage is obtained from the same instructions run by the tape. -/
theorem across_resources {n aw slots vw : ℕ} (lanes : ℕ) (op : Op n aw slots vw) :
    resources [across lanes op] = (lanes * op.units.1, lanes * op.units.2, 1) := by
  cases op with
  | gate g =>
    rw [resources_eq]
    simp [across, List.map_ofFn, Function.comp_def, Op.lift, Op.units]
  | query r =>
    rw [resources_eq]
    simp [across, List.map_ofFn, Function.comp_def, Op.lift, Op.units]

/-- Parallel depth is the number of serial positions, whereas actual
ordinary and query work both include every concurrent copy. -/
theorem parallel_resources {n aw slots vw : ℕ} (lanes : ℕ) (word : List (Op n aw slots vw)) :
    resources (parallel lanes word) =
      (lanes * (word.map (fun op => op.units.1)).sum,
        lanes * (word.map (fun op => op.units.2)).sum, word.length) := by
  induction word with
  | nil => simp [parallel, resources, countTape]
  | cons op tail ih =>
    change resources ([across lanes op] ++ parallel lanes tail) = _
    rw [resources_append, across_resources, ih]
    simp [Nat.mul_add, Nat.add_comm 1 tail.length]

end QuantumAlgorithmResearch.QlsParallelDepth.PhysicalTape
