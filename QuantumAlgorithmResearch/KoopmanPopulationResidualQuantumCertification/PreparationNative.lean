module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.RotationNative
public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.PrefixControl
public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.PreparedReflection
public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.PhaseMark

/-!

The same fixed alphabet lowers preparers of any width. Each local word
uses one computed enable, and its prefix flags are uncomputed before
the next word. The ledger measures the flattened emitted circuit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.PreparationNative

open TreePreparation PrefixControl
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo.CliffordT
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo.SU2
open scoped Matrix.Norms.L2Operator

/-- A local preparation request with its resolved target and controls. -/
structure Placement where
  target : ℕ
  tests : List Condition
  body : Option (ℚ × Bool)

def locate (wire : ℕ) (cs : List Condition) : TreePreparation.Gate → Placement
  | .hadamard => ⟨wire,cs,none⟩
  | .rotation q rev => ⟨wire,cs,some (q,rev)⟩
  | .tail none op => locate (wire+1) cs op
  | .tail (some b) op => locate (wire+1) (⟨wire,b⟩::cs) op

/-- Positive and negative controls are fixed Toffoli variants.
    The local letters are fixed controlled H, T, and T adjoint. -/
inductive Opcode
  | flag (gate : PrefixControl.Gate)
  | localGate (target flag : ℕ) (letter : Fin 3)

abbrev RotationWords := ℚ → Bool → List (Fin 3)

def letters (rotations : RotationWords) (p : Placement) : List (Fin 3) :=
  match p.body with
  | none => [0]
  | some (q,rev) => rotations q rev

def emitPlacement (rotations : RotationWords) (p : Placement) : List Opcode :=
  let ctl := prepare p.tests
  let flags := ctl.1.map Opcode.flag
  flags ++ (letters rotations p).reverse.map (.localGate p.target ctl.2) ++ flags.reverse

/-- Reuse one flag bank and emit every primitive of each local word.
    Additional tests on wires outside the tree are retained. -/
def emitWith (rotations : RotationWords) (wire : ℕ) (tests : List Condition) :
    List TreePreparation.Gate → List Opcode
  | [] => []
  | g :: gs => emitPlacement rotations (locate wire tests g) ++ emitWith rotations wire tests gs

def emitNative (rotations : RotationWords) (word : List TreePreparation.Gate) : List Opcode :=
  emitWith rotations 0 [] word

/-- The clock sits on local wire zero, ahead of the preparation wires. -/
def emitControlled (rotations : RotationWords) (word : List TreePreparation.Gate) : List Opcode :=
  emitWith rotations 1 [⟨0,true⟩] word

/-- The maximum addressed wire and prefix depth of a tree request. -/
def depth : TreePreparation.Gate → ℕ
  | .hadamard | .rotation .. => 0
  | .tail _ g => depth g + 1

private theorem depth_full (k : ℕ) (g : TreePreparation.Gate) (hg : g ∈ fullWord k) :
    depth g < k := by
  induction k generalizing g with
  | zero => simp [fullWord] at hg
  | succ k ih =>
    simp only [fullWord, List.mem_cons, List.mem_map] at hg
    rcases hg with rfl | ⟨op,hop,rfl⟩
    · simp [depth]
    · exact Nat.succ_lt_succ (ih op hop)

/-- Every desired tree gate acts within the register it prepares. -/
theorem depth_tree {k : ℕ} (t : Tree k) (g : TreePreparation.Gate) (hg : g ∈ emit t) :
    depth g < k := by
  induction t generalizing g with
  | zero k => simp [emit] at hg
  | full k => exact depth_full k g hg
  | @split k q l u hl hu =>
    simp only [emit, List.mem_cons, List.mem_append, List.mem_map] at hg
    rcases hg with rfl | ⟨op,hop,rfl⟩ | ⟨op,hop,rfl⟩
    · simp [depth]
    · exact Nat.succ_lt_succ (hl op hop)
    · exact Nat.succ_lt_succ (hu op hop)

private theorem locate_ledger (i : ℕ) (l : List Condition) (g : TreePreparation.Gate) :
    (locate i l g).target = i+depth g ∧ (locate i l g).tests.length ≤ l.length+depth g := by
  induction g generalizing i l with
  | hadamard | rotation => simp [locate,depth]
  | tail e g ih =>
    cases e with
    | none =>
      obtain ⟨ht,hl⟩ := ih (i+1) l
      simp only [locate, depth, ht]
      omega
    | some b =>
      obtain ⟨ht,hl⟩ := ih (i+1) (⟨i,b⟩::l)
      simp only [locate, depth, ht]
      simp only [List.length_cons] at hl
      omega

theorem locate_tests (i : ℕ) (l : List Condition) (g : TreePreparation.Gate)
    (hl : ∀ c ∈ l, c.wire < i) :
    ∀ c ∈ (locate i l g).tests, c.wire < (locate i l g).target := by
  induction g generalizing i l with
  | hadamard | rotation => exact hl
  | tail e g ih =>
    cases e with
    | none => exact ih (i+1) l fun c hc => Nat.lt_succ_of_lt (hl c hc)
    | some b =>
      apply ih (i+1) (⟨i,b⟩::l)
      intro c hc
      rcases List.mem_cons.mp hc with rfl | h
      · exact Nat.lt_succ_self i
      · exact Nat.lt_succ_of_lt (hl c h)

private theorem locate_valid (i : ℕ) (l : List Condition) (g : TreePreparation.Gate)
    (hg : g.valid) : ∀ q rev, (locate i l g).body = some (q,rev) → 0 ≤ q ∧ q ≤ 1 := by
  induction g generalizing i l with
  | hadamard => simp [locate]
  | rotation q rev =>
    intro p d hh
    cases hh
    exact hg
  | tail e g ih =>
    cases e with
    | none => exact ih (i+1) l hg
    | some b => exact ih (i+1) (⟨i,b⟩::l) hg

private theorem placement_length (rotations : RotationWords) (p : Placement) :
    (emitPlacement rotations p).length = 2*(p.tests.length+1) + (letters rotations p).length := by
  simp only [emitPlacement, List.length_append, List.length_map, List.length_reverse,
    (prepare_ledger p.tests).1]
  omega

private theorem with_length (rotations : RotationWords) (wire : ℕ) (tests : List Condition)
    (k units : ℕ)
    (l : List TreePreparation.Gate) (hw : ∀ g ∈ l, g.valid ∧ depth g < k)
    (hr : ∀ q rev, 0 ≤ q → q ≤ 1 → (rotations q rev).length ≤ units) :
    (emitWith rotations wire tests l).length ≤ l.length*(2*(k+tests.length)+max 1 units) := by
  induction l with
  | nil => simp [emitWith]
  | cons g l ih =>
    let p := locate wire tests g
    have hv := hw g (by simp)
    have hc : p.tests.length+1 ≤ k+tests.length := by
      have hh := (locate_ledger wire tests g).2
      have hd := hv.2
      change (locate wire tests g).tests.length+1 ≤ _
      omega
    have hbody : (letters rotations p).length ≤ max 1 units := by
      cases he : p.body with
      | none => simp [letters, he]
      | some v =>
        obtain ⟨q,rev⟩ := v
        have hh := locate_valid wire tests g hv.1 q rev he
        simpa [letters, he] using (hr q rev hh.1 hh.2).trans (le_max_right 1 units)
    have ht : (emitWith rotations wire tests l).length ≤ l.length*(2*(k+tests.length)+max 1 units) :=
      ih (fun j hj => hw j (List.mem_cons_of_mem _ hj))
    simp only [emitWith, List.length_append, placement_length, List.length_cons, Nat.add_mul, one_mul]
    change 2*(p.tests.length+1) + (letters rotations p).length +
      (emitWith rotations wire tests l).length ≤ _
    omega

theorem native_length (rotations : RotationWords) (k units : ℕ)
    (l : List TreePreparation.Gate) (hw : ∀ g ∈ l, g.valid ∧ depth g < k)
    (hr : ∀ q rev, 0 ≤ q → q ≤ 1 → (rotations q rev).length ≤ units) :
    (emitNative rotations l).length ≤ l.length*(2*k+max 1 units) := by
  simpa only [emitNative, List.length_nil, Nat.add_zero] using with_length rotations 0 [] k units l hw hr

theorem controlled_length (rotations : RotationWords) (k units : ℕ)
    (l : List TreePreparation.Gate) (hw : ∀ g ∈ l, g.valid ∧ depth g < k)
    (hr : ∀ q rev, 0 ≤ q → q ≤ 1 → (rotations q rev).length ≤ units) :
    (emitControlled rotations l).length ≤ l.length*(2*(k+1)+max 1 units) := by
  simpa only [emitControlled, List.length_cons, List.length_nil, Nat.zero_add] using
    with_length rotations 1 [⟨0,true⟩] k units l hw hr

def Opcode.fits (data flags : ℕ) : Opcode → Prop
  | .flag g =>
    g.fits flags ∧ (match g with
      | .x _ => True
      | .extend _ c => c.wire < data)
  | .localGate i f _ => i < data ∧ f < flags

private def gateDataFits (k : ℕ) : PrefixControl.Gate → Prop
  | .x _ => True
  | .extend _ c => c.wire < k

private theorem chain_data_fits (i : ℕ) (l : List Condition) (k : ℕ)
    (h : ∀ c ∈ l, c.wire < k) (g : PrefixControl.Gate) (hg : g ∈ (chain i l).1) :
    gateDataFits k g := by
  induction l generalizing i with
  | nil => simp [chain] at hg
  | cons c l ih =>
    simp only [chain, List.mem_cons] at hg
    rcases hg with rfl | hj
    · exact h c (by simp)
    · exact ih (i+1) (fun a ha => h a (List.mem_cons_of_mem _ ha)) hj

private theorem placement_fits (rotations : RotationWords) (p : Placement) (k : ℕ)
    (ht : p.target < k) (hl : ∀ c ∈ p.tests, c.wire < k) (hn : p.tests.length+1 ≤ k)
    (g : Opcode) (hg : g ∈ emitPlacement rotations p) : g.fits k k := by
  simp only [emitPlacement, List.mem_append, List.mem_reverse, List.mem_map] at hg
  have hf (j : PrefixControl.Gate) (hj : j ∈ (prepare p.tests).1) :
      (Opcode.flag j).fits k k := by
    have he := prepare_fits p.tests j hj
    have hs := (prepare_ledger p.tests).2
    constructor
    · cases j <;> simp only [PrefixControl.Gate.fits] at * <;> omega
    · simp only [prepare, List.mem_cons] at hj
      rcases hj with rfl | hj
      · trivial
      · exact chain_data_fits 0 p.tests k hl j hj
  rcases hg with (⟨j,hj,rfl⟩ | ⟨j,_,rfl⟩) | ⟨j,hj,rfl⟩
  · exact hf j hj
  · refine ⟨ht,?_⟩
    rw [(prepare_ledger p.tests).2]
    omega
  · exact hf j hj

private theorem with_fits (rotations : RotationWords) (start : ℕ) (tests : List Condition)
    (hs : ∀ c ∈ tests, c.wire < start) (hn : tests.length ≤ start)
    (k : ℕ) (l : List TreePreparation.Gate) (hl : ∀ j ∈ l, depth j < k)
    (g : Opcode) (hg : g ∈ emitWith rotations start tests l) : g.fits (k+start) (k+start) := by
  induction l with
  | nil => simp [emitWith] at hg
  | cons j l ih =>
    simp only [emitWith, List.mem_append] at hg
    rcases hg with h | h
    · have he := hl j (by simp)
      obtain ⟨ht,hℓ⟩ := locate_ledger start tests j
      have hb : (locate start tests j).target < k+start := by omega
      apply placement_fits rotations (locate start tests j) (k+start) hb _ _ g h
      · intro c hc
        exact (locate_tests start tests j hs c hc).trans hb
      · omega
    · exact ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) h

/-- A single bank of at most `k` reusable flags suffices for a
    preparation tree of width `k`. -/
theorem native_fits (rotations : RotationWords) {k : ℕ} (t : Tree k)
    (g : Opcode) (hg : g ∈ emitNative rotations (emit t)) : g.fits k k := by
  exact with_fits rotations 0 [] (by simp) (by simp) k _ (depth_tree t) g hg

/-- One extra flag suffices when the tree has an external clock control. -/
theorem controlled_fits (rotations : RotationWords) {k : ℕ} (t : Tree k)
    (g : Opcode) (hg : g ∈ emitControlled rotations (emit t)) : g.fits (k+1) (k+1) :=
  with_fits rotations 1 [⟨0,true⟩] (by simp) (by simp) k _ (depth_tree t) g hg

/-- The adjoint word reuses the approximation of the forward preparation.
    A local H and every reversible flag operation are self-adjoint. -/
def Opcode.adjoint : Opcode → Opcode
  | .flag g => .flag g
  | .localGate i f g => .localGate i f (if g = 0 then 0 else if g = 1 then 2 else 1)

inductive PreparedOpcode
  | prepare (gate : Opcode)
  | mark (gate : PhaseMark.Gate)

/-- Emit the two controlled preparation passes and three controlled
    zero phases of the selector, in application order. -/
def emitSelector (rotations : RotationWords) (x y : ℚ) : List PreparedOpcode :=
  let p := emitControlled rotations (PreparedReflection.selectorWord x y)
  let z := (PhaseMark.compile [⟨0,true⟩,⟨1,false⟩,⟨2,false⟩,⟨3,false⟩] .z).map
    PreparedOpcode.mark
  z ++ (p.reverse.map (fun g => .prepare g.adjoint)) ++ z ++ p.map .prepare ++ z

theorem selector_native_length (rotations : RotationWords) (units : ℕ)
    (x y : ℚ) (hs : |(x : ℝ)|+|(y : ℝ)| ≤ 3)
    (hr : ∀ q rev, 0 ≤ q → q ≤ 1 → (rotations q rev).length ≤ units) :
    (emitSelector rotations x y).length ≤ 33 + 14*(8+max 1 units) := by
  have h := controlled_length rotations 3 units (PreparedReflection.selectorWord x y)
    (fun g hg => ⟨PreparedReflection.selector_valid x y hs g hg,
      depth_tree (PreparedReflection.selectorTree x y) g hg⟩) hr
  rw [PreparedReflection.selector_length] at h
  simp only [emitSelector, List.length_append, List.length_map, List.length_reverse,
    PhaseMark.compile_length]
  norm_num at h ⊢
  omega

/-- A single local synthesis choice works at every width and for every
    valid rational branch probability. -/
theorem uniform_rotation_words :
    ∃ C : ℕ, ∀ prec : ℕ, ∃ rotations : RotationWords,
      ∀ q rev, 0 ≤ q → q ≤ 1 →
        ‖RotationNative.matrix q rev - ctEval (rotations q rev)‖ ≤ ((2 : ℝ)⁻¹)^prec ∧
        (rotations q rev).length ≤ C*(prec+1)^4 := by
  classical
  obtain ⟨C,hC⟩ := RotationNative.uniform_rotation_synthesis
  refine ⟨C,fun prec => ?_⟩
  let word : RotationWords := fun q rev =>
    if h : 0 ≤ q ∧ q ≤ 1 then Classical.choose (hC q rev prec h.1 h.2) else []
  refine ⟨word,?_⟩
  intro q rev hl hu
  rw [show word q rev = Classical.choose (hC q rev prec hl hu) by simp [word, hl, hu]]
  exact Classical.choose_spec (hC q rev prec hl hu)

/-- One bound applies to the flattened word of every valid preparation
    tree. The stated approximation is for each actual local word. -/
theorem uniform_preparation_words :
    ∃ C : ℕ, ∀ prec : ℕ, ∃ rotations : RotationWords,
      (∀ q rev, 0 ≤ q → q ≤ 1 →
        ‖RotationNative.matrix q rev - ctEval (rotations q rev)‖ ≤ ((2 : ℝ)⁻¹)^prec) ∧
      ∀ k (t : TreePreparation.Tree k), t.valid →
        (emitNative rotations (emit t)).length ≤
          (emit t).length*(2*k + max 1 (C*(prec+1)^4)) := by
  obtain ⟨C,hC⟩ := uniform_rotation_words
  refine ⟨C,fun prec => ?_⟩
  obtain ⟨rotations,hr⟩ := hC prec
  refine ⟨rotations,fun q rev hl hu => (hr q rev hl hu).1,?_⟩
  · intro k t ht
    apply native_length
    · exact fun g hg => ⟨emit_valid t ht g hg, depth_tree t g hg⟩
    · exact fun q rev hl hu => (hr q rev hl hu).2

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.PreparationNative
