module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSynthesisAssembly
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! # Gate counts for the terminating G14 setup compiler

These bounds count the emitted forward word. Exhaustive-search work is distinct
and is not bounded by the output length.
-/

public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup

open Emission
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription

/-- If each returned segment has at most a fixed number of gates, summing over
the actual flat map pays at most that number times the input length. -/
private theorem flatMap_length_le {α : Type} (xs : List α) (f : α → List FiniteGateCode)
    (budget : ℕ) (h : ∀ x ∈ xs, (f x).length ≤ budget) :
    (xs.flatMap f).length ≤ xs.length * budget := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hs := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

/-- A clean conjunction extension appends one 15-letter Toffoli per control. -/
private theorem extendPredicate_length (controls : List ℕ) (last : ℕ) :
    (extendPredicate last controls).2.length = 15 * controls.length := by
  induction controls generalizing last with
  | nil => rfl
  | cons c cs ih =>
    change (toffoliCodes last c (last + 1) ++ (extendPredicate (last + 1) cs).2).length = _
    rw [List.length_append, ih]
    change 15 + 15 * cs.length = 15 * (cs.length + 1)
    omega

/-- Masks and the conjunction ladder pay at most sixteen letters per control
plus the constant empty-control gate. -/
private theorem predicate_length (start : ℕ) (controls : List (ℕ × Bool)) :
    (computePredicate start controls).2.length ≤ 16 * controls.length + 1 := by
  have hmask : (controls.filter fun p => !p.2).length ≤ controls.length :=
    List.length_filter_le _ _
  have hpos (cs : List ℕ) : (positivePredicate start cs).2.length ≤ 15 * cs.length + 1 := by
    cases cs with
    | nil => simp [positivePredicate]
    | cons a cs =>
      cases cs with
      | nil => simp [positivePredicate]
      | cons b ds =>
        change (toffoliCodes a b start ++ (extendPredicate start ds).2).length ≤ _
        rw [List.length_append, extendPredicate_length]
        change 15 + 15 * ds.length ≤ 15 * ((a :: b :: ds).length) + 1
        simp only [List.length_cons]
        omega
  have hl := hpos (controls.map Prod.fst)
  rw [List.length_map] at hl
  change ((controls.filter (fun (p : ℕ × Bool) => !p.2)).map (fun p => FiniteGateCode.x p.1) ++
    (positivePredicate start (controls.map Prod.fst)).2).length ≤ _
  rw [List.length_append, List.length_map]
  omega

/-- An emitted PREPARE node pays two predicate words and the actual paired
rotation, including the special exact half-angle cases. -/
private theorem prepareNode_length (start target bits depth : ℕ) (controls : List (ℕ × Bool))
    (q : ℚ) (word : List FiniteGateCode)
    (h : prepareNode start target bits depth controls q = some word) :
    word.length ≤ 32 * controls.length + 2 * depth + 18 := by
  by_cases hq : q = 0
  · have he : List.nil = word := by simpa [prepareNode, hq] using h
    rw [← he]
    simp
  let flag := (computePredicate start controls).1
  let pred := (computePredicate start controls).2
  have hp : pred.length ≤ 16 * controls.length + 1 := predicate_length start controls
  have hh : ∃ v, word = pred ++ v ++ finiteWordAdjoint pred ∧ v.length ≤ 2 * depth + 16 := by
    by_cases he : q = 1 / 2
    · refine ⟨pairedWord flag target halfProbabilityCore, ?_, ?_⟩
      · simpa [prepareNode, he, flag, pred] using h.symm
      · rw [paired_word_length]
        change 16 ≤ 2 * depth + 16
        omega
    by_cases hf : q = 1
    · refine ⟨pairedWord flag target fullProbabilityCore, ?_, ?_⟩
      · simpa [prepareNode, hf, flag, pred] using h.symm
      · rw [paired_word_length]
        change 6 ≤ 2 * depth + 16
        omega
    · have hhalf : q ≠ (2 : ℚ)⁻¹ := by simpa only [one_div] using he
      cases hr : boundedRotation q bits depth flag target with
      | none => simp [prepareNode, hq, hhalf, hf, flag, hr] at h
      | some v =>
        have hsize : v.length ≤ 2 * depth + 2 := by
          rcases bounded_rotation_receipt q bits depth flag target v hr with ⟨_, rfl⟩ | ⟨_, _, _, hv⟩
          · simp
          · exact hv
        exact ⟨v, by simpa [prepareNode, hq, hhalf, hf, flag, pred, hr] using h.symm,
          by omega⟩
  obtain ⟨v, rfl, hv⟩ := hh
  simp only [finiteWordAdjoint, List.length_append, List.length_map, List.length_reverse]
  omega

/-- An emitted SELECT node pays two predicates, its exact phase, and no more
than five local gates per listed Pauli letter. -/
private theorem selectNode_length (start data phase : ℕ) (controls : List (ℕ × Bool))
    (paulis : List PauliAxis) :
    (selectNode start data controls phase paulis).length ≤
      32 * controls.length + 2 + 2 * phase + 5 * paulis.length := by
  have hp := predicate_length start controls
  have hpauli (flag target : ℕ) (a : PauliAxis) : (controlledPauli flag target a).length ≤ 5 := by
    cases a <;> simp [controlledPauli]
  have hsum := flatMap_length_le paulis.zipIdx
    (fun p => controlledPauli (computePredicate start controls).1 (data + p.2) p.1)
    5 (fun x _ => hpauli _ _ _)
  simp only [List.length_zipIdx] at hsum
  simp only [selectNode, finiteWordAdjoint, List.length_append, List.length_map,
    List.length_replicate, List.length_reverse]
  omega

/-- The 3 PREPARE and 3 SELECT segments of a compiled block have explicit
local gate bounds with no count hidden in the emitted word. -/
private theorem compileBlock_lengths (m n bits depth index : ℕ) (α : ℚ) (b : RawG14Block)
    (c : Coefficients) (hp : b.p.length = n) (hq : b.q.length = n)
    (out : List FiniteGateCode × List FiniteGateCode)
    (h : compileBlock m n bits depth index α b c = some out) :
    out.1.length ≤ 3 * (32 * (m + 2) + 2 * depth + 18) ∧
    out.2.length ≤ 3 * (32 * (m + 2) + 8 + 5 * n) := by
  let block := (List.range m).map (fun k => (k, index.testBit k))
  let work := m + 2 + n
  let tree := preparationTree α c
  let p₂ := if (decide (c.c₁ < 0)) ^^ b.pNegative then 3 else 1
  let p₃ := if (decide (c.c₂ < 0)) ^^ b.qNegative then 2 else 0
  let s₁ := selectNode work (m + 2) (block ++ [(m, false), (m + 1, true)]) 2 []
  let s₂ := selectNode work (m + 2) (block ++ [(m, true), (m + 1, false)]) p₂ b.p
  let s₃ := selectNode work (m + 2) (block ++ [(m, true), (m + 1, true)]) p₃ b.q
  change (prepareNode work m bits depth block tree.root).bind (fun r₀ =>
    (prepareNode work (m + 1) bits depth (block ++ [(m, false)]) tree.left).bind (fun r₁ =>
    (prepareNode work (m + 1) bits depth (block ++ [(m, true)]) tree.right).bind (fun r₂ =>
    some (r₀ ++ r₁ ++ r₂, s₁ ++ s₂ ++ s₃)))) = some out at h
  obtain ⟨r₀, hr₀, hr⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r₁, hr₁, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨r₂, hr₂, hr⟩ := Option.bind_eq_some_iff.mp hr
  rw [← Option.some.inj hr]
  have h₀ := prepareNode_length _ _ _ _ _ _ _ hr₀
  have h₁ := prepareNode_length _ _ _ _ _ _ _ hr₁
  have h₂ := prepareNode_length _ _ _ _ _ _ _ hr₂
  have hblock : block.length = m := by simp [block]
  simp only [List.length_append, List.length_cons, List.length_nil, hblock] at h₀ h₁ h₂ ⊢
  refine ⟨by omega, ?_⟩
  have hs₁ : s₁.length ≤ 32 * (m + 2) + 2 + 2 * 2 := by
    simpa [s₁, hblock] using
      selectNode_length work (m + 2) 2 (block ++ [(m, false), (m + 1, true)]) []
  have hs₂ : s₂.length ≤ 32 * (m + 2) + 2 + 2 * p₂ + 5 * n := by
    simpa [s₂, hblock, hp] using
      selectNode_length work (m + 2) p₂ (block ++ [(m, true), (m + 1, false)]) b.p
  have hs₃ : s₃.length ≤ 32 * (m + 2) + 2 + 2 * p₃ + 5 * n := by
    simpa [s₃, hblock, hq] using
      selectNode_length work (m + 2) p₃ (block ++ [(m, true), (m + 1, true)]) b.q
  have hp₂ : p₂ ≤ 3 := by dsimp [p₂]; split <;> decide
  have hp₃ : p₃ ≤ 3 := by dsimp [p₃]; split <;> decide
  omega

/-- A successful map through Option returns one output for each input and
every output comes from an actual successful input row. -/
private theorem mapM_some_rows {α β : Type} (xs : List α) (f : α → Option β) (ys : List β)
    (h : xs.mapM f = some ys) :
    ys.length = xs.length ∧ ∀ y ∈ ys, ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst ys
    simp
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    change (f x).bind (fun y => (xs.mapM f).bind (fun tail => some (y :: tail))) = some ys at h
    obtain ⟨y, hy, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail, htail, he⟩ := Option.bind_eq_some_iff.mp ht
    rw [← Option.some.inj he]
    obtain ⟨hl, hp⟩ := ih tail htail
    refine ⟨by simp [hl], ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨x, List.mem_cons_self, hy⟩
    · obtain ⟨w, hw, hc⟩ := hp z hz
      exact ⟨w, List.mem_cons_of_mem _ hw, hc⟩

/-- A successful legal raw compile emits at most the number of rows times
the explicit gate cost of this compiler's three PREPARE and SELECT branches. -/
theorem compileRawBounded_forward_length (r : RawG14Input) (hr : r.legal = true)
    (depth : ℕ) (out : FiniteSetup) (h : compileRawBounded r depth = some out) :
    out.forward.length ≤ r.blocks.length * (288 * (r.labelWires + 2) +
      12 * depth + 132 + 15 * r.dataWires) := by
  obtain ⟨candidate, hassemble, hcheck⟩ := Option.bind_eq_some_iff.mp h
  have ho : candidate = out := by
    split at hcheck
    · exact Option.some.inj hcheck
    · cases hcheck
  subst out
  change (computeRawSetup r).bind _ = some candidate at hassemble
  obtain ⟨setup, _, hsetup⟩ := Option.bind_eq_some_iff.mp hassemble
  let bits := (512 * setup.scale * sharedRadius r / r.accuracy).num.natAbs.log2 + 1
  let rows := (r.blocks.zip setup.coefficients).zipIdx
  let run := fun row : (RawG14Block × Coefficients) × ℕ =>
    compileBlock r.labelWires r.dataWires bits depth row.2 setup.scale row.1.1 row.1.2
  change (rows.mapM run).bind (fun compiled => some
    ⟨2 * r.labelWires + r.dataWires + 4, setup.scale,
      compiled.flatMap Prod.fst, compiled.flatMap Prod.snd⟩) = some candidate at hsetup
  obtain ⟨compiled, hcompiled, hout⟩ := Option.bind_eq_some_iff.mp hsetup
  rw [← Option.some.inj hout]
  obtain ⟨hrows, happ⟩ := mapM_some_rows rows run compiled hcompiled
  let p := 3 * (32 * (r.labelWires + 2) + 2 * depth + 18)
  let s := 3 * (32 * (r.labelWires + 2) + 8 + 5 * r.dataWires)
  have hpair : ∀ output ∈ compiled, output.1.length ≤ p ∧ output.2.length ≤ s := by
    intro output houtput
    obtain ⟨row, hrow, hresult⟩ := happ output houtput
    have hblock : row.1.1 ∈ r.blocks := (List.of_mem_zip (List.fst_mem_of_mem_zipIdx hrow)).1
    simp only [RawG14Input.legal, Bool.and_eq_true, List.all_eq_true] at hr
    have hl := hr.2 _ hblock
    simp only [RawG14Block.legal, decide_eq_true_eq] at hl
    exact compileBlock_lengths _ _ _ _ _ _ _ _ hl.2.1 hl.2.2.1 _ hresult
  have hp := flatMap_length_le compiled Prod.fst p (fun x hx => (hpair x hx).1)
  have hs := flatMap_length_le compiled Prod.snd s (fun x hx => (hpair x hx).2)
  have hle : compiled.length ≤ r.blocks.length := by
    rw [hrows]
    simp [rows, List.length_zip]
  have hub : 2 * p + s = 288 * (r.labelWires + 2) + 12 * depth + 132 + 15 * r.dataWires := by
    dsimp only [p, s]
    omega
  simp only [FiniteSetup.forward, finiteWordAdjoint, List.length_append, List.length_map,
    List.length_reverse]
  calc
    _ ≤ compiled.length * p + compiled.length * s + compiled.length * p := by omega
    _ = compiled.length * (2 * p + s) := by
      simp only [Nat.mul_add, two_mul]
      omega
    _ ≤ r.blocks.length * (2 * p + s) := Nat.mul_le_mul_right _ hle
    _ = _ := by rw [hub]

/-- The total front end emits only polynomially many gates in the number of
input rows and computed rotation precision, even though its search time differs. -/
theorem compileRawTotal_forward_length :
    ∃ C : ℕ, ∀ (r : RawG14Input) (hr : r.legal = true) (setup : RawSetup),
      computeRawSetup r = some setup →
      let bits := (512 * setup.scale * sharedRadius r / r.accuracy).num.natAbs.log2 + 1
      (compileRawTotal r hr).forward.length ≤ r.blocks.length *
        (288 * (r.labelWires + 2) + 12 * (C * (bits + 1) ^ 4) + 132 + 15 * r.dataWires) := by
  obtain ⟨C, hc⟩ := raw_compiler_sufficient_depth
  refine ⟨C, ?_⟩
  intro r hr setup hs bits
  let d := Nat.find (raw_compile_halts r hr)
  have hminimal : d ≤ C * (bits + 1) ^ 4 :=
    Nat.find_min' _ (hc r setup _ hr hs le_rfl)
  apply (compileRawBounded_forward_length r hr d _ (compileRawTotal_receipt r hr)).trans
  exact Nat.mul_le_mul_left _ (by omega)

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup
