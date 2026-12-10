module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSynthesis
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! # Legal addressed assembly from verified G14 rotation searches -/

@[expose] public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup

open Emission
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

/-- Legal segments concatenate without changing the address checks. -/
private theorem legal_append {n : ℕ} {x y : List FiniteGateCode}
    (hx : finiteWordLegal n x = true) (hy : finiteWordLegal n y = true) :
    finiteWordLegal n (x ++ y) = true := by
  simp only [finiteWordLegal, List.all_append, Bool.and_eq_true] at hx hy ⊢
  exact ⟨hx, hy⟩

/-- A literal reverse-adjoint word uses exactly the same legal wire addresses. -/
private theorem legal_adjoint {n : ℕ} {x : List FiniteGateCode}
    (hx : finiteWordLegal n x = true) :
    finiteWordLegal n (finiteWordAdjoint x) = true :=
  (finite_gate_word_paid_adjoint_semantics n x 0 hx).1

/-- The literal Toffoli checks each of its two control wires and target. -/
private theorem toffoli_legal {n a b t : ℕ} (ha : a < n) (hb : b < n) (ht : t < n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    finiteWordLegal n (toffoliCodes a b t) = true := by
  simp [toffoliCodes, finiteWordLegal, finiteCodeLegal, ha, hb, ht, hab, hat, hbt]

/-- Extending a clean-wire conjunction uses one fresh wire per additional control. -/
private theorem extendPredicate_legal {n : ℕ} (controls : List ℕ) (last : ℕ)
    (hlow : ∀ c ∈ controls, c < last) (hroom : last + controls.length < n) :
    (extendPredicate last controls).1 = last + controls.length ∧
      finiteWordLegal n (extendPredicate last controls).2 = true := by
  induction controls generalizing last with
  | nil => simp [extendPredicate, finiteWordLegal]
  | cons c rest ih =>
    have hc : c < last := hlow c (List.mem_cons_self)
    obtain ⟨hf, hw⟩ := ih (last + 1)
      (fun d hd => by have := hlow d (List.mem_cons_of_mem _ hd); omega)
      (by simp only [List.length_cons] at hroom; omega)
    have hstep : finiteWordLegal n (toffoliCodes last c (last + 1)) = true :=
      toffoli_legal (by omega) (by omega) (by simp only [List.length_cons] at hroom; omega)
        (by omega) (by omega) (by omega)
    change (extendPredicate (last + 1) rest).1 = last + (c :: rest).length ∧
      finiteWordLegal n (toffoliCodes last c (last + 1) ++
        (extendPredicate (last + 1) rest).2) = true
    exact ⟨by rw [hf, List.length_cons]; omega, legal_append hstep hw⟩

/-- The base cases and the clean conjunction ladder put the flag above every control. -/
private theorem positivePredicate_legal {n start : ℕ} (controls : List ℕ)
    (hdup : controls.Nodup) (hlow : ∀ c ∈ controls, c < start)
    (hroom : start + (controls.length - 2) < n) :
    (positivePredicate start controls).1 = start + (controls.length - 2) ∧
      finiteWordLegal n (positivePredicate start controls).2 = true := by
  cases controls with
  | nil =>
    simpa [positivePredicate, finiteWordLegal, finiteCodeLegal] using hroom
  | cons a controls =>
    have ha := hlow a List.mem_cons_self
    cases controls with
    | nil =>
      have ht : start < n := by simpa using hroom
      have hn : a < n := ha.trans ht
      simp [positivePredicate, finiteWordLegal, finiteCodeLegal, hn, ht, ha.ne]
    | cons b rest =>
      have hb := hlow b (by simp)
      have hab : a ≠ b := by
        intro he
        exact (List.nodup_cons.mp hdup).1 (by simp [he])
      have hroom' : start + rest.length < n := by simpa using hroom
      obtain ⟨hf, hw⟩ := extendPredicate_legal rest start
        (fun c hc => hlow c (by simp [hc])) hroom'
      have ht : start < n := by omega
      have hstep : finiteWordLegal n (toffoliCodes a b start) = true :=
        toffoli_legal (ha.trans ht) (hb.trans ht) ht hab ha.ne hb.ne
      change (extendPredicate start rest).1 = start + ((a :: b :: rest).length - 2) ∧
        finiteWordLegal n (toffoliCodes a b start ++ (extendPredicate start rest).2) = true
      exact ⟨by simpa using hf, legal_append hstep hw⟩

/-- Negative masks and their positive conjunction use disjoint controls and work wires. -/
private theorem computePredicate_legal {n start : ℕ} (controls : List (ℕ × Bool))
    (hdup : (controls.map Prod.fst).Nodup) (hlow : ∀ c ∈ controls, c.1 < start)
    (hroom : start + (controls.length - 2) < n) :
    start ≤ (computePredicate start controls).1 ∧ (computePredicate start controls).1 < n ∧
      finiteWordLegal n (computePredicate start controls).2 = true := by
  obtain ⟨hf, hw⟩ := positivePredicate_legal (controls.map Prod.fst) hdup
    (fun c hc => by
      obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hc
      exact hlow pair hpair) (by simpa using hroom)
  rw [List.length_map] at hf
  have hm : finiteWordLegal n
      ((controls.filter (fun c => !c.2)).map (fun c => FiniteGateCode.x c.1)) = true := by
    apply List.all_eq_true.mpr
    intro g hg
    obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp hg
    have hc := hlow pair (List.mem_filter.mp hp).1
    have hn : pair.1 < n := by omega
    simp [finiteCodeLegal, hn]
  change start ≤ (positivePredicate start (controls.map Prod.fst)).1 ∧
    (positivePredicate start (controls.map Prod.fst)).1 < n ∧
    finiteWordLegal n (_ ++ (positivePredicate start (controls.map Prod.fst)).2) = true
  exact ⟨by omega, by omega, legal_append hm hw⟩

/-- Every returned rotation word uses its target and control legally. -/
private theorem boundedRotation_legal {n c t : ℕ} (hc : c < n) (ht : t < n) (hct : c ≠ t)
    (q : ℚ) (bits depth : ℕ) {word : List FiniteGateCode}
    (h : boundedRotation q bits depth c t = some word) :
    finiteWordLegal n word = true := by
  rcases bounded_rotation_receipt q bits depth c t word h with ⟨_, rfl⟩ | ⟨v, _, rfl, _⟩
  · rfl
  · exact paired_word_legal n c t (searchWordCore v) hc ht hct

/-- With enough search words available, an addressed PREPARE node always returns a legal word. -/
private theorem prepareNode_total {n start target bits depth : ℕ}
    (controls : List (ℕ × Bool)) (hdup : (controls.map Prod.fst).Nodup)
    (hlow : ∀ c ∈ controls, c.1 < start) (hroom : start + (controls.length - 2) < n)
    (htarget : target < start)
    (hsearch : ∀ (q : ℚ) c t, (boundedRotation q bits depth c t).isSome = true) (q : ℚ) :
    ∃ word, prepareNode start target bits depth controls q = some word ∧
      finiteWordLegal n word = true := by
  by_cases hq : q = 0
  · exact ⟨[], by simp [prepareNode, hq], rfl⟩
  obtain ⟨hf, hn, hw⟩ := computePredicate_legal controls hdup hlow hroom
  let flag := (computePredicate start controls).1
  let compute := (computePredicate start controls).2
  have ht : target < n := by omega
  have hct : flag ≠ target := by
    change (computePredicate start controls).1 ≠ target
    omega
  let rotate :=
    if q = 1 / 2 then some (pairedWord flag target halfProbabilityCore)
    else if q = 1 then some (pairedWord flag target fullProbabilityCore)
    else boundedRotation q bits depth flag target
  have hr : ∃ v, rotate = some v ∧ finiteWordLegal n v = true := by
    dsimp only [rotate]
    split
    · exact ⟨_, rfl, paired_word_legal n flag target _ hn ht hct⟩
    split
    · exact ⟨_, rfl, paired_word_legal n flag target _ hn ht hct⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hsearch q flag target)
    exact ⟨v, hv, boundedRotation_legal hn ht hct q bits depth hv⟩
  obtain ⟨v, hv, hlegal⟩ := hr
  refine ⟨compute ++ v ++ finiteWordAdjoint compute, ?_,
    legal_append (legal_append hw hlegal) (legal_adjoint hw)⟩
  by_cases hh : q = 1 / 2
  · have he : pairedWord flag target halfProbabilityCore = v := by
      simpa only [rotate, hh, ↓reduceIte, Option.some.injEq] using hv
    simp [prepareNode, hh, ← he, flag, compute]
  by_cases hq₁ : q = 1
  · have he : pairedWord flag target fullProbabilityCore = v := by
      norm_num [rotate, hq₁] at hv
      exact hv
    norm_num [prepareNode, hq₁, ← he, flag, compute]
  · have he : boundedRotation q bits depth flag target = some v := by
      simpa only [rotate, hh, hq₁, ↓reduceIte] using hv
    have hh' : q ≠ (2 : ℚ)⁻¹ := by simpa only [one_div] using hh
    simp [prepareNode, hq, hh', hq₁, compute, flag, he]

/-- The controlled Pauli templates use only the named control and one data wire. -/
private theorem controlledPauli_legal {n c t : ℕ} (hc : c < n) (ht : t < n)
    (hct : c ≠ t) (p : PauliAxis) : finiteWordLegal n (controlledPauli c t p) = true := by
  cases p <;> simp [controlledPauli, finiteWordLegal, finiteCodeLegal, hc, ht, hct]

/-- A SELECT node is legal when its addressed data segment precedes the work flag. -/
private theorem selectNode_legal {n start data phase : ℕ} (controls : List (ℕ × Bool))
    (hdup : (controls.map Prod.fst).Nodup) (hlow : ∀ c ∈ controls, c.1 < start)
    (hroom : start + (controls.length - 2) < n)
    (p : List PauliAxis) (hdata : data + p.length ≤ start) :
    finiteWordLegal n (selectNode start data controls phase p) = true := by
  obtain ⟨hf, hn, hw⟩ := computePredicate_legal controls hdup hlow hroom
  let flag := (computePredicate start controls).1
  have hphase : finiteWordLegal n (List.replicate (2 * phase) (.t flag)) = true := by
    apply List.all_eq_true.mpr
    intro g hg
    obtain rfl := (List.mem_replicate.mp hg).2
    simpa [finiteCodeLegal] using hn
  have hp : finiteWordLegal n (p.zipIdx.flatMap (fun b => controlledPauli flag (data + b.2) b.1))
      = true := by
    apply List.all_eq_true.mpr
    intro g hg
    obtain ⟨b, hb, hgate⟩ := List.mem_flatMap.mp hg
    have hi : b.2 < p.length := by simpa using List.snd_lt_of_mem_zipIdx hb
    have ht : data + b.2 < start := by omega
    have ht' : data + b.2 < n := ht.trans (hf.trans_lt hn)
    have hne : flag ≠ data + b.2 := ne_of_gt (ht.trans_le hf)
    exact (List.all_eq_true.mp (controlledPauli_legal hn ht' hne b.1)) _ hgate
  exact legal_append (legal_append (legal_append hw hphase) hp) (legal_adjoint hw)

/-- An ordered block test followed by up to two distinct label controls fits the
compiler's work register. -/
private theorem block_controls_legal (m n index : ℕ) (extra : List (ℕ × Bool))
    (hdup : (extra.map Prod.fst).Nodup) (hlen : extra.length ≤ 2)
    (hrange : ∀ pair ∈ extra, m ≤ pair.1 ∧ pair.1 ≤ m + 1) :
    let controls := (List.range m).map (fun k => (k, index.testBit k)) ++ extra
    (controls.map Prod.fst).Nodup ∧ (∀ c ∈ controls, c.1 < m + 2 + n) ∧
      m + 2 + n + (controls.length - 2) < 2 * m + n + 4 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.map_append, List.map_map, Function.comp_def]
    change ((List.range m).map id ++ extra.map Prod.fst).Nodup
    rw [List.map_id]
    apply List.nodup_append'.2
    refine ⟨List.nodup_range, hdup, ?_⟩
    apply List.disjoint_left.mpr
    intro wire hw he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact (Nat.not_lt_of_ge (hrange p hp).1) (List.mem_range.mp hw)
  · intro pair hp
    rcases List.mem_append.mp hp with hb | he
    · obtain ⟨wire, hw, rfl⟩ := List.mem_map.mp hb
      have := List.mem_range.mp hw
      omega
    · have := (hrange pair he).2
      omega
  · simp only [List.length_append, List.length_map, List.length_range]
    omega

/-- Once the local search always succeeds, every legal-size block assembles into
address-checked PREPARE and SELECT words. -/
private theorem compileBlock_total (m n bits depth index : ℕ) (α : ℚ) (b : RawG14Block)
    (c : Coefficients) (hp : b.p.length = n) (hq : b.q.length = n)
    (hsearch : ∀ (q : ℚ) c t, (boundedRotation q bits depth c t).isSome = true) :
    ∃ word, compileBlock m n bits depth index α b c = some word ∧
      finiteWordLegal (2 * m + n + 4) word.1 = true ∧
      finiteWordLegal (2 * m + n + 4) word.2 = true := by
  let W := 2 * m + n + 4
  let block := (List.range m).map (fun k => (k, index.testBit k))
  let tree := preparationTree α c
  have hbase := block_controls_legal m n index [] (by simp) (by simp) (by simp)
  have hshape (x : Bool) := block_controls_legal m n index [(m, x)]
    (by simp) (by simp) (by simp)
  have hlabels (x y : Bool) := block_controls_legal m n index [(m, x), (m + 1, y)]
    (by simp) (by simp) (by simp)
  obtain ⟨r₀, hr₀, hl₀⟩ := prepareNode_total (n := W) (target := m) block
    (by simpa [block] using hbase.1) (by simpa [block] using hbase.2.1)
    (by simpa [block] using hbase.2.2) (by omega) hsearch tree.root
  obtain ⟨r₁, hr₁, hl₁⟩ := prepareNode_total (n := W) (target := m + 1) (block ++ [(m, false)])
    (hshape false).1 (hshape false).2.1 (hshape false).2.2 (by omega) hsearch tree.left
  obtain ⟨r₂, hr₂, hl₂⟩ := prepareNode_total (n := W) (target := m + 1) (block ++ [(m, true)])
    (hshape true).1 (hshape true).2.1 (hshape true).2.2 (by omega) hsearch tree.right
  let s₁ := selectNode (m + 2 + n) (m + 2) (block ++ [(m, false), (m + 1, true)]) 2 []
  let s₂ := selectNode (m + 2 + n) (m + 2) (block ++ [(m, true), (m + 1, false)])
    (if (decide (c.c₁ < 0)) ^^ b.pNegative then 3 else 1) b.p
  let s₃ := selectNode (m + 2 + n) (m + 2) (block ++ [(m, true), (m + 1, true)])
    (if (decide (c.c₂ < 0)) ^^ b.qNegative then 2 else 0) b.q
  have h₁ : finiteWordLegal W s₁ = true :=
    selectNode_legal _ (hlabels false true).1 (hlabels false true).2.1
      (hlabels false true).2.2 [] (by simp)
  have h₂ : finiteWordLegal W s₂ = true :=
    selectNode_legal _ (hlabels true false).1 (hlabels true false).2.1
      (hlabels true false).2.2 b.p (by simp [hp])
  have h₃ : finiteWordLegal W s₃ = true :=
    selectNode_legal _ (hlabels true true).1 (hlabels true true).2.1
      (hlabels true true).2.2 b.q (by simp [hq])
  refine ⟨(r₀ ++ r₁ ++ r₂, s₁ ++ s₂ ++ s₃), ?_,
    legal_append (legal_append hl₀ hl₁) hl₂, legal_append (legal_append h₁ h₂) h₃⟩
  simp [compileBlock, block, tree, s₁, s₂, s₃, hr₀, hr₁, hr₂]

/-- A list of successful certified computations yields a list of their certified outputs. -/
private theorem mapM_some_certified {α β : Type} (xs : List α) (f : α → Option β)
    (good : β → Prop) (h : ∀ x ∈ xs, ∃ y, f x = some y ∧ good y) :
    ∃ ys, xs.mapM f = some ys ∧ ∀ y ∈ ys, good y := by
  induction xs with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨y, hy, hg⟩ := h x List.mem_cons_self
    obtain ⟨ys, hys, hs⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨y :: ys, by simp [hy, hys], by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hg
      · exact hs z hz⟩

/-- Address legality of each segment implies legality of their concatenation. -/
private theorem flatMap_legal {α : Type} {n : ℕ} (xs : List α)
    (f : α → List FiniteGateCode) (h : ∀ x ∈ xs, finiteWordLegal n (f x) = true) :
    finiteWordLegal n (xs.flatMap f) = true := by
  apply List.all_eq_true.mpr
  intro g hg
  obtain ⟨x, hx, hg⟩ := List.mem_flatMap.mp hg
  exact (List.all_eq_true.mp (h x hx)) _ hg

/-- The raw validation path ensures that every listed row has the declared data width. -/
private theorem legal_raw_block_lengths {r : RawG14Input} (hr : r.legal = true)
    (b : RawG14Block) (hb : b ∈ r.blocks) :
    b.p.length = r.dataWires ∧ b.q.length = r.dataWires := by
  simp only [RawG14Input.legal, Bool.and_eq_true, List.all_eq_true] at hr
  have h := hr.2 b hb
  simp only [RawG14Block.legal, decide_eq_true_eq] at h
  exact ⟨h.2.1, h.2.2.1⟩

/-- A legal raw input always reaches the rational setup and a sufficient common depth
removes the remaining rotation failures for every block. -/
theorem raw_compiler_sufficient_depth :
    ∃ C : ℕ, ∀ (r : RawG14Input) (setup : RawSetup) (depth : ℕ),
      r.legal = true → computeRawSetup r = some setup →
      let bits := (512 * setup.scale * sharedRadius r / r.accuracy).num.natAbs.log2 + 1
      C * (bits + 1) ^ 4 ≤ depth → (compileRawBounded r depth).isSome = true := by
  obtain ⟨C, hC⟩ := bounded_rotation_uniform_total
  refine ⟨C, ?_⟩
  intro r setup depth hr hsetup bits hdepth
  let rows := (r.blocks.zip setup.coefficients).zipIdx
  let W := 2 * r.labelWires + r.dataWires + 4
  let run := fun row : (RawG14Block × Coefficients) × ℕ =>
    compileBlock r.labelWires r.dataWires bits depth row.2 setup.scale row.1.1 row.1.2
  let good := fun word : List FiniteGateCode × List FiniteGateCode =>
    finiteWordLegal W word.1 = true ∧ finiteWordLegal W word.2 = true
  have hrow : ∀ row ∈ rows, ∃ word, run row = some word ∧ good word := by
    intro row hrow
    have hpair := List.fst_mem_of_mem_zipIdx hrow
    have hblock : row.1.1 ∈ r.blocks := (List.of_mem_zip hpair).1
    obtain ⟨hp, hq⟩ := legal_raw_block_lengths hr _ hblock
    exact compileBlock_total _ _ _ _ _ _ _ _ hp hq (fun q c t => hC q bits depth c t hdepth)
  obtain ⟨compiled, hc, hgood⟩ := mapM_some_certified rows run good hrow
  let out : FiniteSetup := ⟨W, setup.scale, compiled.flatMap Prod.fst, compiled.flatMap Prod.snd⟩
  have hrout : assembleRaw r depth = some out := by
    simp [assembleRaw, hsetup, rows, run, W, out, hc, bits]
  have hprep : finiteWordLegal W out.prepare = true :=
    flatMap_legal compiled Prod.fst (fun x hx => (hgood x hx).1)
  have hselect : finiteWordLegal W out.select = true :=
    flatMap_legal compiled Prod.snd (fun x hx => (hgood x hx).2)
  have hout : finiteWordLegal out.wires out.forward = true :=
    legal_append (legal_append hprep hselect) (legal_adjoint hprep)
  simp [compileRawBounded, hrout, hout]

/-- Every legal raw input has a successful finite-search depth. -/
theorem raw_compile_halts (r : RawG14Input) (hr : r.legal = true) :
    ∃ depth, (compileRawBounded r depth).isSome = true := by
  obtain ⟨C, hC⟩ := raw_compiler_sufficient_depth
  have hs : (computeRawSetup r).isSome = true := by simp [computeRawSetup, hr]
  obtain ⟨setup, hsetup⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨_, hC r setup _ hr hsetup le_rfl⟩

/-- Search ascending depths with a proof-erased termination certificate and return
the actual legal bounded compiler output. -/
def compileRawTotal (r : RawG14Input) (hr : r.legal = true) : FiniteSetup :=
  (compileRawBounded r (Nat.find (raw_compile_halts r hr))).get
    (Nat.find_spec (raw_compile_halts r hr))

/-- The total front end returns exactly the successful bounded-search output. -/
theorem compileRawTotal_receipt (r : RawG14Input) (hr : r.legal = true) :
    compileRawBounded r (Nat.find (raw_compile_halts r hr)) = some (compileRawTotal r hr) :=
  (Option.some_get (Nat.find_spec (raw_compile_halts r hr))).symm

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup
