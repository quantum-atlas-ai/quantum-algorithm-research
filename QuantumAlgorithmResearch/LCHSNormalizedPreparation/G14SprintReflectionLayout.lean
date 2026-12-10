module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintReflections
public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetupCompile
public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSourceMask
import Mathlib.Data.List.Nodup
import Lean.Elab.Tactic.Omega

/-! # A fixed clean reflection layout for each emitted G14 preparation word -/

public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution

open Matrix G14SprintSetup ThreeTerm
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits
open Qatlib.Foundations.PureStateMath

/-- Leave the emitted addresses in place and allocate one new flag and one work rail. -/
abbrev reflectionWidth (n : ℕ) : ℕ := n + n + 1

/-- The old physical wires keep exactly their compiled addresses. -/
@[expose] def retainedWire {n : ℕ} (i : Fin n) : Fin (reflectionWidth n) :=
  ⟨i.val, by unfold reflectionWidth; have := i.isLt; omega⟩

/-- The zero-pattern computation uses the first newly allocated wire as its phase flag. -/
def extraFlag (n : ℕ) : Fin (reflectionWidth n) := ⟨n, by unfold reflectionWidth; omega⟩

/-- The other new wires are clean scratch, disjoint from the old physical register and flag. -/
def extraScratch (n : ℕ) : List (Fin (reflectionWidth n)) :=
  (List.finRange n).map fun i => ⟨n + 1 + i.val, by unfold reflectionWidth; have := i.isLt; omega⟩

/-- Marking a zero source tests every old wire, including the old compiler's local scratch. -/
def retainedWires (n : ℕ) : List (Fin (reflectionWidth n)) :=
  (List.finRange n).map retainedWire

/-- The reserved addresses are all distinct, with no overlap between data and new scratch. -/
theorem reflectionLayout_nodup (n : ℕ) :
    (retainedWires n ++ extraFlag n :: extraScratch n).Nodup := by
  unfold retainedWires extraScratch
  apply List.nodup_append'.2
  refine ⟨(List.nodup_finRange n).map ?_, List.nodup_cons.2 ⟨?_, ?_⟩, ?_⟩
  · intro a b h
    exact Fin.ext (congrArg (fun i : Fin (reflectionWidth n) => i.val) h)
  · intro h
    obtain ⟨i, _, hi⟩ := List.mem_map.mp h
    have he := congrArg Fin.val hi
    simp only [extraFlag] at he
    omega
  · apply (List.nodup_finRange n).map
    intro a b h
    apply Fin.ext
    have he := congrArg Fin.val h
    change n + 1 + a.val = n + 1 + b.val at he
    omega
  · intro v hv hv'
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    rcases List.mem_cons.mp hv' with he | he
    · have hv := congrArg Fin.val he
      have := i.isLt
      simp only [retainedWire, extraFlag] at hv
      omega
    · obtain ⟨j, _, hj⟩ := List.mem_map.mp he
      have hv := congrArg Fin.val hj
      have := i.isLt
      simp only [retainedWire] at hv
      omega

/-- Every physical wire lies in the old register, the new flag, or the new scratch. -/
theorem reflectionLayout_cover (n : ℕ) (w : Fin (reflectionWidth n)) :
    w ∈ retainedWires n ∨ w = extraFlag n ∨ w ∈ extraScratch n := by
  rcases lt_trichotomy w.val n with h | h | h
  · left
    exact List.mem_map.mpr ⟨⟨w.val, h⟩, List.mem_finRange _, Fin.ext rfl⟩
  · exact Or.inr (Or.inl (Fin.ext h))
  · right
    right
    unfold extraScratch
    have hw := w.isLt
    change w.val < n + n + 1 at hw
    let i : Fin n := ⟨w.val - (n + 1), by omega⟩
    refine List.mem_map.mpr ⟨i, List.mem_finRange _, Fin.ext ?_⟩
    change n + 1 + (w.val - (n + 1)) = w.val
    omega

/-- One source word checks the whole original register and returns the new clean workspace. -/
def sourceReflectionCodes (n : ℕ) : List FiniteGateCode :=
  thermalZeroReflection (retainedWires n) (extraFlag n) (extraScratch n)

/-- One success word checks exactly the two specified label wires. -/
def successReflectionCodes {n : ℕ} (hi lo : Fin n) : List FiniteGateCode :=
  thermalZeroReflection [retainedWire hi, retainedWire lo] (extraFlag n) []

/-- The source word is legal at the specified padded width. -/
theorem sourceReflectionCodes_legal (n : ℕ) :
    finiteWordLegal (reflectionWidth n) (sourceReflectionCodes n) = true :=
  thermalZeroReflection_legal _ _ _ (reflectionLayout_nodup n)
    (by simp [retainedWires, extraScratch])

/-- With the new workspace clean, the emitted source reflection negates the full zero
basis state and preserves every other amplitude on the same register. -/
theorem sourceReflection_fullZero (n : ℕ) :
    ∃ word, reflectionBody (reflectionWidth n) .sourceReflection (sourceReflectionCodes n) =
        some word ∧
      (∀ B (ψ : QState (Reg (reflectionWidth n))),
        (∀ x, (¬(x (extraFlag n) = false ∧ ∀ w ∈ extraScratch n, x w = false)) → ψ x = 0) →
        executeWord B word ψ = fun x => (if x = ZeroStr (reflectionWidth n) then (-1 : ℂ)
          else 1) * ψ x) := by
  obtain ⟨word, hd, _, hr, _⟩ := physicalZeroReflection .sourceReflection (retainedWires n)
    (extraFlag n) (extraScratch n) (reflectionLayout_nodup n)
    (by simp [retainedWires, extraScratch])
  refine ⟨word, hd, ?_⟩
  intro B ψ hψ
  rw [hr B ψ hψ]
  funext x
  by_cases hc : x (extraFlag n) = false ∧ ∀ w ∈ extraScratch n, x w = false
  · have he : (∀ c ∈ retainedWires n, x c = false) ↔ x = ZeroStr (reflectionWidth n) := by
      constructor
      · intro h
        funext w
        rcases reflectionLayout_cover n w with hw | rfl | hw
        · exact h w hw
        · exact hc.1
        · exact hc.2 w hw
      · rintro rfl c _
        rfl
    by_cases hz : x = ZeroStr (reflectionWidth n)
    · rw [ite_eq_left (he.mpr hz), ite_eq_left hz]
    · rw [ite_eq_right (fun h => hz (he.mp h)), ite_eq_right hz]
  · simp [hψ x hc]

/-- Distinct success labels have legal addresses and use only the shared clean phase flag. -/
theorem successReflectionCodes_legal {n : ℕ} (hi lo : Fin n) (h : hi ≠ lo) :
    finiteWordLegal (reflectionWidth n) (successReflectionCodes hi lo) = true := by
  apply thermalZeroReflection_legal
  · have hne : retainedWire hi ≠ retainedWire lo := fun he =>
      h (Fin.ext (congrArg (fun i : Fin (reflectionWidth n) => i.val) he))
    have hf (i : Fin n) : retainedWire i ≠ extraFlag n := by
      intro he
      exact (Nat.ne_of_lt i.isLt) (congrArg Fin.val he)
    simp [hne, hf]
  · simp

/-- Every successful bounded compiler result has the original register layout advertised
by the front end. -/
theorem boundedSetup_width (raw : RawG14Input) (depth : ℕ) (out : FiniteSetup)
    (h : compileRawBounded raw depth = some out) :
    out.wires = 2 * raw.labelWires + raw.dataWires + 4 := by
  unfold compileRawBounded at h
  obtain ⟨candidate, hbuild, hcheck⟩ := Option.bind_eq_some_iff.mp h
  split at hcheck
  · have hsame := Option.some.inj hcheck
    subst out
    unfold Emission.assembleRaw at hbuild
    obtain ⟨_, _, hrows⟩ := Option.bind_eq_some_iff.mp hbuild
    obtain ⟨_, _, hout⟩ := Option.bind_eq_some_iff.mp hrows
    exact congrArg FiniteSetup.wires (Option.some.inj hout).symm
  · cases hcheck

/-- The source reflection's actual gate list uses a linear number of native instructions. -/
theorem sourceReflectionCodes_length (n : ℕ) :
    (sourceReflectionCodes n).length =
      2 * (2 * n + (if n ≤ 1 then 1 else 15 * (2 * n - 3))) + 4 := by
  have h := (thermalZeroReflection_cost (retainedWires n) (extraFlag n) (extraScratch n)
    (by simp [retainedWires, extraScratch])).1
  simpa [(finiteCodeCircuit_counts (reflectionWidth n) _).2, sourceReflectionCodes,
    retainedWires] using h

/-- The two-label success predicate uses exactly 42 paid native instructions in this layout. -/
theorem successReflectionCodes_length {n : ℕ} (hi lo : Fin n) :
    (successReflectionCodes hi lo).length = 42 := by
  have h := (thermalZeroReflection_cost [retainedWire hi, retainedWire lo] (extraFlag n) []
    (by simp)).1
  simpa [(finiteCodeCircuit_counts (reflectionWidth n) _).2, successReflectionCodes] using h

/-- A previously valid finite code stays valid when only extra wires are appended. -/
private theorem finiteCodeLegal_extend {n q : ℕ} (hn : n ≤ q) (g : FiniteGateCode)
    (hg : finiteCodeLegal n g = true) : finiteCodeLegal q g = true := by
  cases g <;> simp [finiteCodeLegal] at hg ⊢ <;> omega

/-- A completed setup places the known-source mask before the ordinary input call.
The full masked preparation is reversed inside every physical amplification block. -/
def emitFiniteMaskedShot (out : FiniteSetup) (hi lo : Fin out.wires)
    (mask : List (Fin (reflectionWidth out.wires))) (rounds : ℕ) :
    Option (Word (reflectionWidth out.wires)) := do
  let body ← decodeSharedBody (reflectionWidth out.wires) out.forward
  let source ← reflectionBody (reflectionWidth out.wires) .sourceReflection
    (sourceReflectionCodes out.wires)
  let mark ← reflectionBody (reflectionWidth out.wires) .successReflection
    (successReflectionCodes hi lo)
  pure (amplifiedPhysicalWord (sourceMaskWord mask ++ .inputF :: body) source mark rounds)

/-- The original zero-source interface is the empty-mask instance. -/
def emitFiniteShot (out : FiniteSetup) (hi lo : Fin out.wires) (rounds : ℕ) :
    Option (Word (reflectionWidth out.wires)) :=
  emitFiniteMaskedShot out hi lo [] rounds

/-- Every successful raw compile and distinct label pair gives a physical shot.
The known mask is paid in the initial preparation and twice in every amplified round. -/
theorem emitFiniteMaskedShot_success (raw : RawG14Input) (depth : ℕ) (out : FiniteSetup)
    (hraw : compileRawBounded raw depth = some out) (hi lo : Fin out.wires) (hne : hi ≠ lo)
    (mask : List (Fin (reflectionWidth out.wires)))
    (rounds : ℕ) :
    ∃ word : Word (reflectionWidth out.wires),
      emitFiniteMaskedShot out hi lo mask rounds = some word ∧
      (∀ op ∈ word, opcodeLegal op) ∧
      quantumCharge .forward word = rounds + 1 ∧ quantumCharge .adjoint word = rounds ∧
      quantumCharge .native word = (mask.length + out.forward.length) +
        rounds * ((successReflectionCodes hi lo).length + (mask.length + out.forward.length) +
          (sourceReflectionCodes out.wires).length + (mask.length + out.forward.length)) := by
  have hlegal := (compiled_inverse raw depth out hraw (Ket (ZeroStr out.wires))).1
  have hp : finiteWordLegal (reflectionWidth out.wires) out.forward = true := by
    apply List.all_eq_true.mpr
    intro g hg
    exact finiteCodeLegal_extend (by unfold reflectionWidth; omega) g (List.all_eq_true.mp hlegal g hg)
  obtain ⟨body, hb, hbl, _, hbf, hba, hbn⟩ := decodeSharedBody_legalWord out.forward hp
  obtain ⟨source, hs, hsl, hsc, hsf, hsa, _⟩ := reflectionBody_semantics .sourceReflection _
    (sourceReflectionCodes_legal out.wires)
  obtain ⟨mark, hm, hml, hmc, hmf, hma, _⟩ := reflectionBody_semantics .successReflection _
    (successReflectionCodes_legal hi lo hne)
  let prepare := sourceMaskWord mask ++ .inputF :: body
  obtain ⟨hmf₀, hmb₀, hmn₀⟩ := sourceMask_charge mask
  have hf : quantumCharge .forward prepare = 1 := by
    dsimp only [prepare]
    rw [quantumCharge_append, hmf₀, Nat.zero_add]
    simpa [quantumCharge, opcodeCharge] using hbf
  have ha : quantumCharge .adjoint prepare = 0 := by
    dsimp only [prepare]
    rw [quantumCharge_append, hmb₀, Nat.zero_add]
    simpa [quantumCharge, opcodeCharge] using hba
  have hn : quantumCharge .native prepare = mask.length + out.forward.length := by
    dsimp only [prepare]
    rw [quantumCharge_append, hmn₀]
    congr 1
    simpa [quantumCharge, opcodeCharge] using hbn
  have hslen : source.length = (sourceReflectionCodes out.wires).length := by
    simpa [realizedCircuit, finiteCodeCircuit] using congrArg List.length (hsc 1)
  have hmlen : mark.length = (successReflectionCodes hi lo).length := by
    simpa [realizedCircuit, finiteCodeCircuit] using congrArg List.length (hmc 1)
  have hsn : quantumCharge .native source = (sourceReflectionCodes out.wires).length := by
    simpa [hsf, hsa, hslen] using quantumCharge_partition source
  have hmn : quantumCharge .native mark = (successReflectionCodes hi lo).length := by
    simpa [hmf, hma, hmlen] using quantumCharge_partition mark
  have hpl : ∀ op ∈ prepare, opcodeLegal op := by
    intro op hop
    rcases List.mem_append.mp hop with hl | hr
    · exact sourceMask_legal mask op hl
    · exact List.forall_mem_cons.mpr ⟨trivial, hbl⟩ op hr
  refine ⟨amplifiedPhysicalWord prepare source mark rounds, ?_,
    amplifiedPhysicalWord_legal _ _ _ hpl hsl hml rounds, ?_, ?_, ?_⟩
  · simp [emitFiniteMaskedShot, hb, hs, hm, prepare]
  · simp [amplifiedPhysicalWord_charge, adjointCounter, hf, ha, hsf, hmf, Nat.add_comm]
  · simp [amplifiedPhysicalWord_charge, adjointCounter, hf, ha, hsa, hma]
  · simp [amplifiedPhysicalWord_charge, adjointCounter, hn, hsn, hmn]

/-- The empty-mask emitter has the original precise directional and native counters. -/
theorem emitFiniteShot_success (raw : RawG14Input) (depth : ℕ) (out : FiniteSetup)
    (hraw : compileRawBounded raw depth = some out) (hi lo : Fin out.wires) (hne : hi ≠ lo)
    (rounds : ℕ) :
    ∃ word : Word (reflectionWidth out.wires), emitFiniteShot out hi lo rounds = some word ∧
      (∀ op ∈ word, opcodeLegal op) ∧
      quantumCharge .forward word = rounds + 1 ∧ quantumCharge .adjoint word = rounds ∧
      quantumCharge .native word = out.forward.length +
        rounds * ((successReflectionCodes hi lo).length + out.forward.length +
          (sourceReflectionCodes out.wires).length + out.forward.length) := by
  simpa only [emitFiniteShot, List.length_nil, Nat.zero_add] using
    emitFiniteMaskedShot_success raw depth out hraw hi lo hne [] rounds

/-- Compile a raw input into an amplified shot with both labels inferred from the actual
compiler layout and the extra reflection work made part of the returned width. -/
def emitCheckedRawShot (raw : RawG14Input) (depth rounds : ℕ) :
    Option ((q : ℕ) × Word q) := do
  let out ← compileRawBounded raw depth
  if h : raw.labelWires + 1 < out.wires then
    let shot ← emitFiniteShot out ⟨raw.labelWires, by omega⟩ ⟨raw.labelWires + 1, h⟩ rounds
    pure ⟨reflectionWidth out.wires, shot⟩
  else none

/-- Once the front end produces its bounded setup, selecting the source and success reflections
requires no further assumption about the input or any caller-supplied gate list. -/
theorem emitCheckedRawShot_success (raw : RawG14Input) (depth : ℕ) (out : FiniteSetup)
    (hraw : compileRawBounded raw depth = some out) (rounds : ℕ) :
    ∃ word : Word (reflectionWidth out.wires),
      emitCheckedRawShot raw depth rounds = some ⟨reflectionWidth out.wires, word⟩ ∧
      (∀ op ∈ word, opcodeLegal op) ∧
      quantumCharge .forward word = rounds + 1 ∧ quantumCharge .adjoint word = rounds ∧
      quantumCharge .native word = out.forward.length +
        rounds * (42 + out.forward.length + (sourceReflectionCodes out.wires).length +
          out.forward.length) := by
  have hwidth := boundedSetup_width raw depth out hraw
  have h : raw.labelWires + 1 < out.wires := by omega
  let hi : Fin out.wires := ⟨raw.labelWires, by omega⟩
  let lo : Fin out.wires := ⟨raw.labelWires + 1, h⟩
  have hne : hi ≠ lo := by
    intro e
    have hval := congrArg Fin.val e
    change raw.labelWires = raw.labelWires + 1 at hval
    omega
  obtain ⟨word, hw, hl, hf, ha, hn⟩ := emitFiniteShot_success raw depth out hraw hi lo hne rounds
  refine ⟨word, ?_, hl, hf, ha, ?_⟩
  · simp [emitCheckedRawShot, hraw, h, hi, lo, hw]
  · simpa only [successReflectionCodes_length] using hn

/-- The data wires begin after the block labels and the two PREPARE/SELECT label wires. -/
@[expose] def rawSourceDataWire (raw : RawG14Input) (out : FiniteSetup)
    (fit : raw.labelWires + 2 + raw.dataWires ≤ out.wires) (i : Fin raw.dataWires) :
    Fin (reflectionWidth out.wires) :=
  retainedWire ⟨raw.labelWires + 2 + i.val, by have := i.isLt; omega⟩

/-- Appending reflection workspace keeps each designated data address fixed. -/
theorem rawSourceDataWire_val (raw : RawG14Input) (out : FiniteSetup)
    (fit : raw.labelWires + 2 + raw.dataWires ≤ out.wires) (i : Fin raw.dataWires) :
    (rawSourceDataWire raw out fit i).val = raw.labelWires + 2 + i.val := rfl

/-- One X is emitted for each one in the supplied computational-basis data string. -/
def rawSourceMask (raw : RawG14Input) (out : FiniteSetup)
    (fit : raw.labelWires + 2 + raw.dataWires ≤ out.wires) (i₀ : Reg raw.dataWires) :
    List (Fin (reflectionWidth out.wires)) :=
  ((List.finRange raw.dataWires).filter i₀).map (rawSourceDataWire raw out fit)

/-- The raw known-source word writes exactly the specified ones and leaves every other
physical bit zero, including the labels and both sets of scratch wires. -/
theorem rawSourceMask_basis (raw : RawG14Input) (out : FiniteSetup)
    (fit : raw.labelWires + 2 + raw.dataWires ≤ out.wires) (i₀ : Reg raw.dataWires)
    (w : Fin (reflectionWidth out.wires)) :
    sourceMaskBits (rawSourceMask raw out fit i₀) (ZeroStr _) w = true ↔
      ∃ i, i₀ i = true ∧ rawSourceDataWire raw out fit i = w := by
  have hinj : Function.Injective (rawSourceDataWire raw out fit) := by
    intro a b h
    apply Fin.ext
    have hv := congrArg Fin.val h
    change raw.labelWires + 2 + a.val = raw.labelWires + 2 + b.val at hv
    omega
  have hn : (rawSourceMask raw out fit i₀).Nodup :=
    ((List.nodup_finRange _).filter _).map hinj
  rw [sourceMaskBits_apply _ hn]
  simp [ZeroStr, rawSourceMask, List.mem_map, List.mem_filter, List.mem_finRange]

/-- Emit a checked raw shot for the designated basis string, still starting the
controller from zero on every visit. -/
def emitCheckedRawMaskedShot (raw : RawG14Input) (depth : ℕ) (i₀ : Reg raw.dataWires)
    (rounds : ℕ) : Option ((q : ℕ) × Word q) := do
  let out ← compileRawBounded raw depth
  if fit : raw.labelWires + 2 + raw.dataWires ≤ out.wires then
    let shot ← emitFiniteMaskedShot out ⟨raw.labelWires, by omega⟩
      ⟨raw.labelWires + 1, by omega⟩ (rawSourceMask raw out fit i₀) rounds
    pure ⟨reflectionWidth out.wires, shot⟩
  else none

/-- The original preparation is a literal initial segment even after adding later rounds. -/
private theorem amplifiedPhysicalWord_prefix {q : ℕ} (prepare source mark : Word q) (r : ℕ) :
    ∃ rest, amplifiedPhysicalWord prepare source mark r = prepare ++ rest := by
  induction r with
  | zero => exact ⟨[], by simp [amplifiedPhysicalWord]⟩
  | succ r ih =>
    obtain ⟨rest, hr⟩ := ih
    exact ⟨rest ++ physicalAmplificationBlock prepare source mark, by
      rw [amplifiedPhysicalWord, hr, List.append_assoc]⟩

/-- Inspect the actual checked shot's first oracle call. It reads the designated physical
basis column, using the mask generated by the specified raw data string. -/
theorem emitCheckedRawMaskedShot_execute (raw : RawG14Input) (depth : ℕ) (out : FiniteSetup)
    (hraw : compileRawBounded raw depth = some out) (i₀ : Reg raw.dataWires) (r : ℕ)
    (fit : raw.labelWires + 2 + raw.dataWires ≤ out.wires)
    (word : Word (reflectionWidth out.wires))
    (hword : emitCheckedRawMaskedShot raw depth i₀ r = some ⟨reflectionWidth out.wires, word⟩) :
    let mask := rawSourceMask raw out fit i₀
    ∃ tail : Word (reflectionWidth out.wires),
      word = sourceMaskWord mask ++ .inputF :: tail ∧
      ∀ B : Matrix (Reg (reflectionWidth out.wires)) (Reg (reflectionWidth out.wires)) ℂ,
        executeWord B word (Ket (ZeroStr _)) =
          executeWord B tail (B *ᵥ Ket (sourceMaskBits mask (ZeroStr _))) := by
  simp only [emitCheckedRawMaskedShot, hraw, Option.bind_eq_bind, Option.bind_some,
    dite_eq_left fit] at hword
  obtain ⟨w, he, hs⟩ := Option.bind_eq_some_iff.mp hword
  have hw : w = word := by
    change some (⟨reflectionWidth out.wires, w⟩ : (q : ℕ) × Word q) =
      some ⟨reflectionWidth out.wires, word⟩ at hs
    cases hs
    rfl
  subst w
  unfold emitFiniteMaskedShot at he
  obtain ⟨body, _, hbody⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨source, _, hsource⟩ := Option.bind_eq_some_iff.mp hbody
  obtain ⟨mark, _, hmark⟩ := Option.bind_eq_some_iff.mp hsource
  have hActual := Option.some.inj hmark
  obtain ⟨rest, hr⟩ := amplifiedPhysicalWord_prefix
    (sourceMaskWord (rawSourceMask raw out fit i₀) ++ .inputF :: body) source mark r
  have hPrefix : word = sourceMaskWord (rawSourceMask raw out fit i₀) ++
      .inputF :: (body ++ rest) := by
    rw [← hActual, hr]
    simp only [List.append_assoc, List.cons_append]
  exact ⟨body ++ rest, hPrefix, fun B => hPrefix.symm ▸ maskedPreparation_execute B _ _⟩

/-- The checked raw emitter uses the chosen input string and retains all directional
query counts. Every one bit adds one native gate initially and two per round. -/
theorem emitCheckedRawMaskedShot_success (raw : RawG14Input) (depth : ℕ) (out : FiniteSetup)
    (hraw : compileRawBounded raw depth = some out) (i₀ : Reg raw.dataWires) (rounds : ℕ) :
    let weight := ((List.finRange raw.dataWires).filter i₀).length
    ∃ word : Word (reflectionWidth out.wires),
      emitCheckedRawMaskedShot raw depth i₀ rounds = some ⟨reflectionWidth out.wires, word⟩ ∧
      (∀ op ∈ word, opcodeLegal op) ∧
      quantumCharge .forward word = rounds + 1 ∧ quantumCharge .adjoint word = rounds ∧
      quantumCharge .native word = (weight + out.forward.length) +
        rounds * (42 + (weight + out.forward.length) + (sourceReflectionCodes out.wires).length +
          (weight + out.forward.length)) := by
  have hwidth := boundedSetup_width raw depth out hraw
  have fit : raw.labelWires + 2 + raw.dataWires ≤ out.wires := by omega
  let hi : Fin out.wires := ⟨raw.labelWires, by omega⟩
  let lo : Fin out.wires := ⟨raw.labelWires + 1, by omega⟩
  have hne : hi ≠ lo := by
    intro e
    have hval := congrArg Fin.val e
    change raw.labelWires = raw.labelWires + 1 at hval
    omega
  obtain ⟨word, hw, hl, hf, ha, hn⟩ := emitFiniteMaskedShot_success raw depth out hraw hi lo hne
    (rawSourceMask raw out fit i₀) rounds
  refine ⟨word, ?_, hl, hf, ha, ?_⟩
  · simp [emitCheckedRawMaskedShot, hraw, fit, hi, lo, hw]
  · simpa only [successReflectionCodes_length, rawSourceMask, List.length_map] using hn

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.SprintExecution
