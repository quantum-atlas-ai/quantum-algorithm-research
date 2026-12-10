module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetupRaw
public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetupRotation
public import QuantumAlgorithmResearch.Concepts.BitWordCompiler.NativeRotationSearch
-- The local search exports its certificate but omits the two matrix defining equations.
-- Use its bodies in proofs here and export the circuit interface below.
import all QuantumAlgorithmResearch.Concepts.BitWordCompiler.NativeRotationSearch
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Bounded finite setup compiler for the G14 rational input

The compiler uses the exact Public gate alphabet, one clean conjunction
ladder, and literal reversal for the inverse. This version calls the
existing depth-bounded exact search and propagates a search failure.
-/

@[expose] public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup

open QuantumAlgorithmResearch.LCHSNormalizedPreparation
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo
  (tPhase tPhaseInv tPhase_mul_inv tPhase_pow_eight)
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo.CliffordT
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo.SU2
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BlockEncoding.LCU
open Matrix

/-- The cosine numerator of the doubled Cayley rotation. -/
def doubledCayleyCos (x : ℚ) : ℚ := 1 - 6 * x ^ 2 + x ^ 4

/-- The sine numerator of the doubled Cayley rotation. -/
def doubledCayleySin (x : ℚ) : ℚ := 4 * x * (1 - x ^ 2)

/-- The positive common denominator of both doubled Cayley coordinates. -/
def doubledCayleyDen (x : ℚ) : ℚ := (1 + x ^ 2) ^ 2

/-- The exact rational target passed to the certificate belongs to the unit circle. -/
theorem doubled_cayley_circle (x : ℚ) :
    doubledCayleyCos x ^ 2 + doubledCayleySin x ^ 2 = doubledCayleyDen x ^ 2 := by
  unfold doubledCayleyCos doubledCayleySin doubledCayleyDen
  ring

/-- Halve the dyadic interval for the quarter-angle tangent by an exact rational comparison. -/
def bisectHalfTangent (q : ℚ) : ℕ → ℚ × ℚ
  | 0 => (0, 1 / 2)
  | bits + 1 =>
    let interval := bisectHalfTangent q bits
    let mid := (interval.1 + interval.2) / 2
    let cn := doubledCayleyCos mid
    let dn := doubledCayleyDen mid
    if 0 ≤ cn ∧ (1 - q) * dn ^ 2 ≤ cn ^ 2 then
      (mid, interval.2)
    else
      (interval.1, mid)

/-- Decode the three-letter search alphabet into chronological one-wire codes. -/
def searchWordLetter (g : Fin 3) : CoreGate := if g = 0 then .h else if g = 1 then .t else .tdg

/-- Reverse the search's matrix-product order before executing the letters. -/
def searchWordCore (w : List (Fin 3)) : List CoreGate := w.reverse.map searchWordLetter

/-- Relabeling a search Hadamard gives the Public Boolean-coordinate gate. -/
private theorem search_hadamard :
    relabelGate boolEquivFin2.symm hGateM = Hadamard := by
  ext a b
  cases a <;> cases b <;>
    simp [relabelGate, boolEquivFin2, hGateM, Hadamard]

/-- Relabeling a search T gives the Public addressed gate's local matrix. -/
private theorem search_t :
    relabelGate boolEquivFin2.symm tGateM = tGate := by
  ext a b
  cases a <;> cases b <;>
    simp [relabelGate, boolEquivFin2, tGateM, tGate, Rz, tPhase]

/-- The seventh power of T equals its inverse phase gate. -/
private theorem local_t_seven : tGate ^ 7 = tGateAdj := by
  unfold tGate tGateAdj Rz
  rw [Matrix.diagonal_pow]
  congr 1
  funext b
  cases b
  · simp
  · change tPhase ^ 7 = tPhaseInv
    calc
      _ = tPhase ^ 7 * (tPhase * tPhaseInv) := by rw [tPhase_mul_inv, mul_one]
      _ = (tPhase ^ 7 * tPhase) * tPhaseInv := by ring
      _ = _ := by rw [← pow_succ, tPhase_pow_eight, one_mul]

/-- Products and powers are preserved by the Boolean relabeling. -/
private theorem search_power (G : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) :
    relabelGate boolEquivFin2.symm (G ^ n) = relabelGate boolEquivFin2.symm G ^ n := by
  induction n with
  | zero => simp [relabelGate_one]
  | succ n ih => rw [pow_succ, relabelGate_mul, ih, ← pow_succ]

/-- The exact search's inverse letter becomes a literal inverse-T gate. -/
private theorem search_letter_matrix (g : Fin 3) :
    (searchWordLetter g).matrix = relabelGate boolEquivFin2.symm (ctGen g) := by
  fin_cases g
  · exact search_hadamard.symm
  · exact search_t.symm
  · change tGateAdj = relabelGate boolEquivFin2.symm (tGateM ^ 7)
    rw [search_power, search_t, local_t_seven]

/-- With chronological reversal, the emitted core has the same matrix the search checked. -/
theorem search_word_matrix (w : List (Fin 3)) :
    coreMatrix (searchWordCore w) = relabelGate boolEquivFin2.symm (ctEval w) := by
  induction w with
  | nil => simp [coreMatrix, searchWordCore, ctEval, relabelGate_one]
  | cons g w ih =>
    have hs : searchWordCore (g :: w) = searchWordCore w ++ [searchWordLetter g] := by
      simp [searchWordCore, List.reverse_cons, List.map_append]
    have hm : coreMatrix (searchWordCore w ++ [searchWordLetter g]) =
        (searchWordLetter g).matrix * coreMatrix (searchWordCore w) := by
      simp [coreMatrix, List.map_append, List.reverse_append]
    rw [hs, hm, ih, search_letter_matrix, ctEval_cons, relabelGate_mul]

/-- The search X matrix uses the same computational convention as the finite word. -/
private theorem search_x : relabelGate boolEquivFin2.symm searchPauliX = PauliX := by
  ext a b
  cases a <;> cases b <;>
    simp [relabelGate, boolEquivFin2, searchPauliX, PauliX, permMatrix]

/-- Relabeling commutes with the conjugate transpose used by the active branch. -/
private theorem search_relabel_adjoint (M : Matrix (Fin 2) (Fin 2) ℂ) :
    relabelGate boolEquivFin2.symm Mᴴ = (relabelGate boolEquivFin2.symm M)ᴴ := by
  ext x y
  rfl

/-- A returned core's active branch is exactly the matrix evaluated by the Boolean certificate. -/
theorem search_active_matrix (w : List (Fin 3)) :
    activeRotation (coreMatrix (searchWordCore w)) =
      relabelGate boolEquivFin2.symm (searchActiveBlock w) := by
  simp only [activeRotation, searchActiveBlock, search_word_matrix, relabelGate_mul,
    search_relabel_adjoint, search_x]

/-- Search for one paired child rotation, returning the empty segment at zero probability. -/
def boundedRotation (q : ℚ) (bits depth c t : ℕ) : Option (List FiniteGateCode) :=
  if q = 0 then some [] else
    let x := (bisectHalfTangent q bits).1
    (findCertifiedRotation (doubledCayleyCos x) (doubledCayleySin x)
      (doubledCayleyDen x) (1 / (2 : ℚ) ^ bits) depth).map (fun w =>
        pairedWord c t (searchWordCore w))

/-- The bounded compiler attaches only a returned exact-test word and bounds its emitted length. -/
theorem bounded_rotation_receipt (q : ℚ) (bits depth c t : ℕ) (w : List FiniteGateCode)
    (h : boundedRotation q bits depth c t = some w) :
    (q = 0 ∧ w = []) ∨ ∃ v : List (Fin 3),
      let x := (bisectHalfTangent q bits).1
      rotationCertificate (doubledCayleyCos x) (doubledCayleySin x)
        (doubledCayleyDen x) (1 / (2 : ℚ) ^ bits) v = true ∧
        w = pairedWord c t (searchWordCore v) ∧ w.length ≤ 2 * depth + 2 := by
  unfold boundedRotation at h
  split at h
  · rename_i hzero
    cases h
    exact Or.inl ⟨hzero, rfl⟩
  · let x := (bisectHalfTangent q bits).1
    let result := findCertifiedRotation (doubledCayleyCos x) (doubledCayleySin x)
      (doubledCayleyDen x) (1 / (2 : ℚ) ^ bits) depth
    change result.map (fun v => pairedWord c t (searchWordCore v)) = some w at h
    cases he : result with
    | none => simp [he] at h
    | some v =>
      have hw : pairedWord c t (searchWordCore v) = w := by simpa [he] using h
      have ⟨hc, hlen⟩ := findCertifiedRotation_some _ _ _ _ _ _ he
      refine Or.inr ⟨v, hc, hw.symm, ?_⟩
      rw [← hw, paired_word_length]
      simp only [searchWordCore, List.length_map, List.length_reverse]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hlen) 2

/-- At nonzero probability the emitted two-wire circuit has an exact inactive branch and the
same active matrix that passed the search's rational test. -/
theorem bounded_rotation_two_wire (q : ℚ) (hq : q ≠ 0) (bits depth : ℕ)
    (w : List FiniteGateCode) (h : boundedRotation q bits depth 0 1 = some w) :
    ∃ v : List (Fin 3),
      let x := (bisectHalfTangent q bits).1
      rotationCertificate (doubledCayleyCos x) (doubledCayleySin x)
        (doubledCayleyDen x) (1 / (2 : ℚ) ^ bits) v = true ∧
      relabelGate (finTwoArrowEquiv Bool) (finiteCodeWordMatrix 2 w) =
        select (fun b : Bool => if b then relabelGate boolEquivFin2.symm (searchActiveBlock v)
          else 1) := by
  rcases bounded_rotation_receipt q bits depth 0 1 w h with hzero | ⟨v, hv, rfl, _⟩
  · exact (hq hzero.1).elim
  · exact ⟨v, hv, by rw [paired_word_two_wire, search_active_matrix]⟩

/-- The standard fifteen-gate Toffoli with explicit chronological addresses. -/
def toffoliCodes (a b t : ℕ) : List FiniteGateCode :=
  [.h t, .cx b t, .tdg t, .cx a t, .t t, .cx b t, .tdg t, .cx a t,
    .t b, .t t, .h t, .cx a b, .t a, .tdg b, .cx a b]

/-- The addressed finite Toffoli is exactly the Public circuit on the same wires. -/
theorem toffoli_codes_circuit (n : ℕ) (a b t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    finiteCodeCircuit n (toffoliCodes a.val b.val t.val) =
      reflectionCompile (toffoliLocalSteps a b t) := by
  have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have hat' : a.val ≠ t.val := fun h => hat (Fin.ext h)
  have hbt' : b.val ≠ t.val := fun h => hbt (Fin.ext h)
  simp [toffoliCodes, finiteCodeCircuit, finiteCodeMatrix, reflectionCompile,
    reflectionGateMatrix, toffoliLocalSteps, a.isLt, b.isLt, t.isLt, hab', hat', hbt']

/-- The literal addressed Toffoli updates the target bit without adding a phase. -/
theorem toffoli_codes_basis (n : ℕ) (a b t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (x : Reg n) :
    Run 1 (finiteCodeCircuit n (toffoliCodes a.val b.val t.val)) (Ket x) =
      Ket (Function.update x t (x t ^^ (x a && x b))) := by
  rw [toffoli_codes_circuit n a b t hab hat hbt]
  exact (local_toffoli_fifteen_exact n a b t hab hat hbt).2.2 x

namespace Emission

/-- Extend a positive conjunction ladder across consecutive clean wires. -/
def extendPredicate (last : ℕ) : List ℕ → ℕ × List FiniteGateCode
  | [] => (last, [])
  | c :: rest =>
    let (flag, tail) := extendPredicate (last + 1) rest
    (flag, toffoliCodes last c (last + 1) ++ tail)

/-- Compute a positive conjunction into a known clean wire and return its address. -/
def positivePredicate (start : ℕ) : List ℕ → ℕ × List FiniteGateCode
  | [] => (start, [.x start])
  | [c] => (start, [.cx c start])
  | a :: b :: rest =>
    let (flag, tail) := extendPredicate start rest
    (flag, toffoliCodes a b start ++ tail)

/-- Mask negative controls before the ladder and return the literal compute word. -/
def computePredicate (start : ℕ) (controls : List (ℕ × Bool)) :
    ℕ × List FiniteGateCode :=
  let (flag, ladder) := positivePredicate start (controls.map Prod.fst)
  let mask := (controls.filter (fun c => !c.2)).map (fun c => FiniteGateCode.x c.1)
  (flag, mask ++ ladder)

/-- Half-angle core for probability one half, in chronological order. -/
def halfProbabilityCore : List CoreGate :=
  [.tdg, .tdg, .h, .t, .h, .t, .t]

/-- Half-angle core for probability one, in chronological order. -/
def fullProbabilityCore : List CoreGate := [.h, .x]

/-- Emit one controlled rotation surrounded by the matching compute and uncompute words. -/
def prepareNode (start target bits depth : ℕ) (controls : List (ℕ × Bool)) (q : ℚ) :
    Option (List FiniteGateCode) := do
  if q = 0 then return []
  let (flag, compute) := computePredicate start controls
  let rotate ←
    if q = 1 / 2 then some (pairedWord flag target halfProbabilityCore)
    else if q = 1 then some (pairedWord flag target fullProbabilityCore)
    else boundedRotation q bits depth flag target
  return compute ++ rotate ++ finiteWordAdjoint compute

/-- Address one exact controlled Pauli letter. -/
def controlledPauli (c t : ℕ) : PauliAxis → List FiniteGateCode
  | .one => []
  | .x => [.cx c t]
  | .y => [.tdg t, .tdg t, .cx c t, .t t, .t t]
  | .z => [.h t, .cx c t, .h t]

/-- Emit the requested fourth root of unity and Pauli action on one label predicate. -/
def selectNode (start data : ℕ) (controls : List (ℕ × Bool)) (phase : ℕ)
    (paulis : List PauliAxis) : List FiniteGateCode :=
  let (flag, compute) := computePredicate start controls
  let phaseWord := List.replicate (2 * phase) (FiniteGateCode.t flag)
  let pauliWord := paulis.zipIdx.flatMap (fun p => controlledPauli flag (data + p.2) p.1)
  compute ++ phaseWord ++ pauliWord ++ finiteWordAdjoint compute

end Emission

/-- The width, public scale, and literal PREPARE and SELECT segments prepared by the compiler. -/
structure FiniteSetup where
  wires : ℕ
  scale : ℚ
  prepare : List FiniteGateCode
  select : List FiniteGateCode
  deriving DecidableEq, Repr

/-- Apply PREPARE, SELECT, then the literal adjoint of PREPARE. -/
def FiniteSetup.forward (out : FiniteSetup) : List FiniteGateCode :=
  out.prepare ++ out.select ++ finiteWordAdjoint out.prepare

/-- The inverse is constructed directly from the emitted forward word. -/
def FiniteSetup.inverse (out : FiniteSetup) : List FiniteGateCode :=
  finiteWordAdjoint out.forward

namespace Emission

/-- Assemble PREPARE and SELECT for one explicitly listed block. -/
def compileBlock (m n bits depth index : ℕ) (α : ℚ) (b : RawG14Block) (c : Coefficients) :
    Option (List FiniteGateCode × List FiniteGateCode) := do
  let hi := m
  let lo := m + 1
  let data := m + 2
  let work := data + n
  let block := (List.range m).map (fun k => (k, index.testBit k))
  let labels := fun x y => block ++ [(hi, x), (lo, y)]
  let tree := preparationTree α c
  let r₀ ← prepareNode work hi bits depth block tree.root
  let r₁ ← prepareNode work lo bits depth (block ++ [(hi, false)]) tree.left
  let r₂ ← prepareNode work lo bits depth (block ++ [(hi, true)]) tree.right
  let s₁ := selectNode work data (labels false true) 2 []
  let s₂ := selectNode work data (labels true false)
    (if (decide (c.c₁ < 0)) ^^ b.pNegative then 3 else 1) b.p
  let s₃ := selectNode work data (labels true true)
    (if (decide (c.c₂ < 0)) ^^ b.qNegative then 2 else 0) b.q
  return (r₀ ++ r₁ ++ r₂, s₁ ++ s₂ ++ s₃)

/-- Produce the addressed candidate segments from the same stored numerical setup. -/
def assembleRaw (r : RawG14Input) (depth : ℕ) : Option FiniteSetup := do
  let out ← computeRawSetup r
  let bits := (512 * out.scale * sharedRadius r / r.accuracy).num.natAbs.log2 + 1
  let rows := (r.blocks.zip out.coefficients).zipIdx
  let compiled ← rows.mapM (fun row =>
    compileBlock r.labelWires r.dataWires bits depth row.2 out.scale row.1.1 row.1.2)
  return ⟨2 * r.labelWires + r.dataWires + 4, out.scale,
    compiled.flatMap Prod.fst, compiled.flatMap Prod.snd⟩

end Emission

/-- Compile the literal input up to a specified search depth and check the emitted addresses. -/
def compileRawBounded (r : RawG14Input) (depth : ℕ) : Option FiniteSetup :=
  (Emission.assembleRaw r depth).bind (fun out => if finiteWordLegal out.wires out.forward then
    some out else none)

/-- Every emitted word has legal addressing and an exact matrix inverse from its own code.
The forward word followed by the inverse executes the identity with the stated gate count. -/
theorem compiled_inverse (r : RawG14Input) (depth : ℕ) (out : FiniteSetup)
    (h : compileRawBounded r depth = some out) (ψ : QState (Reg out.wires)) :
    finiteWordLegal out.wires out.forward = true ∧
    finiteWordLegal out.wires out.inverse = true ∧
    finiteCodeWordMatrix out.wires out.inverse = (finiteCodeWordMatrix out.wires out.forward)ᴴ ∧
    Run 1 (finiteCodeCircuit out.wires (out.forward ++ out.inverse)) ψ = ψ ∧
    GateCount (finiteCodeCircuit out.wires (out.forward ++ out.inverse)) = 2 * out.forward.length := by
  unfold compileRawBounded at h
  obtain ⟨candidate, _, hcheck⟩ := Option.bind_eq_some_iff.mp h
  have hlegal : finiteWordLegal out.wires out.forward = true := by
    by_cases hflag : finiteWordLegal candidate.wires candidate.forward = true
    · rw [ite_eq_left hflag] at hcheck
      exact (Option.some.inj hcheck) ▸ hflag
    · rw [ite_eq_right hflag] at hcheck
      cases hcheck
  obtain ⟨hinv, _, hrun, hcount⟩ :=
    finite_gate_word_paid_adjoint_semantics out.wires out.forward ψ hlegal
  exact ⟨hlegal, hinv, word_adjoint_matrix _ _ hlegal, hrun, hcount⟩

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup
