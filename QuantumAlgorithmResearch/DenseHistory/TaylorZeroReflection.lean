import QuantumAlgorithmResearch.DenseHistory.TaylorFlagPhases
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-!
Computable finite tags for the pinned clean zero-frame reflection. The marked
register has m wires and the real ladder has m-1 additional clean work wires.
Both Rz(pi) macros in the Frozen table are expanded to four actual T tags.
The final X/Z/X sign correction is retained exactly.

Constructors contain no complex matrices or oracle data. The proof first
identifies the complete emitted word's matrix with the existing Frozen word,
then consumes its all-input clean-work semantics. It does not assert the
ideal reflection law on dirty ladder work, supply a free reflection oracle,
or implement a masked full Taylor frame/OAA/body extension.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorZeroReflection

open Matrix Qatlib TaylorFiniteInstructions TaylorFlagPhases
open scoped Classical

abbrev totalWidth (m : ℕ) := m+(m-1)

/-- Literal finite counterpart of the pinned AND ladder stage. -/
def andStage (m : ℕ) (i : Fin (m-1)) : List (Instruction (totalWidth m)) :=
  if h : i.val = 0 then
    toffoliInstructions (reflectionDataWire m ⟨0, by omega⟩)
      (reflectionDataWire m ⟨1, by omega⟩) (reflectionWorkWire m i)
  else
    toffoliInstructions (reflectionDataWire m ⟨i.val+1, by omega⟩)
      (reflectionWorkWire m ⟨i.val-1, by omega⟩) (reflectionWorkWire m i)

def andPrefix (m : ℕ) : ℕ → List (Instruction (totalWidth m))
  | 0 => []
  | r+1 => andPrefix m r ++ if h : r < m-1 then andStage m ⟨r,h⟩ else []

/-- Ascending stages, including the original empty out-of-range stages. -/
def andPrefixLinear (m r : ℕ) : List (Instruction (totalWidth m)) :=
  (List.range r).flatMap (fun j => if h : j < m-1 then andStage m ⟨j,h⟩ else [])

theorem andPrefixLinear_succ_append (m r : ℕ) :
    andPrefixLinear m (r+1)=andPrefixLinear m r ++
      if h : r < m-1 then andStage m ⟨r,h⟩ else [] := by
  simp only [andPrefixLinear,List.range_succ,List.flatMap_append,
    List.flatMap_cons,List.flatMap_nil,List.append_nil]

/-- Certified replacement of the original FQN's full executable function. -/
@[csimp] theorem andPrefix_eq_andPrefixLinear : @andPrefix = @andPrefixLinear := by
  funext m r
  induction r with
  | zero => rfl
  | succ r ih => rw [andPrefix,andPrefixLinear_succ_append,ih]

def andWord (m : ℕ) : List (Instruction (totalWidth m)) := andPrefix m (m-1)

def flipPrefix (m : ℕ) : ℕ → List (Instruction (totalWidth m))
  | 0 => []
  | r+1 => flipPrefix m r ++ if h : r < m then [.x (reflectionDataWire m ⟨r,h⟩)] else []

/-- Ascending data-wire flips, preserving all literal instruction tags. -/
def flipPrefixLinear (m r : ℕ) : List (Instruction (totalWidth m)) :=
  (List.range r).flatMap (fun j =>
    if h : j < m then [.x (reflectionDataWire m ⟨j,h⟩)] else [])

theorem flipPrefixLinear_succ_append (m r : ℕ) :
    flipPrefixLinear m (r+1)=flipPrefixLinear m r ++
      if h : r < m then [.x (reflectionDataWire m ⟨r,h⟩)] else [] := by
  simp only [flipPrefixLinear,List.range_succ,List.flatMap_append,
    List.flatMap_cons,List.flatMap_nil,List.append_nil]

/-- No old mathematical recurrence or list equality is weakened. -/
@[csimp] theorem flipPrefix_eq_flipPrefixLinear : @flipPrefix = @flipPrefixLinear := by
  funext m r
  induction r with
  | zero => rfl
  | succ r ih => rw [flipPrefix,flipPrefixLinear_succ_append,ih]

def flipWord (m : ℕ) : List (Instruction (totalWidth m)) := flipPrefix m m

/-- This is an emitted six-tag word, including its global sign correction. -/
def correctionWord {N : ℕ} (w : Fin N) : List (Instruction N) :=
  [.x w] ++ paddingInstructions w ++ [.x w]

/-- No target wire is manufactured in the m=0 branch. At m=1 the word is
four T tags on the sole marked wire and needs no ladder work. -/
def instructions (m : ℕ) : List (Instruction (totalWidth m)) :=
  if h0 : m=0 then [] else if h1 : m=1 then
    paddingInstructions (reflectionDataWire m ⟨0, by omega⟩)
  else
    let flips := flipWord m
    let compute := andWord m
    let lastWork := reflectionWorkWire m ⟨m-2, by omega⟩
    let firstWork := reflectionWorkWire m ⟨0, by omega⟩
    flips ++ compute ++ paddingInstructions lastWork ++ wordAdjoint compute ++
      flips ++ correctionWord firstWork

def cost (m : ℕ) : ℕ :=
  if m=0 then 0 else if m=1 then 4 else 2*m+30*(m-1)+10

theorem andStage_interpret (m : ℕ) (i : Fin (m-1)) :
    (andStage m i).map interpret = localAndStage m i := by
  unfold andStage localAndStage
  split <;> rfl

theorem andPrefix_interpret (m r : ℕ) :
    (andPrefix m r).map interpret = localAndPrefix m r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    by_cases hr : r < m-1
    · simp only [andPrefix, localAndPrefix, dif_pos hr, List.map_append,
        ih, andStage_interpret]
    · simp only [andPrefix, localAndPrefix, dif_neg hr, List.map_append,
        List.map_nil, ih]

theorem andWord_interpret (m : ℕ) :
    (andWord m).map interpret = localAndSteps m :=
  andPrefix_interpret m (m-1)

theorem flipPrefix_interpret (m r : ℕ) :
    (flipPrefix m r).map interpret = reflectionFlipPrefix m r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    by_cases hr : r < m
    · simp only [flipPrefix, reflectionFlipPrefix, dif_pos hr, List.map_append,
        List.map_cons, List.map_nil, interpret, ih]
    · simp only [flipPrefix, reflectionFlipPrefix, dif_neg hr, List.map_append,
        List.map_nil, ih]

theorem flipWord_interpret (m : ℕ) :
    (flipWord m).map interpret = reflectionDataFlips m :=
  flipPrefix_interpret m m

theorem andWord_legal (m : ℕ) : reflectionLegal ((andWord m).map interpret) := by
  rw [andWord_interpret]
  exact localAndPrefix_legal m (m-1)

theorem flipWord_legal (m : ℕ) : reflectionLegal ((flipWord m).map interpret) := by
  rw [flipWord_interpret]
  exact reflectionFlipPrefix_legal m m

theorem andWord_length (m : ℕ) : (andWord m).length = 15*(m-1) := by
  have h := congrArg List.length (andWord_interpret m)
  rw [List.length_map] at h
  exact h.trans (localAndPrefix_length m (m-1) le_rfl)

theorem flipWord_length (m : ℕ) : (flipWord m).length = m := by
  have h := congrArg List.length (flipWord_interpret m)
  rw [List.length_map] at h
  exact h.trans (reflectionFlipPrefix_length m m le_rfl)

private theorem xWord_legal {N : ℕ} (w : Fin N) :
    reflectionLegal (([.x w] : List (Instruction N)).map interpret) := by
  intro g hg
  have he : g = .inl (w,PauliX) := by simpa only [List.map_cons, List.map_nil,
    interpret, List.mem_singleton] using hg
  subst g
  exact pauliX_unitary

theorem correctionWord_legal {N : ℕ} (w : Fin N) :
    reflectionLegal ((correctionWord w).map interpret) := by
  simp only [correctionWord, List.map_append, reflectionLegal_append]
  exact ⟨⟨xWord_legal w, paddingInstructions_legal w⟩,xWord_legal w⟩

theorem correctionWord_length {N : ℕ} (w : Fin N) : (correctionWord w).length = 6 := by
  simp only [correctionWord, List.length_append, List.length_cons, List.length_nil,
    paddingInstructions_length]

private theorem wordAdjoint_legal {N : ℕ} (word : List (Instruction N))
    (hw : reflectionLegal (word.map interpret)) :
    reflectionLegal ((wordAdjoint word).map interpret) := by
  rw [interpret_wordAdjoint]
  exact reflectionAdjoint_legal _ hw

theorem instructions_legal (m : ℕ) : reflectionLegal ((instructions m).map interpret) := by
  by_cases h0 : m=0
  · simp only [instructions, dif_pos h0, List.map_nil]
    intro g hg
    cases hg
  · by_cases h1 : m=1
    · simpa only [instructions, dif_neg h0, dif_pos h1] using
        paddingInstructions_legal (reflectionDataWire m ⟨0, by omega⟩)
    · simp only [instructions, dif_neg h0, dif_neg h1, List.map_append,
        reflectionLegal_append]
      exact ⟨⟨⟨⟨⟨flipWord_legal m,andWord_legal m⟩,
        paddingInstructions_legal _⟩,wordAdjoint_legal _ (andWord_legal m)⟩,
        flipWord_legal m⟩,correctionWord_legal _⟩

/-- Both AND directions, all flips, both four-T Z words and the two
sign-correction X tags are counted; no oracle token occurs. -/
theorem instructions_length (m : ℕ) : (instructions m).length = cost m := by
  by_cases h0 : m=0
  · simp only [instructions, cost, dif_pos h0, if_pos h0, List.length_nil]
  · by_cases h1 : m=1
    · simp only [instructions, cost, dif_neg h0, dif_pos h1, if_neg h0, if_pos h1,
        paddingInstructions_length]
    · simp only [instructions, cost, dif_neg h0, dif_neg h1, if_neg h0, if_neg h1,
        List.length_append, wordAdjoint_length, flipWord_length, andWord_length,
        paddingInstructions_length, correctionWord_length]
      omega

/-! The two phase replacements are proved on full matrices before consuming
the Frozen clean-ladder theorem. No clean phase flag premise is needed. -/

private theorem matrix_eq_of_ket {N : ℕ}
    (A B : Matrix (Reg N) (Reg N) ℂ)
    (h : ∀ x : Reg N, ApplyGate A (Qatlib.Foundations.PureStateMath.Ket x) = ApplyGate B (Qatlib.Foundations.PureStateMath.Ket x)) : A=B := by
  ext i j
  have he := congrFun (h j) i
  simpa [ApplyGate, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket] using he

private theorem wire_diagonal_basis (N : ℕ) (w : Fin N) (d : Bool → ℂ) (x : Reg N) :
    ApplyGate (wireGate N w (Matrix.diagonal d)) (Qatlib.Foundations.PureStateMath.Ket x) = d (x w) • Qatlib.Foundations.PureStateMath.Ket x := by
  rw [applyGate_wireGate_ket]
  have hup : Function.update x w (x w) = x := Function.update_eq_self w x
  cases hx : x w <;> simp only [Matrix.diagonal_apply, if_true, if_false,
    Bool.false_eq_true, Bool.true_eq_false, zero_smul, add_zero, zero_add]
  all_goals rw [hx] at hup; rw [hup]

private theorem rz_pi_diagonal :
    Rz Real.pi = Matrix.diagonal (fun b : Bool => if b then (-1:ℂ) else 1) := by
  ext a b
  cases a <;> cases b <;> simp [Rz, Complex.exp_pi_mul_I]

/-- The emitted four-T word replaces the exact Z macro on every basis state,
including arbitrary values on every other wire. -/
theorem padding_matrix {N : ℕ} (w : Fin N) :
    reflectionProgramMatrix ((paddingInstructions w).map interpret) =
      reflectionProgramMatrix [.inl (w,Rz Real.pi)] := by
  apply matrix_eq_of_ket
  intro x
  have hp := padding_basis w x
  rw [run_reflectionCompile] at hp
  simp only [reflectionProgramMatrix, Matrix.one_mul, reflectionGateMatrix]
  rw [rz_pi_diagonal, wire_diagonal_basis]
  exact hp

theorem correction_matrix {N : ℕ} (w : Fin N) :
    reflectionProgramMatrix ((correctionWord w).map interpret) =
      reflectionProgramMatrix [.inl (w,PauliX),.inl (w,Rz Real.pi),.inl (w,PauliX)] := by
  simp only [correctionWord, List.map_append, reflectionProgramMatrix_append,
    padding_matrix, List.map_cons, List.map_nil, interpret,
    reflectionProgramMatrix, Matrix.one_mul, Matrix.mul_assoc]

/-- Full word equality at the matrix level. This is the Frozen gate table's
actual dirty-work extension, not a claim that dirty work realizes an ideal reflection. -/
theorem instructions_matrix (m : ℕ) :
    reflectionProgramMatrix ((instructions m).map interpret) =
      reflectionProgramMatrix (localZeroReflectionSteps m) := by
  by_cases h0 : m=0
  · simp only [instructions, localZeroReflectionSteps, dif_pos h0, List.map_nil]
  · by_cases h1 : m=1
    · simpa only [instructions, localZeroReflectionSteps, dif_neg h0, dif_pos h1] using
        padding_matrix (reflectionDataWire m ⟨0, by omega⟩)
    · simp only [instructions, localZeroReflectionSteps, dif_neg h0, dif_neg h1,
        List.map_append, reflectionProgramMatrix_append, interpret_wordAdjoint,
        andWord_interpret, flipWord_interpret, padding_matrix, correction_matrix]

/-- Exact coherent clean-work action, retaining the global sign and restoring
all m-1 actual ladder bits. There is no caller-supplied reflection law. -/
theorem clean_action (m : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg m)) :
    Run 1 (reflectionCompile ((instructions m).map interpret)) (reflectionEmbed m ψ) =
      reflectionEmbed m
        (ApplyGate (ReflectionAbout (outerProduct (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin m => false)))) ψ) := by
  have h := (local_zero_reflection_clean_semantics_and_cost m).2.2.2 ψ
  rw [run_reflectionCompile] at h ⊢
  rw [instructions_matrix]
  exact h

theorem resources (m : ℕ) :
    reflectionLegal ((instructions m).map interpret) ∧
      QueryCount (reflectionCompile ((instructions m).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((instructions m).map interpret)) = cost m := by
  refine ⟨instructions_legal m,queryCount_reflectionCompile _,?_⟩
  rw [gateCount_reflectionCompile, List.length_map, instructions_length]

theorem instructions_unitary (m : ℕ) :
    reflectionProgramMatrix ((instructions m).map interpret) ∈
      Matrix.unitaryGroup (Reg (totalWidth m)) ℂ :=
  reflectionProgramMatrix_unitary _ (instructions_legal m)

theorem zero_word : instructions 0 = [] := rfl

theorem one_length : (instructions 1).length = 4 := rfl

end QuantumAlgorithmResearch.DenseHistory.TaylorZeroReflection
