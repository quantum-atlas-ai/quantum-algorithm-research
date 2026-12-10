import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordLocalGatesSource
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordCodec
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordNumericWord
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordResources
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawSchedulePreparedWordSemantics
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit

/-! Transport the complete expanded native word to the existing physical
algorithm, retaining all fixed gates and both charged query directions. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
open Matrix

theorem legal_append (n : ℕ) (xs ys : List Opcode) :
    Legal n (xs++ys) ↔ Legal n xs ∧ Legal n ys := by
  simp only [Legal,List.mem_append,or_imp,forall_and]

theorem legal_adjoint (n : ℕ) (ops : List Opcode) (h : Legal n ops) :
    Legal n (adjoint ops) := by
  intro op hop
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hop
  have hlegal := h a (List.mem_reverse.mp ha)
  cases a <;> exact hlegal

theorem physicalAA_legal (n : ℕ) (W src : List Opcode) (rounds : ℕ)
    (hW : Legal n W) (hsrc : Legal n src) :
    Legal n (physicalAA W src rounds) := by
  have hf : Legal n [.forward] := by simp [Legal,Opcode.Legal]
  have hb : Legal n [.backward] := by simp [Legal,Opcode.Legal]
  have hm : Legal n [.mark] := by simp [Legal,Opcode.Legal]
  let round := W++[.forward]++src++[.backward]++adjoint W++[.mark]
  have hr : Legal n round := by
    simp only [round,legal_append]
    exact ⟨⟨⟨⟨⟨hW,hf⟩,hsrc⟩,hb⟩,legal_adjoint n W hW⟩,hm⟩
  have hrep : Legal n (List.replicate rounds round).flatten := by
    intro op hop
    obtain ⟨xs,hxs,hop⟩ := List.mem_flatten.mp hop
    have he : xs=round := (List.mem_replicate.mp hxs).2
    exact hr op (he ▸ hop)
  exact (legal_append n _ _).mpr
    ⟨(legal_append n _ _).mpr ⟨hrep,hW⟩,hf⟩

theorem expectedW_legal (n : ℕ) (numeric : Fin 191 → Bits)
    (p q : Fin n → Fin 4)
    (hrot : ∀j inv,(rotationFrom numeric j inv).Legal n) :
    Legal n (expectedW numeric p q) := by
  have hp (j : Fin 2) (a : Fin n → Fin 4) :
      Legal n (List.ofFn (fun i : Fin n => Opcode.pauli j (2+i.val) (a i))).reverse := by
    intro op hop
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hop)
    change 2≤2+i.val ∧ 2+i.val<2+n
    have := i.isLt
    omega
  have hfirst : Legal n [rotationFrom numeric 0 true,rotationFrom numeric 1 true,
      phaseFrom numeric false] := by
    intro op hop
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hop
    rcases hop with rfl | rfl | rfl
    · exact hrot 0 true
    · exact hrot 1 true
    · trivial
  have hlast : Legal n [rotationFrom numeric 1 false,rotationFrom numeric 0 false] := by
    intro op hop
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hop
    rcases hop with rfl | rfl
    · exact hrot 1 false
    · exact hrot 0 false
  simp only [expectedW,legal_append]
  exact ⟨⟨⟨hfirst,hp 1 q⟩,hp 0 p⟩,hlast⟩

private theorem denote_repeat (n r : ℕ) (ops : List Opcode) :
    denote n (List.replicate r ops).flatten =
      (List.replicate r (denote n ops)).flatten := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [List.replicate_succ,List.flatten_cons,denote_append,ih]

/-- The same structural transport for arbitrary external Pauli strings. -/
theorem physicalAA_denote_of_lcu (n : ℕ) (p q : Fin n → Fin 4)
    (W : List Opcode) (i₀ : Reg n) (rounds : ℕ) (c h d : ℚ) (b : ℕ)
    (hW : denote n W=localPhysicalLCUWord n p q c h d b) :
    denote n (physicalAA W (source i₀) rounds)=
      localPhysicalAAWord n p q c h d b i₀ rounds := by
  simp only [physicalAA,denote_append,denote_repeat,denote_adjoint,
    source_denote,hW,localPhysicalAAWord,localPhysicalMarkWord]
  rfl

/-- The numerical bridge can target the actual G96 word before the original
coefficient theorem is applied. -/
theorem physicalAA_denote_of_prepared (n : ℕ) (p q : Fin n → Fin 4)
    (run : BitStackConfig 7489 96) (W : List Opcode) (i₀ : Reg n) (rounds : ℕ)
    (hW : denote n W=preparedWordLCU n p q run) :
    denote n (physicalAA W (source i₀) rounds)=
      preparedPhysicalAAWord n p q run i₀ rounds := by
  simp only [physicalAA,denote_append,denote_repeat,denote_adjoint,
    source_denote,hW,preparedPhysicalAAWord,localPhysicalMarkWord]
  rfl

private theorem step_length_counts {H : Type*} (cs : List (AdjointStep H)) :
    cs.length=adjointQueryCount cs+adjointGateCount cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> simp only [List.length_cons,adjointQueryCount,adjointGateCount]
    all_goals omega

/-- One native record is exactly one counted instruction. -/
theorem denote_length_counts (n : ℕ) (ops : List Opcode) :
    ops.length=adjointQueryCount (denote n ops)+adjointGateCount (denote n ops) := by
  have h := step_length_counts (denote n ops)
  simpa only [denote,List.length_map] using h

/-- Assemble the complete semantic contract from the exact paid data bridge.
The two hypotheses are internal proof obligations, with no runtime oracle or
input certificate introduced by this transport lemma. -/
theorem generated_semantics_of_legal_word (A Ω T E Z : BinaryRationalInput)
    (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ)
    (hlegal : Legal n (expectedOps A Ω T E Z n p q i₀ rounds))
    (hword : denote n (expectedOps A Ω T E Z n p q i₀ rounds)=
      localPhysicalAAWord n p q
        (rationalGeneratedCoefficients A.value Ω.value T.value E.value).1
        (rationalGeneratedCoefficients A.value Ω.value T.value E.value).2.1
        (rationalGeneratedCoefficients A.value Ω.value T.value E.value).2.2
        (computedRawSchedule A Ω T E Z).value.prepareBits i₀ rounds) :
    GeneratedSemantics A Ω T E Z n p q i₀ rounds := by
  let c := rationalGeneratedCoefficients A.value Ω.value T.value E.value
  let b := (computedRawSchedule A Ω T E Z).value.prepareBits
  let ops := expectedOps A Ω T E Z n p q i₀ rounds
  have hwf := (local_physical_word_actual n p q
    (1 : Matrix (Reg n) (Reg n) ℂ) c.1 c.2.1 c.2.2 b i₀ rounds (by simp)).1
  have hc := localPhysicalAAWord_counts n p q c.1 c.2.1 c.2.2 b i₀ rounds
  have hactual : WellFormedAdjointCircuit (denote n ops) := by
    rw [hword]
    exact hwf
  change decode (expectedOutput A Ω T E Z n p q i₀ rounds)=some (n,ops) ∧
    Legal n ops ∧ denote n ops=_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨decode_encode n ops,hlegal,hword,?_,?_,denote_length_counts n ops,?_,?_,?_⟩
  · rw [hword]
    exact hc.1
  · rw [hword]
    exact hc.2
  · intro op hop
    cases he : denoteOpcode n op with
    | gate U =>
      apply hactual U
      exact List.mem_map.mpr ⟨op,hop,he⟩
    | forward => trivial
    | backward => trivial
  · intro O ψ
    rw [hword]
  · intro O hO
    exact hactual.evaluate_unitary hO

section OriginalInput
attribute [local irreducible] computedRawSchedule numericTapes
  RawSchedulePreparedWord.referenceOutput

/-- The generated native word, on the original numerical input and external
quantum metadata. All numerical and source obligations are proved from the
actual paid data outputs; no word, width or gate certificate is an input. -/
theorem generated_semantics (A Ω T E Z : BinaryRationalInput)
    (ha : 0<A.value) (haw : A.value<Ω.value)
    (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ) :
    GeneratedSemantics A Ω T E Z n p q i₀ rounds := by
  have hW : Legal n (expectedW (numericTapes A Ω T E Z) p q) :=
    expectedW_legal n (numericTapes A Ω T E Z) p q
      (rotationFrom_legal A Ω T E Z n)
  have hlegal : Legal n (expectedOps A Ω T E Z n p q i₀ rounds) :=
    physicalAA_legal n _ _ rounds hW (source_legal i₀)
  have hnative := physicalAA_denote_of_prepared n p q
    (RawSchedulePreparedWord.referenceOutput A Ω T E Z)
    (expectedW (numericTapes A Ω T E Z) p q) i₀ rounds
    (expectedW_denote A Ω T E Z n p q)
  have horiginal := RawSchedulePreparedWord.reference_word A Ω T E Z ha haw
    n p q i₀ rounds
  exact generated_semantics_of_legal_word A Ω T E Z n p q i₀ rounds hlegal
    (hnative.trans horiginal.1)

end OriginalInput

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWord
