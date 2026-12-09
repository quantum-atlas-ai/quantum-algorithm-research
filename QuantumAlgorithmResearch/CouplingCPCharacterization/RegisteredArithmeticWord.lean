import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredArithmetic
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncoding
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Same-word quantum loading of all actual RR arithmetic fields. The source
is the appended bisection/repair/boundary DAG, not a root or boundary oracle.
This clean XOR consumer does not identify a contiguous arithmetic/OAA prefix. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators
namespace RegisteredArithmetic

def outputWidth (b : ℕ) : ℕ := b+b+(b+1)+(b+1)+(b+1)

def address (b : ℕ) : Fin (outputWidth b) → Field b :=
  Fin.addCases (Fin.addCases (Fin.addCases (Fin.addCases Field.cosine Field.sine)
    Field.boundary0) Field.boundary1) Field.scale

/-- Mathematical expected labels only; the emitted DAG does not use this
definition to construct roots or boundaries. -/
def expected (b : ℕ) (p : ℚ) : Field b → Bool
  | .cosine j => booleanWordEncode b (Dyadic.rationalPair p b false false).1.toNat j
  | .sine j => booleanWordEncode b (Dyadic.rationalPair p b false false).2.toNat j
  | .boundary0 j => booleanWordEncode (b+1) (Dyadic.rationalE0 p b false false) j
  | .boundary1 j => booleanWordEncode (b+1) (Dyadic.rationalE1 p b false false) j
  | .scale j => booleanWordEncode (b+1) (Dyadic.rationalE2 p b false false) j

private theorem lsb_injective (q : ℕ) {a c : Reg q}
    (h : booleanWordLSBValue q a=booleanWordLSBValue q c) : a=c := by
  have he : bitVecEquiv q (fun j => a (Fin.rev j))=bitVecEquiv q (fun j => c (Fin.rev j)) := Fin.ext h
  have hf := (bitVecEquiv q).injective he
  funext j
  simpa only [Fin.rev_rev] using congrFun hf (Fin.rev j)

private theorem bits_eq_encode (q n : ℕ) (a : Reg q) (h : booleanWordLSBValue q a=n) :
    a=booleanWordEncode q n := by
  apply lsb_injective
  rw [boolean_word_encode_value,← h]
  exact (Nat.mod_eq_of_lt (bitVecEquiv q (fun j => a (Fin.rev j))).isLt).symm

/-- Exact original-input field labels, including full scale high bit. Bounds
needed for encoding are derived from the actual finite returned arrays. -/
theorem value_expected (w b : ℕ) (hb : 0<b) (x : Reg (2*w))
    (hv : 0<booleanWordLSBValue w (booleanWordAdderRight w x))
    (hu : booleanWordLSBValue w (booleanWordAdderLeft w x)≤
      booleanWordLSBValue w (booleanWordAdderRight w x)) :
    (arithmetic w b hb).value x=expected b
      ((booleanWordLSBValue w (booleanWordAdderLeft w x) : ℚ)/
        (booleanWordLSBValue w (booleanWordAdderRight w x) : ℚ)) := by
  have hp := value_coefficients w b hb x hv hu
  have hc := congrArg (fun p : ℤ × ℤ => p.1.toNat) hp
  have hs := congrArg (fun p : ℤ × ℤ => p.2.toNat) hp
  simp only [Int.toNat_natCast] at hc hs
  obtain ⟨h0,h1,h2⟩ := value_boundaries w b hb x hv hu
  funext f
  cases f with
  | cosine j => exact congrFun (bits_eq_encode _ _ _ hc) j
  | sine j => exact congrFun (bits_eq_encode _ _ _ hs) j
  | boundary0 j => exact congrFun (bits_eq_encode _ _ _ h0) j
  | boundary1 j => exact congrFun (bits_eq_encode _ _ _ h1) j
  | scale j => exact congrFun (bits_eq_encode _ _ _ h2) j

def code (w b : ℕ) (hb : 0<b) {L : ℕ}
    (e : Fin (2*w+(arithmetic w b hb).nodes+outputWidth b) ↪ Fin L) : List FiniteGateCode :=
  grandBooleanCode (arithmetic w b hb).graph ((arithmetic w b hb).out ∘ address b) e

theorem basis (w b : ℕ) (hb : 0<b) {L : ℕ}
    (e : Fin (2*w+(arithmetic w b hb).nodes+outputWidth b) ↪ Fin L)
    (bg : Reg L) (x : Reg (2*w)) (y : Reg (outputWidth b))
    (hv : 0<booleanWordLSBValue w (booleanWordAdderRight w x))
    (hu : booleanWordLSBValue w (booleanWordAdderLeft w x)≤
      booleanWordLSBValue w (booleanWordAdderRight w x)) :
    ApplyGate (finiteCodeWordMatrix L (code w b hb e))
      (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e bg (booleanDAGInput (2*w) (arithmetic w b hb).nodes (outputWidth b) x y))) =
      Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e bg (booleanDAGInput (2*w) (arithmetic w b hb).nodes (outputWidth b) x
        (fun j => y j ^^ expected b ((booleanWordLSBValue w (booleanWordAdderLeft w x) : ℚ)/
          (booleanWordLSBValue w (booleanWordAdderRight w x) : ℚ)) (address b j)))) := by
  have h := grandBooleanCode_basis (arithmetic w b hb).graph ((arithmetic w b hb).out ∘ address b) e bg x y
  have ho : booleanDAGOutput (arithmetic w b hb).graph ((arithmetic w b hb).out ∘ address b) x y =
      fun j => y j ^^ expected b ((booleanWordLSBValue w (booleanWordAdderLeft w x) : ℚ)/
        (booleanWordLSBValue w (booleanWordAdderRight w x) : ℚ)) (address b j) := by
    funext j
    change (y j ^^ (arithmetic w b hb).value x (address b j))=_
    rw [value_expected w b hb x hv hu]
  rw [ho] at h
  exact h

theorem coherent (w b : ℕ) (hb : 0<b) {L : ℕ}
    (e : Fin (2*w+(arithmetic w b hb).nodes+outputWidth b) ↪ Fin L)
    (T : Type) [Fintype T] (bg : T → Reg L) (x : T → Reg (2*w))
    (y : T → Reg (outputWidth b)) (a : T → ℂ)
    (hv : ∀ t, 0<booleanWordLSBValue w (booleanWordAdderRight w (x t)))
    (hu : ∀ t, booleanWordLSBValue w (booleanWordAdderLeft w (x t))≤
      booleanWordLSBValue w (booleanWordAdderRight w (x t))) :
    ApplyGate (finiteCodeWordMatrix L (code w b hb e))
      (∑ t, a t • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e (bg t)
        (booleanDAGInput (2*w) (arithmetic w b hb).nodes (outputWidth b) (x t) (y t)))) =
      ∑ t, a t • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e (bg t)
        (booleanDAGInput (2*w) (arithmetic w b hb).nodes (outputWidth b) (x t)
          (fun j => y t j ^^ expected b ((booleanWordLSBValue w (booleanWordAdderLeft w (x t)) : ℚ)/
            (booleanWordLSBValue w (booleanWordAdderRight w (x t)) : ℚ)) (address b j)))) := by
  classical
  simp only [ApplyGate,Matrix.mulVec_sum,Matrix.mulVec_smul]
  apply Finset.sum_congr rfl
  intro t _
  rw [show finiteCodeWordMatrix L (code w b hb e) *ᵥ Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e (bg t)
    (booleanDAGInput (2*w) (arithmetic w b hb).nodes (outputWidth b) (x t) (y t))) = _ from
      basis w b hb e (bg t) (x t) (y t) (hv t) (hu t)]

theorem resources (w b : ℕ) (hb : 0<b) {L : ℕ}
    (e : Fin (2*w+(arithmetic w b hb).nodes+outputWidth b) ↪ Fin L) :
    finiteWordLegal L (code w b hb e) = true ∧
      QueryCount (finiteCodeCircuit L (code w b hb e))=0 ∧
      GateCount (finiteCodeCircuit L (code w b hb e))=(code w b hb e).length ∧
      (code w b hb e).length ≤
        30*(256*b*(w+b+3)^2+10*w+65*b+65)+5*b+3 := by
  obtain ⟨hl,hq,hg,hbound⟩ := grandBooleanCode_resources
    (arithmetic w b hb).graph ((arithmetic w b hb).out ∘ address b) e
  have hn := nodes_arithmetic_le w b hb
  have ho : outputWidth b=5*b+3 := by dsimp [outputWidth]; omega
  exact ⟨hl,hq,hg,hbound.trans (by rw [ho]; omega)⟩

end RegisteredArithmetic
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
