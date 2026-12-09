import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCountArray
import QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWordSemantics
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! The separate one-slot, height-zero count/preparation/unload component.
There is no RR or label transfer. The actual Boolean load and its paid
adjoint cancel on the entire physical space, including dirty scratch.
This is not an identity claim for the original source channel: its image
computation, cleanup and output observation remain separate consumers. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanSingleton
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord

def width {m c : ℕ} (g : GrandDAGBlock m (Fin c)) : ℕ := m+g.nodes+c

def countLoad {m c : ℕ} (g : GrandDAGBlock m (Fin c)) : List FiniteGateCode :=
  grandBooleanCode g.graph g.out (Function.Embedding.refl _)

def word {m c : ℕ} (g : GrandDAGBlock m (Fin c)) : List FiniteGateCode :=
  countLoad g++finiteWordAdjoint (countLoad g)

theorem width_exact {m c : ℕ} (g : GrandDAGBlock m (Fin c)) : width g=m+g.nodes+c := rfl

theorem countLoad_resources {m c : ℕ} (g : GrandDAGBlock m (Fin c)) :
    finiteWordLegal (width g) (countLoad g)=true ∧
      QueryCount (finiteCodeCircuit (width g) (countLoad g))=0 ∧
      GateCount (finiteCodeCircuit (width g) (countLoad g))=(countLoad g).length ∧
      (countLoad g).length ≤ 30*g.nodes+c :=
  grandBooleanCode_resources g.graph g.out (Function.Embedding.refl _)

/-- Full matrix equality, with neither a clean-node nor a correct-count
premise. The inverse is the actual paid reversed positive-gate word. -/
theorem word_matrix {m c : ℕ} (g : GrandDAGBlock m (Fin c)) :
    finiteCodeWordMatrix (width g) (word g)=(1 : Matrix (Reg (width g)) (Reg (width g)) ℂ) := by
  have hl := (countLoad_resources g).1
  rw [word,finiteWordMatrix_append,finiteWordMatrix_adjoint (width g) (countLoad g) hl]
  exact Matrix.mem_unitaryGroup_iff'.mp
    (finite_code_word_determinant_invariant (width g) (countLoad g) hl).1

theorem word_action {m c : ℕ} (g : GrandDAGBlock m (Fin c)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (width g))) :
    finiteCodeWordMatrix (width g) (word g) *ᵥ ψ=ψ := by
  rw [word_matrix,Matrix.one_mulVec]

/-- Both complete executions are charged; an identity denotation does not
make this count/preparation/unload component free. -/
theorem word_resources {m c : ℕ} (g : GrandDAGBlock m (Fin c)) :
    finiteWordLegal (width g) (word g)=true ∧
      QueryCount (finiteCodeCircuit (width g) (word g))=0 ∧
      GateCount (finiteCodeCircuit (width g) (word g))=(word g).length ∧
      (word g).length=2*(countLoad g).length ∧
      (word g).length ≤ 2*(30*g.nodes+c) := by
  have hl := countLoad_resources g
  have ha := finite_gate_word_paid_adjoint_semantics (width g) (countLoad g)
    (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) hl.1
  have hw : finiteWordLegal (width g) (word g)=true := by
    simpa only [word,finiteWordLegal,List.all_append,Bool.and_eq_true] using ⟨hl.1,ha.1⟩
  have hn : (word g).length=2*(countLoad g).length := by
    rw [word,List.length_append,ha.2.1]
    omega
  refine ⟨hw,(finiteCodeCircuit_counts _ _).1,(finiteCodeCircuit_counts _ _).2,hn,?_⟩
  rw [hn]
  exact Nat.mul_le_mul_left 2 hl.2.2.2

theorem zero_capacity_iff (R J : ℕ) : R+J=0 ↔ R=0 ∧ J=0 := by omega

theorem outputWidth_zero (k : ℕ) : GrandDAGCounts.OutputWidth 0 0 k=k+1 := by
  simp [GrandDAGCounts.OutputWidth]

theorem position_unique (pos : GrandDAGCounts.Position 0 0) : pos=(0,0) := by
  apply Prod.ext
  · apply Fin.ext
    have h := pos.1.isLt
    change pos.1.val < 1 at h
    change pos.1.val=0
    omega
  · apply Fin.ext
    have h := pos.2.isLt
    change pos.2.val < 1 at h
    change pos.2.val=0
    omega

/-- A one-leaf normalized target has scalar one; total zero uses the same
unit-amplitude fallback rather than the undefined normalization ratio. -/
noncomputable def singletonAmplitude (total : ℕ) : ℂ :=
  if total=0 then 1 else (Real.sqrt ((total : ℝ)/(total : ℝ)) : ℂ)

theorem singletonAmplitude_one (total : ℕ) : singletonAmplitude total=1 := by
  by_cases ht : total=0
  · simp only [singletonAmplitude,if_pos ht]
  · have htR : (total : ℝ)≠0 := by exact_mod_cast ht
    rw [singletonAmplitude,if_neg ht,div_self htR,Real.sqrt_one,Complex.ofReal_one]

theorem singleton_target (total L : ℕ) (z : Reg L) :
    singletonAmplitude total • Qatlib.Foundations.PureStateMath.Ket z=Qatlib.Foundations.PureStateMath.Ket z := by
  rw [singletonAmplitude_one,one_smul]

theorem singleton_target_normalized (total L : ℕ) (z : Reg L) :
    Qatlib.Foundations.PureStateMath.Normalized (singletonAmplitude total • Qatlib.Foundations.PureStateMath.Ket z) := by
  rw [singleton_target]
  exact normalized_ket z

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanSingleton
