import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GeometricSelectorData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GeometricCoinLaw
import Qatlib.Concepts.QftPreparation.LocalQFTImplementation
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-!
The physical prefix and retained material register occupy disjoint banks.
These semantic bridges consume the actual mapped gate words of the selector.
They do not supply a branch operator or a correct prefix as an input promise.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.GeometricSelector
open Qatlib Matrix
open scoped Classical BigOperators
set_option autoImplicit false

def coinEmbedding {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ) :
    Fin ((d+1)*b) ↪ Fin (width p d b) :=
  ⟨coinWire p d b,by
    intro i j h
    apply Fin.ext
    have hv := congrArg Fin.val h
    dsimp only [coinWire,prefixWires,Function.Embedding.coeFn_mk] at hv
    omega⟩

private noncomputable def hadamardWord (n : ℕ) : List (ReflectionGate n) :=
  (List.finRange n).map (fun i => .inl (i,Hadamard))

private theorem hadamard_local {n : ℕ} (ws : List (Fin n)) :
    reflectionProgramMatrix (ws.map (fun w => .inl (w,Hadamard)))=
      localProgramMatrix (ws.map Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum.LocalQFTGate.h) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons,reflectionProgramMatrix,localProgramMatrix_cons,ih]
    congr 1
    ext x y
    rw [reflectionGateMatrix,wireGate_apply,localGateMatrix_h]

private theorem hadamard_matrix (n : ℕ) :
    reflectionProgramMatrix (hadamardWord n)=HadamardN n := by
  rw [hadamardWord,hadamard_local]
  exact localProgramMatrix_localHadamard n

private theorem hadamard_legal (n : ℕ) : reflectionLegal (hadamardWord n) := by
  intro g hg
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
  exact hadamard_unitary

/-- The physical coin gates prepare a uniform sum on precisely their own
wires. Every outside bit is arbitrary and retained. -/
theorem coin_prepare {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ)
    (s : Reg (width p d b)) :
    Run 1 (reflectionCompile (coinSteps p d b))
      (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (coinEmbedding p d b) s (ZeroStr ((d+1)*b))))=
      ((Real.sqrt 2 : ℂ)⁻¹)^((d+1)*b) •
        ∑ x : Reg ((d+1)*b), Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (coinEmbedding p d b) s x) := by
  have hw : coinSteps p d b=
      (hadamardWord ((d+1)*b)).map (knownWireGateMap (coinEmbedding p d b)) := by
    simp only [coinSteps,hadamardWord,List.map_map,Function.comp_def,knownWireGateMap,
      coinEmbedding,Function.Embedding.coeFn_mk]
  rw [hw,←wire_context_ket,wire_context_program _ _ _ _ _ (hadamard_legal ((d+1)*b)),
    run_reflectionCompile,hadamard_matrix]
  change wireContextEmbed (coinEmbedding p d b) s
    ((HadamardN ((d+1)*b)) *ᵥ Qatlib.Foundations.PureStateMath.Ket (ZeroStr ((d+1)*b)))=_
  rw [hadamardN_mulVec_ket_zero]
  simp only [wireContextEmbed,Finset.smul_sum]

theorem data_prefix_disjoint {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ)
    (i : Fin (B p d)) (j : Fin (K d b)) :
    dataWires p d b i≠prefixWires p d b j := by
  intro h
  have hv := congrArg Fin.val h
  have hi := i.isLt
  dsimp only [dataWires,prefixWires,Function.Embedding.coeFn_mk] at hv
  omega

theorem contexts_commute {a b L : ℕ} (e : Fin a ↪ Fin L) (f : Fin b ↪ Fin L)
    (hdis : ∀ i j, e i≠f j) (s : Reg L) (x : Reg a) (y : Reg b) :
    wireContextExtend e (wireContextExtend f s y) x=
      wireContextExtend f (wireContextExtend e s x) y := by
  funext k
  by_cases he : ∃ i, e i=k
  · obtain ⟨i,rfl⟩ := he
    have hf : ¬ ∃ j, f j=e i := by rintro ⟨j,hj⟩; exact hdis i j hj.symm
    rw [(wire_context_extend a L e _).1,
      (wire_context_extend b L f _).2.1 _ _ hf,(wire_context_extend a L e s).1]
  · by_cases hf : ∃ j, f j=k
    · obtain ⟨j,rfl⟩ := hf
      rw [(wire_context_extend a L e _).2.1 _ _ he,
        (wire_context_extend b L f s).1,(wire_context_extend b L f _).1]
    · rw [(wire_context_extend a L e _).2.1 _ _ he,
        (wire_context_extend b L f s).2.1 _ _ hf,
        (wire_context_extend b L f _).2.1 _ _ hf,
        (wire_context_extend a L e s).2.1 _ _ he]

/-- Moving the actual prefix word past arbitrary material amplitudes uses
disjoint physical wires, not a clean-material promise. -/
theorem prefix_raw_action {W : ℕ} (p : BooleanDAGWord W 1) (d b : ℕ)
    (s : Reg (width p d b)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (B p d)))
    (x : Reg ((d+1)*b)) (y : Reg (d+1+1)) :
    Run 1 (reflectionCompile (prefixSteps p d b))
      (wireContextEmbed (dataWires p d b)
        (wireContextExtend (prefixWires p d b) s
          (booleanDAGInput ((d+1)*b) (P d b).nodes (d+1+1) x y)) ψ)=
      wireContextEmbed (dataWires p d b)
        (wireContextExtend (prefixWires p d b) s
          (booleanDAGInput ((d+1)*b) (P d b).nodes (d+1+1) x
            (fun j => y j ^^ GeometricCoinPrefix.prefix (d+1) b x j.val))) ψ := by
  let a := booleanDAGInput ((d+1)*b) (P d b).nodes (d+1+1) x y
  let z := booleanDAGInput ((d+1)*b) (P d b).nodes (d+1+1) x
    (fun j => y j ^^ GeometricCoinPrefix.prefix (d+1) b x j.val)
  have hlocal := GeometricCoinPrefix.basis (d+1) b x y
  change Run 1 (reflectionCompile (GeometricCoinPrefix.steps (d+1) b)) (Qatlib.Foundations.PureStateMath.Ket a)=Qatlib.Foundations.PureStateMath.Ket z at hlocal
  have hb (u : Reg (B p d)) :
      Run 1 (reflectionCompile (prefixSteps p d b))
        (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (dataWires p d b) (wireContextExtend (prefixWires p d b) s a) u))=
        Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (dataWires p d b) (wireContextExtend (prefixWires p d b) s z) u) := by
    rw [contexts_commute _ _ (data_prefix_disjoint p d b)]
    rw [←wire_context_ket]
    change Run 1 (reflectionCompile
      ((GeometricCoinPrefix.steps (d+1) b).map (knownWireGateMap (prefixWires p d b)))) _=_
    rw [wire_context_program _ _ _ _ _ (GeometricCoinPrefix.resources (d+1) b).1,
      hlocal,wire_context_ket,←contexts_commute _ _ (data_prefix_disjoint p d b)]
  simp only [wireContextEmbed,run_reflectionCompile_sum,run_reflectionCompile_smul]
  exact Finset.sum_congr rfl (fun u _ => congrArg (fun t => ψ u • t) (hb u))

end QuantumAlgorithmResearch.RitzQuantumAccess.GeometricSelector
