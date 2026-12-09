import QuantumAlgorithmResearch.CouplingWarmStart.FactoryNativeMCX
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open QuantumAlgorithmResearch.CouplingWarmStart Matrix
open scoped BigOperators
set_option autoImplicit false
namespace QuantumAlgorithmResearchTests.CouplingWarmStartLocalHadamardRegression

theorem literal_degree_zero : hcLocalHadamardWord (0 : Fin 1) [] []=[.h 0] := rfl

theorem literal_degree_one : hcLocalHadamardWord (1 : Fin 2) [0] []=
    [.tdg 1,.tdg 1,.h 1,.tdg 1,.h 1,.t 1,.t 1,
     .h 1,.x 0,.cx 0 1,.x 0,.h 1,
     .tdg 1,.tdg 1,.h 1,.t 1,.h 1,.t 1,.t 1] := by
  with_unfolding_all rfl

theorem literal_degree_two : hcLocalHadamardWord (1 : Fin 3) [0,2] []=
    [.tdg 1,.tdg 1,.h 1,.tdg 1,.h 1,.t 1,.t 1,.h 1,.x 0,.x 2,
     .h 1,.cx 2 1,.tdg 1,.cx 0 1,.t 1,.cx 2 1,.tdg 1,.cx 0 1,
     .t 2,.t 1,.h 1,.cx 0 2,.t 0,.tdg 2,.cx 0 2,
     .x 2,.x 0,.h 1,.tdg 1,.tdg 1,.h 1,.t 1,.h 1,.t 1,.t 1] := by
  with_unfolding_all rfl

/-- Literal full-physical amplitude equality, with arbitrary target and
spectators; the only initialization premise is on the supplied scratch. -/
theorem raw_basis {W : ℕ} (t : Fin W) (cs ws : List (Fin W))
    (hnd : (cs++[t]++ws).Nodup) (hlen : cs.length-2 ≤ ws.length)
    (x : Reg W) (hclean : ∀ w∈ws,x w=false) :
    Run (1 : Matrix (Reg W) (Reg W) ℂ) (finiteCodeCircuit W (hcLocalHadamardWord t cs ws))
      (Qatlib.Foundations.PureStateMath.Ket x)=if cs.all (fun w => !(x w)) then ApplyGate (wireGate W t Hadamard) (Qatlib.Foundations.PureStateMath.Ket x)
        else Qatlib.Foundations.PureStateMath.Ket x := hcLocalHadamardWord_basis t cs ws hnd hlen x hclean

theorem actual_legality {W : ℕ} (t : Fin W) (cs ws : List (Fin W))
    (hnd : (cs++[t]++ws).Nodup) (hlen : cs.length-2 ≤ ws.length) :
    finiteWordLegal W (hcLocalHadamardWord t cs ws)=true :=
  hcLocalHadamardWord_legal t cs ws hnd hlen

theorem actual_word_counts {W : ℕ} (t : Fin W) (cs ws : List (Fin W))
    (hlen : cs.length-2 ≤ ws.length) :
    QueryCount (finiteCodeCircuit W (hcLocalHadamardWord t cs ws))=0 ∧
      GateCount (finiteCodeCircuit W (hcLocalHadamardWord t cs ws))=
        if cs.length=0 then 1 else if cs.length=1 then 19 else 32*cs.length-29 :=
  hcLocalHadamardWord_counts t cs ws hlen

private def freeDirty : Reg 3 := ![true,false,true]
private def blockedDirty : Reg 3 := ![true,true,true]
private def cleared : Reg 3 := ![false,false,true]

theorem free_dirty_negative_amplitude :
    Run (1 : Matrix (Reg 3) (Reg 3) ℂ)
      (finiteCodeCircuit 3 (hcLocalHadamardWord (0 : Fin 3) [1] [])) (Qatlib.Foundations.PureStateMath.Ket freeDirty)=
      (Real.sqrt 2 : ℂ)⁻¹ • Qatlib.Foundations.PureStateMath.Ket cleared-(Real.sqrt 2 : ℂ)⁻¹ • Qatlib.Foundations.PureStateMath.Ket freeDirty := by
  have he := hcLocalHadamardWord_basis (0 : Fin 3) [1] []
    (by decide) (by decide) freeDirty (by simp)
  have h0 : Function.update freeDirty (0 : Fin 3) false=cleared := by
    funext i
    fin_cases i <;> rfl
  have h1 : Function.update freeDirty (0 : Fin 3) true=freeDirty := by
    funext i
    fin_cases i <;> rfl
  have hf : ([1] : List (Fin 3)).all (fun w => !(freeDirty w))=true := rfl
  simp only [hf,ite_true] at he
  rw [applyGate_wireGate_ket,h0,h1] at he
  simpa [freeDirty,Hadamard,sub_eq_add_neg,neg_smul] using he

theorem blocked_dirty_exact_identity :
    Run (1 : Matrix (Reg 3) (Reg 3) ℂ)
      (finiteCodeCircuit 3 (hcLocalHadamardWord (0 : Fin 3) [1] [])) (Qatlib.Foundations.PureStateMath.Ket blockedDirty)=Qatlib.Foundations.PureStateMath.Ket blockedDirty := by
  simpa [blockedDirty] using hcLocalHadamardWord_basis (0 : Fin 3) [1] []
    (by decide) (by decide) blockedDirty (by simp)

/-- The spectator stays true on both branches; the imaginary relative
coefficient survives coherently between free and blocked sectors. -/
theorem imaginary_cross_sector :
    Run (1 : Matrix (Reg 3) (Reg 3) ℂ)
      (finiteCodeCircuit 3 (hcLocalHadamardWord (0 : Fin 3) [1] []))
      (Qatlib.Foundations.PureStateMath.Ket freeDirty+Complex.I • Qatlib.Foundations.PureStateMath.Ket blockedDirty)=
      ((Real.sqrt 2 : ℂ)⁻¹ • Qatlib.Foundations.PureStateMath.Ket cleared-(Real.sqrt 2 : ℂ)⁻¹ • Qatlib.Foundations.PureStateMath.Ket freeDirty)+
        Complex.I • Qatlib.Foundations.PureStateMath.Ket blockedDirty := by
  have hlin (ψ φ : Qatlib.Foundations.PureStateMath.QState (Reg 3)) :
      Run (1 : Matrix (Reg 3) (Reg 3) ℂ)
        (finiteCodeCircuit 3 (hcLocalHadamardWord (0 : Fin 3) [1] [])) (ψ+Complex.I • φ)=
        Run 1 (finiteCodeCircuit 3 (hcLocalHadamardWord (0 : Fin 3) [1] [])) ψ+
          Complex.I • Run 1 (finiteCodeCircuit 3 (hcLocalHadamardWord (0 : Fin 3) [1] [])) φ := by
    simp only [finite_phase_word_run,ApplyGate,Matrix.mulVec_add,Matrix.mulVec_smul]
  rw [hlin,free_dirty_negative_amplitude,blocked_dirty_exact_identity]

/-- Degree three uses one scratch qubit and exactly 67 actual tags; supplying
an extra unused clean wire does not change its program or its bill. -/
theorem scratch_and_unused_wire_word :
    hcLocalHadamardWord (0 : Fin 6) [1,2,3] [4,5]=hcLocalHadamardWord (0 : Fin 6) [1,2,3] [4] ∧
      (hcLocalHadamardWord (0 : Fin 6) [1,2,3] [4,5]).length=67 := by
  constructor
  · with_unfolding_all rfl
  · simpa using hcLocalHadamardWord_length (0 : Fin 6) [1,2,3] [4,5] (by decide)

end QuantumAlgorithmResearchTests.CouplingWarmStartLocalHadamardRegression
