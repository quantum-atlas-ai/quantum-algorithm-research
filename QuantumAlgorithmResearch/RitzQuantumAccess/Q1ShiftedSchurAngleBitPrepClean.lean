import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurAngleBitPrepHadamard
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurAngleBitPrepFold
import Qatlib.Concepts.BlockEncoding.LinearCombination
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth

/- Actual clean-tag execution. SAME negativeHSteps/prepSteps; no new word,
resource helper, supplied angle or root-search promise. The clean formula is
exact for actual decoded raw angle bits. Positivity/root approximation and
wiring these controls to the paid bracket loop remain separate. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurAngleBitPrep
open Qatlib Matrix
open scoped Classical
set_option autoImplicit false

private theorem high_low_distinct (b : ℕ) : highWire b≠lowWire b := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [highWire,lowWire] at hv
  omega

private theorem x_ket {W : ℕ} (c : Fin W) (x : Reg W) :
    ApplyGate (wireGate W c PauliX) (Qatlib.Foundations.PureStateMath.Ket x)=Qatlib.Foundations.PureStateMath.Ket (Function.update x c (!(x c))) := by
  rw [applyGate_wireGate_ket]
  cases hx : x c <;> simp [PauliX,permMatrix]

/-- X on a distinct control wire transports an entire target fibre, preserving
both target amplitudes. This includes spectators and arbitrary dirty bits. -/
private theorem x_fibre {W : ℕ} (c t : Fin W) (hct : c≠t)
    (x : Reg W) (phi : Qatlib.Foundations.PureStateMath.QState Bool) :
    ApplyGate (wireGate W c PauliX) (multiWireState t x phi)=
      multiWireState t (Function.update x c (!(x c))) phi := by
  have hu (a : Bool) : Function.update (Function.update x t a) c
      (!((Function.update x t a) c)) =
      Function.update (Function.update x c (!(x c))) t a := by
    rw [Function.update_of_ne hct]
    exact Function.update_comm hct.symm a (!(x c)) x
  simp only [multiWireState,reflectionApplyGate_add,reflectionApplyGate_smul,x_ket,hu]

private theorem x_single_run {W : ℕ} (c : Fin W) (psi : Qatlib.Foundations.PureStateMath.QState (Reg W)) :
    Run (1 : Matrix (Reg W) (Reg W) ℂ)
      (reflectionCompile [.inl (c,PauliX)]) psi=ApplyGate (wireGate W c PauliX) psi := by
  rw [run_reflectionCompile]
  simp only [reflectionProgramMatrix,Matrix.one_mul,reflectionGateMatrix]

/-- The actual X/six-gate-H/X word has exact negative control, including all
relative/global phase. Every physical bit other than low is restored. -/
theorem negative_h_run (b : ℕ) (x : Reg (width b)) (phi : Qatlib.Foundations.PureStateMath.QState Bool) :
    Run (1 : Matrix (Reg (width b)) (Reg (width b)) ℂ)
      (reflectionCompile (negativeHSteps b)) (multiWireState (lowWire b) x phi)=
      multiWireState (lowWire b) x
        (ApplyGate (if x (highWire b) then 1 else Hadamard) phi) := by
  rw [negativeHSteps]
  simp only [reflectionCompile_append,run_append,x_single_run]
  rw [x_fibre _ _ (high_low_distinct b),controlled_h_run,
    x_fibre _ _ (high_low_distinct b)]
  have hrestore : Function.update
      (Function.update x (highWire b) (!(x (highWire b)))) (highWire b)
      (!((Function.update x (highWire b) (!(x (highWire b)))) (highWire b)))=x := by
    simp only [Function.update_self,Bool.not_not,Function.update_idem,Function.update_eq_self]
  rw [hrestore,Function.update_self]
  cases x (highWire b) <;> simp

private theorem target_false_ket {W : ℕ} (t : Fin W) (x : Reg W) (hx : x t=false) :
    multiWireState t x (Qatlib.Foundations.PureStateMath.Ket false)=Qatlib.Foundations.PureStateMath.Ket x := by
  have h := multiWireState_ket t x
  simpa only [hx] using h

private theorem run_add (b : ℕ) (gs : List (ReflectionGate (width b)))
    (psi chi : Qatlib.Foundations.PureStateMath.QState (Reg (width b))) :
    Run (1 : Matrix (Reg (width b)) (Reg (width b)) ℂ) (reflectionCompile gs) (psi+chi)=
      Run 1 (reflectionCompile gs) psi+Run 1 (reflectionCompile gs) chi := by
  simp only [run_reflectionCompile,reflectionApplyGate_add]

private theorem negative_h_high_true (b : ℕ) (x : Reg (width b))
    (hx : x (highWire b)=true) :
    Run (1 : Matrix (Reg (width b)) (Reg (width b)) ℂ)
      (reflectionCompile (negativeHSteps b)) (Qatlib.Foundations.PureStateMath.Ket x)=Qatlib.Foundations.PureStateMath.Ket x := by
  have h := negative_h_run b x (Qatlib.Foundations.PureStateMath.Ket (x (lowWire b)))
  rw [multiWireState_ket] at h
  simpa only [hx,if_true,applyGate_one,multiWireState_ket] using h

private theorem negative_h_clean_tags (b : ℕ) (x : Reg (width b))
    (hlo : x (lowWire b)=false) (hhi : x (highWire b)=false) :
    Run (1 : Matrix (Reg (width b)) (Reg (width b)) ℂ)
      (reflectionCompile (negativeHSteps b)) (Qatlib.Foundations.PureStateMath.Ket x)=
      (Real.sqrt 2 : ℂ)⁻¹ • Qatlib.Foundations.PureStateMath.Ket x+
        (Real.sqrt 2 : ℂ)⁻¹ • Qatlib.Foundations.PureStateMath.Ket (Function.update x (lowWire b) true) := by
  have h := negative_h_run b x (Qatlib.Foundations.PureStateMath.Ket false)
  rw [target_false_ket _ _ hlo] at h
  have hu : Function.update x (lowWire b) false=x := by
    simpa only [hlo] using Function.update_eq_self (lowWire b) x
  have hf : ApplyGate Hadamard (Qatlib.Foundations.PureStateMath.Ket false) false=(Real.sqrt 2 : ℂ)⁻¹ := by
    simp [ApplyGate,mulVec_ket_apply,Hadamard]
  have ht : ApplyGate Hadamard (Qatlib.Foundations.PureStateMath.Ket false) true=(Real.sqrt 2 : ℂ)⁻¹ := by
    simp [ApplyGate,mulVec_ket_apply,Hadamard]
  rw [h]
  simp [hhi,multiWireState,hf,ht,hu]

/-- Full actual prepSteps column on clean tags00. The angle is decoded from
actual physical controls; no dynamic real angle is supplied. For root-search
angles in [0,pi/2], all three displayed amplitudes are nonnegative. The
zero-amplitude fourth tag never enters this exact column formula. -/
theorem prep_clean_run (b : ℕ) (x : Reg (width b))
    (hlo : x (lowWire b)=false) (hhi : x (highWire b)=false) :
    let r := booleanWordLSBValue b (fun j => x (angleWire b j))
    let theta := Real.pi*(r:ℝ)/(2:ℝ)^b
    Run (1 : Matrix (Reg (width b)) (Reg (width b)) ℂ)
      (reflectionCompile (prepSteps b)) (Qatlib.Foundations.PureStateMath.Ket x)=
      ((Real.cos theta : ℂ)/(Real.sqrt 2 : ℂ)) • Qatlib.Foundations.PureStateMath.Ket x+
      ((Real.cos theta : ℂ)/(Real.sqrt 2 : ℂ)) • Qatlib.Foundations.PureStateMath.Ket (Function.update x (lowWire b) true)+
      (Real.sin theta : ℂ) • Qatlib.Foundations.PureStateMath.Ket (Function.update x (highWire b) true) := by
  let r := booleanWordLSBValue b (fun j => x (angleWire b j))
  let theta : ℝ := Real.pi*(r:ℝ)/(2:ℝ)^b
  have hhalf : (-2*Real.pi*(r:ℝ)/(2:ℝ)^b)/2 = -theta := by dsimp only [theta]; ring
  have hr : qubitEulerRotation (-2*Real.pi*(r:ℝ)/(2:ℝ)^b) =
      Matrix.of (fun i j : Bool => if i=j then (Real.cos theta : ℂ)
        else if i then (Real.sin theta : ℂ) else -(Real.sin theta : ℂ)) := by
    ext i j
    simp only [qubitEulerRotation,Matrix.of_apply,hhalf,Real.cos_neg,Real.sin_neg]
    split_ifs <;> simp
  have hf : ApplyGate (qubitEulerRotation (-2*Real.pi*(r:ℝ)/(2:ℝ)^b)) (Qatlib.Foundations.PureStateMath.Ket false) false=
      (Real.cos theta : ℂ) := by
    rw [hr]
    simp [ApplyGate,mulVec_ket_apply]
  have ht : ApplyGate (qubitEulerRotation (-2*Real.pi*(r:ℝ)/(2:ℝ)^b)) (Qatlib.Foundations.PureStateMath.Ket false) true=
      (Real.sin theta : ℂ) := by
    rw [hr]
    simp [ApplyGate,mulVec_ket_apply]
  have hu : Function.update x (highWire b) false=x := by
    simpa only [hhi] using Function.update_eq_self (highWire b) x
  have ha : Run (1 : Matrix (Reg (width b)) (Reg (width b)) ℂ)
      (reflectionCompile (angleSteps b)) (Qatlib.Foundations.PureStateMath.Ket x)=
      (Real.cos theta : ℂ) • Qatlib.Foundations.PureStateMath.Ket x+
        (Real.sin theta : ℂ) • Qatlib.Foundations.PureStateMath.Ket (Function.update x (highWire b) true) := by
    have h := angle_run b x (Qatlib.Foundations.PureStateMath.Ket false)
    rw [target_false_ket _ _ hhi] at h
    change Run (1 : Matrix (Reg (width b)) (Reg (width b)) ℂ)
      (reflectionCompile (angleSteps b)) (Qatlib.Foundations.PureStateMath.Ket x) =
      multiWireState (highWire b) x
        (ApplyGate (qubitEulerRotation (-2*Real.pi*(r:ℝ)/(2:ℝ)^b)) (Qatlib.Foundations.PureStateMath.Ket false)) at h
    rw [h]
    simp only [multiWireState,hf,ht,hu]
  have hh := negative_h_clean_tags b x hlo hhi
  have hbranch := negative_h_high_true b (Function.update x (highWire b) true)
    (Function.update_self _ _ _)
  rw [prepSteps,reflectionCompile_append,run_append,ha,run_add,
    run_reflectionCompile_smul,run_reflectionCompile_smul,hh,hbranch]
  simp only [smul_add,smul_smul,div_eq_mul_inv,theta,r]

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurAngleBitPrep
