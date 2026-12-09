import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurCoherentMagnitude
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurSignedPrep
import Qatlib.Concepts.LchsSimulation.StaticLchs.HybridError
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.WalkFind.SearchAlgorithm
open Qatlib.Concepts.CopyEvolution.Discriminate

namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurCoherentSignedPrep
open Qatlib Matrix
open ShiftedSchurCoherentMagnitude (ValidLabel rowCoeffs coefficientState idealCoeffs)
open ShiftedSchurPhaseContext
open scoped BigOperators
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurWeightSearch.program ShiftedSchurWeightPair.program
  ShiftedSchurBracketStep.program q1CosWordProgram booleanSignedExprProgram
  ShiftedSchurWeightSearch.result Run reflectionCompile
  ShiftedSchurSearchPrep.steps ShiftedSchurSearchPrep.searchSteps ShiftedSchurSearchPrep.prepSteps

abbrev oldWidth (n t : ℕ) :=
  ShiftedSchurCoherentMagnitude.frameWidth n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1)

abbrev width (n t : ℕ) :=
  ShiftedSchurSignedPrep.width n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1)

noncomputable def extendState (n t : ℕ) (psi : Qatlib.Foundations.PureStateMath.QState (Reg (oldWidth n t))) :
    Qatlib.Foundations.PureStateMath.QState (Reg (width n t)) :=
  wireContextEmbed (oldPrefix
    (actualSourceWidth n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1)) n)
    (fun _ => false) psi

noncomputable def inputState (n t : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState (ValidLabel n)) :
    Qatlib.Foundations.PureStateMath.QState (Reg (width n t)) :=
  extendState n t (ShiftedSchurCoherentMagnitude.inputState n t alpha)

/-- Explicit original-label physical three-row target, including its relative
phases. It is not defined by running the approximating circuit. -/
noncomputable def idealState (n t : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState (ValidLabel n)) :
    Qatlib.Foundations.PureStateMath.QState (Reg (width n t)) :=
  ∑ a : ValidLabel n, alpha a • ShiftedSchurSignedPrep.column n
    (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1) a.val.1 a.val.2.1 a.val.2.2
    (Real.sqrt (ShiftedSchurPhysicalColumnError.physicalProbability n a.val.1 a.val.2.1 a.val.2.2))
    (Real.sqrt (1-ShiftedSchurPhysicalColumnError.physicalProbability n a.val.1 a.val.2.1 a.val.2.2))

private theorem wc_sum {a L : ℕ} {J : Type} [Fintype J]
    (f : Fin a ↪ Fin L) (z : Reg L) (psi : J → Qatlib.Foundations.PureStateMath.QState (Reg a)) :
    wireContextEmbed f z (∑ j, psi j)=∑ j, wireContextEmbed f z (psi j) := by
  simp only [wireContextEmbed,Finset.sum_apply,Finset.sum_smul]
  exact Finset.sum_comm

private theorem wc_smul {a L : ℕ} (f : Fin a ↪ Fin L) (z : Reg L)
    (c : ℂ) (psi : Qatlib.Foundations.PureStateMath.QState (Reg a)) :
    wireContextEmbed f z (c • psi)=c • wireContextEmbed f z psi := by
  simp only [wireContextEmbed,Pi.smul_apply,Finset.smul_sum,smul_smul,smul_eq_mul]

private theorem wc_sub {a L : ℕ} (f : Fin a ↪ Fin L) (z : Reg L)
    (psi phi : Qatlib.Foundations.PureStateMath.QState (Reg a)) :
    wireContextEmbed f z (psi-phi)=wireContextEmbed f z psi-wireContextEmbed f z phi := by
  simp only [wireContextEmbed,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]

private theorem wc_three {a L : ℕ} (f : Fin a ↪ Fin L) (z : Reg L)
    (i j k : Reg a) (c d : ℂ) :
    wireContextEmbed f z (c • Qatlib.Foundations.PureStateMath.Ket i+c • Qatlib.Foundations.PureStateMath.Ket j+d • Qatlib.Foundations.PureStateMath.Ket k)=
      c • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend f z i)+c • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend f z j)+
      d • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend f z k) := by
  have hadd (psi phi : Qatlib.Foundations.PureStateMath.QState (Reg a)) :
      wireContextEmbed f z (psi+phi)=wireContextEmbed f z psi+wireContextEmbed f z phi := by
    simp only [wireContextEmbed,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  simp only [hadd,wc_smul,wire_context_ket]

private theorem extend_sum (n t : ℕ) {J : Type} [Fintype J]
    (psi : J → Qatlib.Foundations.PureStateMath.QState (Reg (oldWidth n t))) :
    extendState n t (∑ j, psi j)=∑ j, extendState n t (psi j) :=
  wc_sum _ _ psi

private theorem extend_smul (n t : ℕ) (c : ℂ) (psi : Qatlib.Foundations.PureStateMath.QState (Reg (oldWidth n t))) :
    extendState n t (c • psi)=c • extendState n t psi := wc_smul _ _ c psi

private theorem wc_norm {a L : ℕ} (f : Fin a ↪ Fin L) (z : Reg L)
    (psi : Qatlib.Foundations.PureStateMath.QState (Reg a)) :
    ‖toEuclidean_fromVec (wireContextEmbed f z psi)‖=‖toEuclidean_fromVec psi‖ := by
  have hs : ‖toEuclidean_fromVec (wireContextEmbed f z psi)‖^2=
      ‖toEuclidean_fromVec psi‖^2 := by
    rw [norm_toEuclidean_sq_eq_re_inner,norm_toEuclidean_sq_eq_re_inner,wire_context_inner]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

theorem extendState_norm (n t : ℕ) (psi : Qatlib.Foundations.PureStateMath.QState (Reg (oldWidth n t))) :
    ‖toEuclidean_fromVec (extendState n t psi)‖=‖toEuclidean_fromVec psi‖ :=
  wc_norm _ _ psi

theorem inputState_norm (n t : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState (ValidLabel n)) :
    ‖toEuclidean_fromVec (inputState n t alpha)‖=‖toEuclidean_fromVec alpha‖ :=
  (extendState_norm n t _).trans (ShiftedSchurCoherentMagnitude.inputState_norm n t alpha)

private theorem pad_expansion {I : Type} [Fintype I] [DecidableEq I] {b : ℕ}
    (e : I → Reg b) (v : Qatlib.Foundations.PureStateMath.QState I) :
    finiteBasisPadState e v=∑ i, v i • Qatlib.Foundations.PureStateMath.Ket (e i) := by
  calc
    _ = finiteBasisPadState e (∑ i, v i • Qatlib.Foundations.PureStateMath.Ket i) :=
      congrArg (finiteBasisPadState e) (state_ket_expansion v)
    _ = _ := by
      rw [finiteBasisPadState_sum]
      simp only [finiteBasisPadState_smul,finiteBasisPadState_ket]

private theorem coefficient_expansion (n t : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState (ValidLabel n))
    (u v : ValidLabel n → ℝ) :
    coefficientState n t alpha (fun a => rowCoeffs (u a) (v a)) =
      ∑ a, alpha a • ShiftedSchurPreparedMagnitude.column (N := 2^n) (n := Nat.size (2^n))
        (qw := 2*t+2*n+12) (b := 2*t+8) (qe := 2*t+8) (s := (2*t+8)-1)
        (ShiftedSchurCoherentMagnitude.labelInput n a) (u a) (v a) := by
  unfold coefficientState
  rw [pad_expansion,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fin.sum_univ_three]
  let z (lo hi : Bool) := ShiftedSchurSearchPrep.fullInput (N := 2^n) (n := Nat.size (2^n))
    (qw := 2*t+2*n+12) (b := 2*t+8) (qe := 2*t+8) (s := (2*t+8)-1)
    (ShiftedSchurCoherentMagnitude.labelInput n a) (fun _ => false) lo hi
  let c : ℂ := (u a:ℂ)/(Real.sqrt 2:ℂ)
  let d : ℂ := (v a:ℂ)
  change (alpha a*c) • Qatlib.Foundations.PureStateMath.Ket (z false false)+(alpha a*c) • Qatlib.Foundations.PureStateMath.Ket (z true false)+
    (alpha a*d) • Qatlib.Foundations.PureStateMath.Ket (z false true) =
      alpha a • (c • Qatlib.Foundations.PureStateMath.Ket (z false false)+c • Qatlib.Foundations.PureStateMath.Ket (z true false)+d • Qatlib.Foundations.PureStateMath.Ket (z false true))
  simp only [_root_.smul_add,_root_.smul_smul]

private theorem extend_column (n t : ℕ) (a : ValidLabel n) (u v : ℝ) :
    extendState n t (ShiftedSchurPreparedMagnitude.column (N := 2^n) (n := Nat.size (2^n))
      (qw := 2*t+2*n+12) (b := 2*t+8) (qe := 2*t+8) (s := (2*t+8)-1)
      (ShiftedSchurCoherentMagnitude.labelInput n a) u v) =
      ShiftedSchurSignedPrep.plainColumn n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1)
        a.val.1 a.val.2.1 a.val.2.2 u v := by
  let f := oldPrefix (actualSourceWidth n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1)) n
  let z (lo hi : Bool) : Reg (oldWidth n t) :=
    ShiftedSchurSearchPrep.fullInput (N := 2^n) (n := Nat.size (2^n))
      (qw := 2*t+2*n+12) (b := 2*t+8) (qe := 2*t+8) (s := (2*t+8)-1)
      (ShiftedSchurCoherentMagnitude.labelInput n a) (fun _ => false) lo hi
  let c : ℂ := (u:ℂ)/(Real.sqrt 2:ℂ)
  let d : ℂ := (v:ℂ)
  change wireContextEmbed f (fun _ => false)
    (c • Qatlib.Foundations.PureStateMath.Ket (z false false)+c • Qatlib.Foundations.PureStateMath.Ket (z true false)+d • Qatlib.Foundations.PureStateMath.Ket (z false true)) =
      c • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend f (fun _ => false) (z false false))+
      c • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend f (fun _ => false) (z true false))+
      d • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend f (fun _ => false) (z false true))
  exact wc_three f (fun _ => false) _ _ _ c d

/-- The ideal column is independently identified with the action of the actual
phase word on the explicitly padded physical positive-root columns. -/
theorem ideal_phase_run (n t : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState (ValidLabel n)) :
    Run (I := Reg (width n t)) 1 (reflectionCompile (n := width n t)
      (ShiftedSchurSignedPrep.phaseSteps n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1)))
      (extendState n t (coefficientState n t alpha (idealCoeffs n)))=idealState n t alpha := by
  let u (a : ValidLabel n) := Real.sqrt
    (ShiftedSchurPhysicalColumnError.physicalProbability n a.val.1 a.val.2.1 a.val.2.2)
  let v (a : ValidLabel n) := Real.sqrt
    (1-ShiftedSchurPhysicalColumnError.physicalProbability n a.val.1 a.val.2.1 a.val.2.2)
  have hc := coefficient_expansion n t alpha u v
  change coefficientState n t alpha (idealCoeffs n)=_ at hc
  rw [hc]
  rw [extend_sum,run_reflectionCompile_sum]
  unfold idealState
  apply Finset.sum_congr rfl
  intro a _
  rw [extend_smul,run_reflectionCompile_smul]
  apply congrArg (fun psi => alpha a • psi)
  have he := extend_column n t a (u a) (v a)
  have hp := ShiftedSchurSignedPrep.phase_column_run n (2*t+2*n+12)
    (2*t+8) (2*t+8) ((2*t+8)-1) a.val.1 a.val.2.1 a.val.2.2 (u a) (v a)
  exact (congrArg (Run (1 : Matrix (Reg (width n t)) _ ℂ)
    (reflectionCompile (ShiftedSchurSignedPrep.phaseSteps n (2*t+2*n+12)
      (2*t+8) (2*t+8) ((2*t+8)-1)))) he).trans hp

private theorem phase_norm (n t : ℕ) (psi : Qatlib.Foundations.PureStateMath.QState (Reg (width n t))) :
    ‖toEuclidean_fromVec (Run (I := Reg (width n t)) 1 (reflectionCompile
      (ShiftedSchurSignedPrep.phaseSteps n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1))) psi)‖ =
      ‖toEuclidean_fromVec psi‖ := by
  rw [run_reflectionCompile]
  apply norm_applyGate_of_mem_unitaryGroup
  apply reflectionProgramMatrix_unitary
  exact knownWireMapList_legal _ _ (q1_shifted_schur_phase_resources n).1

/-- Arbitrary coherent clean valid input, the SAME complete paid native word,
and the explicit phased physical target. No dimension or frequency-count loss. -/
theorem coherent_error (n t : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState (ValidLabel n)) :
    ‖toEuclidean_fromVec
      (Run (I := Reg (width n t)) 1 (reflectionCompile (n := width n t)
        (ShiftedSchurSignedPrep.steps n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1)))
        (inputState n t alpha)-idealState n t alpha)‖ ≤
      (Real.sqrt 1487/128/(2:ℝ)^t)*‖toEuclidean_fromVec alpha‖ := by
  let b := 2*t+8
  let qw := 2*t+2*n+12
  let f := oldPrefix (actualSourceWidth n qw b b (b-1)) n
  let gs := ShiftedSchurSearchPrep.steps (N := 2^n) (n := Nat.size (2^n))
    (qw := qw) (b := b) (qe := b) (s := b-1)
  let P : Qatlib.Foundations.PureStateMath.QState (Reg (width n t)) → Qatlib.Foundations.PureStateMath.QState (Reg (width n t)) :=
    Run (I := Reg (width n t)) 1 (reflectionCompile
      (ShiftedSchurSignedPrep.phaseSteps n qw b b (b-1)))
  let x := ShiftedSchurCoherentMagnitude.inputState n t alpha
  let y := Run (I := Reg (oldWidth n t)) 1 (reflectionCompile gs) x
  let y' := coefficientState n t alpha (idealCoeffs n)
  have ht := wire_context_program (oldWidth n t) (width n t) f (fun _ => false) gs
    (ShiftedSchurSearchPrep.resources (2^n) (2^n).size qw b b (b-1)).1 x
  have hr : Run (I := Reg (width n t)) 1 (reflectionCompile
      (ShiftedSchurSignedPrep.steps n qw b b (b-1))) (inputState n t alpha)=
      P (extendState n t y) := by
    rw [ShiftedSchurSignedPrep.steps,reflectionCompile_append,run_append]
    exact congrArg P ht
  have hi : P (extendState n t y')=idealState n t alpha := ideal_phase_run n t alpha
  have heq : P (extendState n t y)-idealState n t alpha=
      P (extendState n t (y-y')) := by
    rw [← hi]
    exact ((congrArg P (wc_sub f (fun _ => false) y y')).trans
      (run_sub 1 _ _ _)).symm
  have hn := phase_norm n t (extendState n t (y-y'))
  have he := extendState_norm n t (y-y')
  have hm := ShiftedSchurCoherentMagnitude.coherent_magnitude_error n t alpha
  have hfirst := congrArg (fun psi => ‖toEuclidean_fromVec (psi-idealState n t alpha)‖) hr
  exact hfirst.trans_le ((congrArg (fun psi => ‖toEuclidean_fromVec psi‖) heq).trans_le
    (hn.trans_le (he.trans_le hm)))

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurCoherentSignedPrep
