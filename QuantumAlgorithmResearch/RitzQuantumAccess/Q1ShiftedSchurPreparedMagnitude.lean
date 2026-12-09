import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurPhysicalColumnError
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurSearchPrepClean
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurSearchPrepResources
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Mathlib.Tactic.Abel
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate

namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurPreparedMagnitude
open ShiftedSchurSearchPrep ShiftedSchurPhysicalColumnError
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurWeightSearch.program ShiftedSchurWeightPair.program
  ShiftedSchurBracketStep.program q1CosWordProgram booleanSignedExprProgram

private theorem three_ket_norm_sq {I : Type*} [Fintype I] [DecidableEq I]
    (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b c : ℂ) :
    ‖toEuclidean_fromVec (a • Qatlib.Foundations.PureStateMath.Ket i+b • Qatlib.Foundations.PureStateMath.Ket j+c • Qatlib.Foundations.PureStateMath.Ket k)‖^2 =
      ‖a‖^2+‖b‖^2+‖c‖^2 := by
  have hn (z : I) : ‖toEuclidean_fromVec (Qatlib.Foundations.PureStateMath.Ket z)‖=1 :=
    (normalized_iff_norm_toEuclidean_fromVec _).mp (normalized_ket z)
  change ‖a • toEuclidean_fromVec (Qatlib.Foundations.PureStateMath.Ket i)+b • toEuclidean_fromVec (Qatlib.Foundations.PureStateMath.Ket j)+
    c • toEuclidean_fromVec (Qatlib.Foundations.PureStateMath.Ket k)‖^2 = _
  rw [_root_.norm_add_sq (𝕜 := ℂ),_root_.norm_add_sq (𝕜 := ℂ)]
  simp [_root_.inner_add_left,_root_.inner_smul_left,_root_.inner_smul_right,
    inner_euclidean_fromVec,inner_ket_ket,hij,hik,hjk,norm_smul,hn]

private theorem real_div_sqrt_two_norm (a : ℝ) :
    ‖(a:ℂ)/(Real.sqrt 2:ℂ)‖^2=a^2/2 := by
  simp only [norm_div,Complex.norm_real,Real.norm_eq_abs,div_pow,sq_abs,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private theorem magnitude_norm_sq {I : Type*} [Fintype I] [DecidableEq I]
    (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b : ℝ) :
    ‖toEuclidean_fromVec
      (((a:ℂ)/(Real.sqrt 2:ℂ)) • Qatlib.Foundations.PureStateMath.Ket i+
        ((a:ℂ)/(Real.sqrt 2:ℂ)) • Qatlib.Foundations.PureStateMath.Ket j+(b:ℂ) • Qatlib.Foundations.PureStateMath.Ket k)‖^2 = a^2+b^2 := by
  rw [three_ket_norm_sq i j k hij hik hjk]
  simp only [real_div_sqrt_two_norm,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

/-- Three fresh row labels with the original source and all work bits clean. -/
noncomputable def column (N n qw b qe s : ℕ) (x : Reg (q1NodalGreenInputWidth n))
    (u v : ℝ) : Qatlib.Foundations.PureStateMath.QState (Reg (width (q1NodalGreenInputWidth n)
      (ShiftedSchurWeightSearch.program N n qw b qe s).nodes
      (ShiftedSchurWeightPair.width qw) b)) :=
  ((u:ℂ)/(Real.sqrt 2:ℂ)) • Qatlib.Foundations.PureStateMath.Ket (fullInput N n qw b qe s x (fun _ => false) false false)+
  ((u:ℂ)/(Real.sqrt 2:ℂ)) • Qatlib.Foundations.PureStateMath.Ket (fullInput N n qw b qe s x (fun _ => false) true false)+
  (v:ℂ) • Qatlib.Foundations.PureStateMath.Ket (fullInput N n qw b qe s x (fun _ => false) false true)

theorem column_diff_norm_sq (N n qw b qe s : ℕ) (x : Reg (q1NodalGreenInputWidth n))
    (u v u' v' : ℝ) :
    ‖toEuclidean_fromVec (column N n qw b qe s x u v-column N n qw b qe s x u' v')‖^2 =
      (u-u')^2+(v-v')^2 := by
  let p := ShiftedSchurWeightSearch.program N n qw b qe s
  let I := q1NodalGreenInputWidth n
  let w := ShiftedSchurWeightPair.width qw
  let z (lo hi : Bool) := fullInput N n qw b qe s x (fun _ => false) lo hi
  have hlow (lo hi : Bool) : z lo hi (lowWire I p.nodes w b)=lo := frame_low _ _ _ _ _ lo hi
  have hhigh (lo hi : Bool) : z lo hi (highWire I p.nodes w b)=hi := frame_high _ _ _ _ _ lo hi
  have h01 : z false false ≠ z true false := by
    intro h
    have hh := congrFun h (lowWire I p.nodes w b)
    simp only [hlow] at hh
    cases hh
  have h02 : z false false ≠ z false true := by
    intro h
    have hh := congrFun h (highWire I p.nodes w b)
    simp only [hhigh] at hh
    cases hh
  have h12 : z true false ≠ z false true := by
    intro h
    have hh := congrFun h (lowWire I p.nodes w b)
    simp only [hlow] at hh
    cases hh
  have he : column N n qw b qe s x u v-column N n qw b qe s x u' v' =
      (((u-u':ℝ):ℂ)/(Real.sqrt 2:ℂ)) • Qatlib.Foundations.PureStateMath.Ket (z false false)+
      (((u-u':ℝ):ℂ)/(Real.sqrt 2:ℂ)) • Qatlib.Foundations.PureStateMath.Ket (z true false)+
      ((v-v':ℝ):ℂ) • Qatlib.Foundations.PureStateMath.Ket (z false true) := by
    simp only [column,Complex.ofReal_sub,sub_div,sub_smul]
    abel
  rw [he]
  exact magnitude_norm_sq _ _ _ h01 h02 h12 (u-u') (v-v')

/-- Same paid native source/PREP/source word, ORIGINAL frequency input and
physical square-stage probability, with all graph and output work bits clean.
This is a clean-input magnitude-column L2 bound, before row phases/material
lookup, and does not assert an arbitrary dirty-work operator bound. -/
theorem clean_magnitude_error (n t : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l ≠ 0) :
    let b := 2*t+8
    let qw := 2*t+2*n+12
    let x := q1NodalGreenInput (2^n) k l (0,e)
    let p := physicalProbability n k l e
    ‖toEuclidean_fromVec
      (Run 1 (reflectionCompile (steps (2^n) (2^n).size qw b b (b-1)))
        (Qatlib.Foundations.PureStateMath.Ket (fullInput (2^n) (2^n).size qw b b (b-1) x (fun _ => false) false false))-
       column (2^n) (2^n).size qw b b (b-1) x (Real.sqrt p) (Real.sqrt (1-p)))‖ <
      (Real.sqrt 1487/128)/(2:ℝ)^t := by
  let b := 2*t+8
  let qw := 2*t+2*n+12
  let x := q1NodalGreenInput (2^n) k l (0,e)
  let p := physicalProbability n k l e
  let theta := returnedAngle n qw b b (b-1) k l e
  let actual := Run 1 (reflectionCompile (steps (2^n) (2^n).size qw b b (b-1)))
    (Qatlib.Foundations.PureStateMath.Ket (fullInput (2^n) (2^n).size qw b b (b-1) x (fun _ => false) false false))
  let ideal := column (2^n) (2^n).size qw b b (b-1) x (Real.sqrt p) (Real.sqrt (1-p))
  have hrun : actual = column (2^n) (2^n).size qw b b (b-1) x
      (Real.cos theta) (Real.sin theta) := by
    exact ShiftedSchurSearchPrep.clean_run (2^n) (2^n).size qw b b (b-1) x
  have hsq : ‖toEuclidean_fromVec (actual-ideal)‖^2 <
      (1487/16384:ℝ)/(2:ℝ)^(2*t) := by
    have ht := congrArg (fun z => ‖toEuclidean_fromVec (z-ideal)‖^2) hrun
    have hn := column_diff_norm_sq (2^n) (2^n).size qw b b (b-1) x
      (Real.cos theta) (Real.sin theta) (Real.sqrt p) (Real.sqrt (1-p))
    exact (ht.trans hn).trans_lt (actual_scalar_column_error n t k l e hne)
  have hconst : ((Real.sqrt 1487/128)/(2:ℝ)^t)^2 =
      (1487/16384:ℝ)/(2:ℝ)^(2*t) := by
    rw [div_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1487),
      show 2*t=t*2 by omega,pow_mul]
    norm_num
  have hpos : 0 < (Real.sqrt 1487/128)/(2:ℝ)^t := by positivity
  exact (sq_lt_sq₀ (norm_nonneg _) hpos.le).mp (hsq.trans_eq hconst.symm)

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurPreparedMagnitude
