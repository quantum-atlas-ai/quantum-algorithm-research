import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurPreparedMagnitude
import Qatlib.Concepts.WalkFind.SearchAlgorithm.FiniteBasisPadding
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
import Mathlib.Tactic.FinCases
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.BlockEncoding.EncodingCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.WalkFind.SearchAlgorithm
open Qatlib.Concepts.CopyEvolution.Discriminate

namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurCoherentMagnitude
open Qatlib Matrix
open ShiftedSchurSearchPrep ShiftedSchurBracketStep
open scoped BigOperators
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurWeightSearch.program ShiftedSchurWeightPair.program
  ShiftedSchurBracketStep.program q1CosWordProgram booleanSignedExprProgram
  ShiftedSchurWeightSearch.result Run reflectionCompile
  ShiftedSchurSearchPrep.steps ShiftedSchurSearchPrep.searchSteps
  ShiftedSchurSearchPrep.prepSteps

theorem nodal_input_injective (N : ℕ) : Function.Injective
    (fun z : Fin N × Fin N × Fin 2 => q1NodalGreenInput N z.1 z.2.1 (0,z.2.2)) := by
  intro a a' h
  rcases a with ⟨k,l,e⟩
  rcases a' with ⟨k',l',e'⟩
  change q1NodalGreenInput N k l (0,e)=q1NodalGreenInput N k' l' (0,e') at h
  have hkw : booleanWordEncode N.size k.val=booleanWordEncode N.size k'.val := by
    funext i
    have hi := congrFun h ⟨i.val,by
      have := i.isLt
      dsimp only [q1NodalGreenInputWidth]
      omega⟩
    simpa only [q1NodalGreenInput,dif_pos i.isLt] using hi
  have hlw : booleanWordEncode N.size l.val=booleanWordEncode N.size l'.val := by
    funext i
    have h0 : ¬N.size+i.val<N.size := by omega
    have h1 : N.size+i.val<2*N.size := by have := i.isLt; omega
    have hi := congrFun h ⟨N.size+i.val,by
      have := i.isLt
      dsimp only [q1NodalGreenInputWidth]
      omega⟩
    simpa only [q1NodalGreenInput,dif_neg h0,dif_pos h1,Nat.add_sub_cancel_left] using hi
  have hkval := congrArg (booleanWordLSBValue N.size) hkw
  rw [boolean_word_encode_exact N.size k.val (Nat.size_le_size (Nat.le_of_lt k.isLt)),
    boolean_word_encode_exact N.size k'.val (Nat.size_le_size (Nat.le_of_lt k'.isLt))] at hkval
  have hk : k=k' := Fin.ext hkval
  have hlval := congrArg (booleanWordLSBValue N.size) hlw
  rw [boolean_word_encode_exact N.size l.val (Nat.size_le_size (Nat.le_of_lt l.isLt)),
    boolean_word_encode_exact N.size l'.val (Nat.size_le_size (Nat.le_of_lt l'.isLt))] at hlval
  have hl : l=l' := Fin.ext hlval
  have h0 : ¬2*N.size+1<N.size := by omega
  have h1 : ¬2*N.size+1<2*N.size := by omega
  have h2 : ¬2*N.size+1=2*N.size := by omega
  have hb := congrFun h ⟨2*N.size+1,by dsimp only [q1NodalGreenInputWidth]; omega⟩
  have hebit : decide (e=1)=decide (e'=1) := by
    simpa only [q1NodalGreenInput,dif_neg h0,dif_neg h1,if_neg h2] using hb
  have he : e=e' := by fin_cases e <;> fin_cases e' <;> simp_all
  exact Prod.ext hk (Prod.ext hl he)

def sourceBits (N n qw b qe s : ℕ)
    (z : Reg (width (q1NodalGreenInputWidth n)
      (ShiftedSchurWeightSearch.program N n qw b qe s).nodes
      (ShiftedSchurWeightPair.width qw) b)) : Reg (q1NodalGreenInputWidth n) :=
  fun j => z (searchWires (q1NodalGreenInputWidth n)
    (ShiftedSchurWeightSearch.program N n qw b qe s).nodes
    (ShiftedSchurWeightPair.width qw) b ⟨j.val,by
      have := j.isLt
      unfold sourceWidth
      omega⟩)

@[simp] theorem sourceBits_fullInput (N n qw b qe s : ℕ)
    (x : Reg (q1NodalGreenInputWidth n))
    (y : Reg (inputWidth (ShiftedSchurWeightPair.width qw) b)) (lo hi : Bool) :
    sourceBits N n qw b qe s (fullInput N n qw b qe s x y lo hi)=x := by
  funext j
  rw [sourceBits,fullInput,frame_source]
  simp only [booleanDAGInput,dif_pos j.isLt]

noncomputable def rowAddress (N n qw b qe s : ℕ)
    (a : Reg (q1NodalGreenInputWidth n) × Fin 3) :
    Reg (width (q1NodalGreenInputWidth n)
      (ShiftedSchurWeightSearch.program N n qw b qe s).nodes
      (ShiftedSchurWeightPair.width qw) b) :=
  fullInput N n qw b qe s a.1 (fun _ => false) (decide (a.2=1)) (decide (a.2=2))

theorem rowAddress_injective (N n qw b qe s : ℕ) :
    Function.Injective (rowAddress N n qw b qe s) := by
  intro a a' h
  rcases a with ⟨x,r⟩
  rcases a' with ⟨x',r'⟩
  have hx := congrArg (sourceBits N n qw b qe s) h
  simp only [rowAddress,sourceBits_fullInput] at hx
  let I := q1NodalGreenInputWidth n
  let C := (ShiftedSchurWeightSearch.program N n qw b qe s).nodes
  let w := ShiftedSchurWeightPair.width qw
  have hl := congrFun h (lowWire I C w b)
  have hh := congrFun h (highWire I C w b)
  have hlow : decide (r=1)=decide (r'=1) := by
    simpa only [I,C,w,rowAddress,fullInput,frame_low] using hl
  have hhigh : decide (r=2)=decide (r'=2) := by
    simpa only [I,C,w,rowAddress,fullInput,frame_high] using hh
  have hr : r=r' := by fin_cases r <;> fin_cases r' <;> simp_all
  exact Prod.ext hx hr

abbrev ValidLabel (n : ℕ) :=
  {a : Fin (2^n) × Fin (2^n) × Fin 2 // q1AliasIndex (2^n) a.2.2 a.2.1 ≠ 0}

def labelInput (n : ℕ) (a : ValidLabel n) : Reg (q1NodalGreenInputWidth (2^n).size) :=
  q1NodalGreenInput (2^n) a.val.1 a.val.2.1 (0,a.val.2.2)

theorem labelInput_injective (n : ℕ) : Function.Injective (labelInput n) := by
  intro a a' h
  apply Subtype.ext
  exact nodal_input_injective (2^n) h

abbrev frameWidth (n qw b qe s : ℕ) : ℕ :=
  width (q1NodalGreenInputWidth (2^n).size)
    (ShiftedSchurWeightSearch.program (2^n) (2^n).size qw b qe s).nodes
    (ShiftedSchurWeightPair.width qw) b

noncomputable def labelAddress (n qw b qe s : ℕ) (a : ValidLabel n × Fin 3) :
    Reg (frameWidth n qw b qe s) :=
  rowAddress (2^n) (2^n).size qw b qe s (labelInput n a.1,a.2)

theorem labelAddress_injective (n qw b qe s : ℕ) :
    Function.Injective (labelAddress n qw b qe s) := by
  intro a a' h
  dsimp only [labelAddress] at h
  have hp := rowAddress_injective (2^n) (2^n).size qw b qe s h
  have hx : labelInput n a.1=labelInput n a'.1 :=
    congrArg (fun z : Reg (q1NodalGreenInputWidth (2^n).size) × Fin 3 => z.1) hp
  have hr : a.2=a'.2 :=
    congrArg (fun z : Reg (q1NodalGreenInputWidth (2^n).size) × Fin 3 => z.2) hp
  exact Prod.ext (labelInput_injective n hx) hr

noncomputable def rowCoeffs (u v : ℝ) : Fin 3 → ℂ :=
  ![(u:ℂ)/(Real.sqrt 2:ℂ),(u:ℂ)/(Real.sqrt 2:ℂ),(v:ℂ)]

noncomputable def actualCoeffs (n t : ℕ) (a : ValidLabel n) : Fin 3 → ℂ :=
  let b := 2*t+8
  let theta := ShiftedSchurPhysicalColumnError.returnedAngle n (2*t+2*n+12)
    b b (b-1) a.val.1 a.val.2.1 a.val.2.2
  rowCoeffs (Real.cos theta) (Real.sin theta)

noncomputable def idealCoeffs (n : ℕ) (a : ValidLabel n) : Fin 3 → ℂ :=
  let p := ShiftedSchurPhysicalColumnError.physicalProbability n a.val.1 a.val.2.1 a.val.2.2
  rowCoeffs (Real.sqrt p) (Real.sqrt (1-p))

noncomputable def inputAddress (n t : ℕ) (a : ValidLabel n) :
    Reg (frameWidth n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1)) :=
  labelAddress n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1) (a,0)

noncomputable def inputState (n t : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState (ValidLabel n)) :
    Qatlib.Foundations.PureStateMath.QState (Reg (frameWidth n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1))) :=
  finiteBasisPadState (inputAddress n t) alpha

noncomputable def coefficientState (n t : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState (ValidLabel n))
    (f : ValidLabel n → Fin 3 → ℂ) :
    Qatlib.Foundations.PureStateMath.QState (Reg (frameWidth n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1))) :=
  finiteBasisPadState (labelAddress n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1))
    (fun z => alpha z.1*f z.1 z.2)

private theorem pad_state_expansion {I : Type} [Fintype I] [DecidableEq I] {b : ℕ}
    (e : I → Reg b) (v : Qatlib.Foundations.PureStateMath.QState I) :
    finiteBasisPadState e v = ∑ i, v i • Qatlib.Foundations.PureStateMath.Ket (e i) := by
  calc
    _ = finiteBasisPadState e (∑ i, v i • Qatlib.Foundations.PureStateMath.Ket i) :=
      congrArg (finiteBasisPadState e) (state_ket_expansion v)
    _ = _ := by
      rw [finiteBasisPadState_sum]
      simp only [finiteBasisPadState_smul,finiteBasisPadState_ket]

private theorem coefficientState_rowCoeffs (n t : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState (ValidLabel n))
    (u v : ValidLabel n → ℝ) :
    coefficientState n t alpha (fun a => rowCoeffs (u a) (v a)) =
      ∑ a, alpha a • ShiftedSchurPreparedMagnitude.column (2^n) (2^n).size (2*t+2*n+12)
        (2*t+8) (2*t+8) ((2*t+8)-1) (labelInput n a) (u a) (v a) := by
  unfold coefficientState
  rw [pad_state_expansion,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fin.sum_univ_three]
  let z (lo hi : Bool) := fullInput (2^n) (2^n).size (2*t+2*n+12)
    (2*t+8) (2*t+8) ((2*t+8)-1) (labelInput n a) (fun _ => false) lo hi
  let c : ℂ := (u a:ℂ)/(Real.sqrt 2:ℂ)
  let d : ℂ := (v a:ℂ)
  change (alpha a*c) • Qatlib.Foundations.PureStateMath.Ket (z false false)+(alpha a*c) • Qatlib.Foundations.PureStateMath.Ket (z true false)+
    (alpha a*d) • Qatlib.Foundations.PureStateMath.Ket (z false true) =
      alpha a • (c • Qatlib.Foundations.PureStateMath.Ket (z false false)+c • Qatlib.Foundations.PureStateMath.Ket (z true false)+d • Qatlib.Foundations.PureStateMath.Ket (z false true))
  simp only [_root_.smul_add,_root_.smul_smul]

private theorem run_pad_state_expansion {I : Type} [Fintype I] [DecidableEq I] {b : ℕ}
    (gs : List (ReflectionGate b)) (e : I → Reg b) (alpha : Qatlib.Foundations.PureStateMath.QState I) :
    Run (I := Reg b) 1 (reflectionCompile (n := b) gs) (finiteBasisPadState e alpha) =
      ∑ a, alpha a • Run (I := Reg b) 1 (reflectionCompile (n := b) gs) (Qatlib.Foundations.PureStateMath.Ket (e a)) := by
  rw [pad_state_expansion,run_reflectionCompile_sum]
  simp only [run_reflectionCompile_smul]

/-- The SAME fixed native word on every coherent valid-frequency input.
The basis padding is the explicit physical input/output frame, not a free
state-preparation program or an assumed coherent comparison oracle. -/
theorem coherent_run (n t : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState (ValidLabel n)) :
    let W := frameWidth n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1)
    Run (I := Reg W) 1 (reflectionCompile (n := W)
      (steps (2^n) (2^n).size (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1)))
      (inputState n t alpha) =
      coefficientState n t alpha (actualCoeffs n t) := by
  let b := 2*t+8
  let qw := 2*t+2*n+12
  let theta (a : ValidLabel n) := ShiftedSchurPhysicalColumnError.returnedAngle
    n qw b b (b-1) a.val.1 a.val.2.1 a.val.2.2
  have hc := coefficientState_rowCoeffs n t alpha
    (fun a => Real.cos (theta a)) (fun a => Real.sin (theta a))
  change coefficientState n t alpha (actualCoeffs n t) =
    ∑ a, alpha a • ShiftedSchurPreparedMagnitude.column (2^n) (2^n).size qw b b (b-1)
      (labelInput n a) (Real.cos (theta a)) (Real.sin (theta a)) at hc
  let W := frameWidth n qw b b (b-1)
  let gs : List (ReflectionGate W) := steps (2^n) (2^n).size qw b b (b-1)
  let U : Qatlib.Foundations.PureStateMath.QState (Reg W) → Qatlib.Foundations.PureStateMath.QState (Reg W) :=
    Run (I := Reg W) 1 (reflectionCompile (n := W) gs)
  have hcol (a : ValidLabel n) : U (Qatlib.Foundations.PureStateMath.Ket (inputAddress n t a)) =
      ShiftedSchurPreparedMagnitude.column (2^n) (2^n).size qw b b (b-1)
        (labelInput n a) (Real.cos (theta a)) (Real.sin (theta a)) := by
    dsimp only [U,gs,W,inputAddress,labelAddress,rowAddress,theta,
      ShiftedSchurPhysicalColumnError.returnedAngle,decodedBracket,
      ShiftedSchurPreparedMagnitude.column,labelInput]
    exact ShiftedSchurSearchPrep.clean_run (2^n) (2^n).size qw b b (b-1) (labelInput n a)
  have hpad := run_pad_state_expansion (I := ValidLabel n) (b := W)
    gs (inputAddress n t) alpha
  have hsum : (∑ a : ValidLabel n, alpha a • U (Qatlib.Foundations.PureStateMath.Ket (inputAddress n t a))) =
      ∑ a : ValidLabel n, alpha a • ShiftedSchurPreparedMagnitude.column
        (2^n) (2^n).size qw b b (b-1) (labelInput n a)
        (Real.cos (theta a)) (Real.sin (theta a)) := by
    apply Finset.sum_congr rfl
    intro a _
    exact congrArg (fun psi => alpha a • psi) (hcol a)
  change U (finiteBasisPadState (inputAddress n t) alpha) =
    coefficientState n t alpha (actualCoeffs n t)
  exact hpad.trans (hsum.trans hc.symm)

private theorem row_coeffs_diff_sq (u v u' v' : ℝ) :
    (∑ r : Fin 3, ‖rowCoeffs u v r-rowCoeffs u' v' r‖^2) =
      (u-u')^2+(v-v')^2 := by
  have hdiv (a b : ℝ) :
      ‖(a:ℂ)/(Real.sqrt 2:ℂ)-(b:ℂ)/(Real.sqrt 2:ℂ)‖^2 = (a-b)^2/2 := by
    rw [← sub_div,← Complex.ofReal_sub,norm_div,Complex.norm_real,
      Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,div_pow,sq_abs,sq_abs,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hreal (a b : ℝ) : ‖(a:ℂ)-(b:ℂ)‖^2=(a-b)^2 := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [Fin.sum_univ_three]
  change ‖(u:ℂ)/(Real.sqrt 2:ℂ)-(u':ℂ)/(Real.sqrt 2:ℂ)‖^2+
      ‖(u:ℂ)/(Real.sqrt 2:ℂ)-(u':ℂ)/(Real.sqrt 2:ℂ)‖^2+
      ‖(v:ℂ)-(v':ℂ)‖^2=(u-u')^2+(v-v')^2
  rw [hdiv,hreal]
  ring

/-- Uniform clean-code error before padding; orthogonality, rather than a
triangle inequality over labels, avoids a dimension factor. -/
theorem coefficient_error_norm (n t : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState (ValidLabel n)) :
    ‖toEuclidean_fromVec (fun z : ValidLabel n × Fin 3 =>
      alpha z.1*(actualCoeffs n t z.1 z.2-idealCoeffs n z.1 z.2))‖ ≤
      (Real.sqrt 1487/128/(2:ℝ)^t)*‖toEuclidean_fromVec alpha‖ := by
  classical
  let eps : ℝ := Real.sqrt 1487/128/(2:ℝ)^t
  have heps : 0 ≤ eps := by dsimp only [eps]; positivity
  have hconst : eps^2=(1487/16384:ℝ)/(2:ℝ)^(2*t) := by
    dsimp only [eps]
    rw [div_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1487)]
    rw [show 2*t=t*2 by omega,pow_mul]
    norm_num
  have hrow (a : ValidLabel n) :
      (∑ r : Fin 3, ‖actualCoeffs n t a r-idealCoeffs n a r‖^2) ≤ eps^2 := by
    have h := ShiftedSchurPhysicalColumnError.actual_scalar_column_error n t
      a.val.1 a.val.2.1 a.val.2.2 a.property
    dsimp only [actualCoeffs,idealCoeffs]
    rw [row_coeffs_diff_sq,hconst]
    exact h.le
  let gamma (z : ValidLabel n × Fin 3) :=
    alpha z.1*(actualCoeffs n t z.1 z.2-idealCoeffs n z.1 z.2)
  have hsq : ‖toEuclidean_fromVec gamma‖^2 ≤
      (eps*‖toEuclidean_fromVec alpha‖)^2 := by
    calc
      _ = ∑ a : ValidLabel n, ∑ r : Fin 3,
          ‖alpha a‖^2*‖actualCoeffs n t a r-idealCoeffs n a r‖^2 := by
        rw [norm_toEuclidean_fromVec_sq,Fintype.sum_prod_type]
        simp only [gamma,norm_mul,mul_pow]
      _ = ∑ a : ValidLabel n, ‖alpha a‖^2*
          (∑ r : Fin 3, ‖actualCoeffs n t a r-idealCoeffs n a r‖^2) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
      _ ≤ ∑ a : ValidLabel n, ‖alpha a‖^2*eps^2 := by
        apply Finset.sum_le_sum
        intro a _
        exact mul_le_mul_of_nonneg_left (hrow a) (sq_nonneg _)
      _ = eps^2*(∑ a : ValidLabel n, ‖alpha a‖^2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by rw [mul_pow,norm_toEuclidean_fromVec_sq]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg heps (norm_nonneg _))).mp hsq

theorem inputAddress_injective (n t : ℕ) : Function.Injective (inputAddress n t) := by
  intro a a' h
  have hp := labelAddress_injective n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1) h
  exact congrArg (fun z : ValidLabel n × Fin 3 => z.1) hp

theorem inputState_norm (n t : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState (ValidLabel n)) :
    ‖toEuclidean_fromVec (inputState n t alpha)‖ = ‖toEuclidean_fromVec alpha‖ := by
  exact isometry_mulVec_norm
    (finiteBasisPadding_isometry (inputAddress n t) (inputAddress_injective n t)) alpha

/-- Coherent error for the actual fixed source/PREP/source word on its clean
valid input code. This does not assert an error bound on arbitrary dirty work. -/
theorem coherent_magnitude_error (n t : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState (ValidLabel n)) :
    let W := frameWidth n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1)
    ‖toEuclidean_fromVec
      (Run (I := Reg W) 1 (reflectionCompile (n := W)
        (steps (2^n) (2^n).size (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1)))
        (inputState n t alpha)-coefficientState n t alpha (idealCoeffs n))‖ ≤
      (Real.sqrt 1487/128/(2:ℝ)^t)*‖toEuclidean_fromVec alpha‖ := by
  classical
  let e := labelAddress n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1)
  let gamma (z : ValidLabel n × Fin 3) :=
    alpha z.1*(actualCoeffs n t z.1 z.2-idealCoeffs n z.1 z.2)
  have hd : coefficientState n t alpha (actualCoeffs n t)-
      coefficientState n t alpha (idealCoeffs n) = finiteBasisPadState e gamma := by
    unfold coefficientState finiteBasisPadState
    rw [← Matrix.mulVec_sub]
    congr 1
    funext z
    exact (mul_sub _ _ _).symm
  have hn : ‖toEuclidean_fromVec (finiteBasisPadState e gamma)‖ =
      ‖toEuclidean_fromVec gamma‖ :=
    isometry_mulVec_norm (finiteBasisPadding_isometry e
      (labelAddress_injective n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1))) gamma
  have heq := congrArg (fun psi =>
    ‖toEuclidean_fromVec (psi-coefficientState n t alpha (idealCoeffs n))‖)
    (coherent_run n t alpha)
  exact heq.trans_le ((congrArg (fun psi => ‖toEuclidean_fromVec psi‖) hd).trans_le
    (hn.trans_le (coefficient_error_norm n t alpha)))

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurCoherentMagnitude
