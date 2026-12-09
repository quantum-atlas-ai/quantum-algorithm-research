import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurWeightData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalGreenEntry
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicFrequencies
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerAngle
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSplice
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Actual native weight-word readback and periodic-cosine error.
The narrow literal prefix API reuses the original cosine producer proofs;
the producer is not supplied cosine values.
Fixed S convention: sqrt(s1) is nonnegative. Delta is a sideband for K and
other nonsquared scalars; it is NOT an extra sign on S's difference phase.
No full V circuit or phase/preparation/energy-mask certificate is claimed. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] q1CosWordProgram q1NodalGreenPrefix0 q1NodalGreenCosPrefix
  q1NodalGreenZeroPrefix q1NodalGreenEntryPrefix q1ShiftedSchurDeltaPrefix
  q1ShiftedSchurWeightPrefix

private theorem ssv_append {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin o) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x ((booleanDAGAppendWord g r h).output j) =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) (h.output j) :=
  Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_dag_splice_value _ _ _ _ _
private theorem ssv_old {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin (M+K)) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x
      (Fin.castLE (by dsimp [booleanDAGAppendWord]; omega) j) = booleanDAGValue g x j :=
  Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_dag_splice_prefix _ _ _ _ _
private def ssvSource (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) : Reg (6*(q+2)) :=
  fun j => booleanDAGValue (q1NodalGreenEntryPrefix N n q).graph x
    (q1NodalGreenEntryExprSource N n q j)

private def ssvWord {M O : ℕ} (P : BooleanDAGWord M O) (x : Reg M) : Reg O :=
  fun j => booleanDAGValue P.graph x (P.output j)

private def ssvDecode {O : ℕ} (v : Reg (O+1)) : ℤ :=
  booleanWordSignedValue O (fun j => v j.castSucc) (v (Fin.last O))

private theorem ssv_delta_word (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    ssvWord (q1ShiftedSchurDeltaPrefix N n q) x =
      booleanSignedExprResult (q+1) (q1ShiftedSchurDeltaExpr q) (ssvSource N n q x) := by
  funext j
  unfold ssvWord q1ShiftedSchurDeltaPrefix
  rw [ssv_append]
  rfl

private theorem ssv_weight_source (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n))
    (j : Fin (6*(q+2))) :
    booleanDAGValue (q1ShiftedSchurDeltaPrefix N n q).graph x
      (q1ShiftedSchurWeightSource N n q j) = ssvSource N n q x j := by
  unfold q1ShiftedSchurWeightSource q1ShiftedSchurDeltaPrefix
  exact ssv_old _ _ _ _ _

private theorem ssv_weight_word (N n q : ℕ) (slot : Fin 2)
    (x : Reg (q1NodalGreenInputWidth n)) :
    ssvWord (q1ShiftedSchurWeightPrefix N n q slot) x =
      booleanSignedExprResult (q+1) (q1ShiftedSchurWeightExpr q slot)
        (ssvSource N n q x) := by
  funext j
  unfold ssvWord q1ShiftedSchurWeightPrefix
  rw [ssv_append]
  have hs : (fun i => booleanDAGValue (q1ShiftedSchurDeltaPrefix N n q).graph x
      (q1ShiftedSchurWeightSource N n q i)) = ssvSource N n q x :=
    funext (ssv_weight_source N n q x)
  rw [hs]
  rfl

/-- The first physical output word copied by the actual combined graph. -/
def q1ShiftedSchurProducedWeight (N n q : ℕ) (slot : Fin 2)
    (x : Reg (q1NodalGreenInputWidth n)) : ℤ :=
  let W := q1ShiftedSchurWeightWidth q slot
  ssvDecode (fun j : Fin (W+1) => q1ShiftedSchurWeightResult N n q slot x
    ⟨j.val,by have := j.isLt; omega⟩)

/-- The second complete signed output word of the same graph. Its sign is
retained for nonsquared beta uses, not applied to S's positive-root row. -/
def q1ShiftedSchurProducedDelta (N n q : ℕ) (slot : Fin 2)
    (x : Reg (q1NodalGreenInputWidth n)) : ℤ :=
  let W := q1ShiftedSchurWeightWidth q slot+1
  ssvDecode (fun j : Fin (q1ShiftedSchurDeltaWidth q+1) =>
    q1ShiftedSchurWeightResult N n q slot x
      ⟨W+j.val,by have := j.isLt; dsimp only [W]; omega⟩)

private theorem ssv_output_weight (N n q : ℕ) (slot : Fin 2)
    (x : Reg (q1NodalGreenInputWidth n)) (j : Fin (q1ShiftedSchurWeightWidth q slot+1)) :
    q1ShiftedSchurWeightResult N n q slot x ⟨j.val,by have := j.isLt; omega⟩ =
      ssvWord (q1ShiftedSchurWeightPrefix N n q slot) x j := by
  unfold q1ShiftedSchurWeightResult q1ShiftedSchurWeightProgram
  dsimp only
  rw [dif_pos j.isLt]
  rfl

private theorem ssv_output_delta (N n q : ℕ) (slot : Fin 2)
    (x : Reg (q1NodalGreenInputWidth n)) (j : Fin (q1ShiftedSchurDeltaWidth q+1)) :
    q1ShiftedSchurWeightResult N n q slot x
      ⟨(q1ShiftedSchurWeightWidth q slot+1)+j.val,by have := j.isLt; omega⟩ =
      ssvWord (q1ShiftedSchurDeltaPrefix N n q) x j := by
  unfold q1ShiftedSchurWeightResult q1ShiftedSchurWeightProgram
  dsimp only
  rw [dif_neg (by omega)]
  simp only [Nat.add_sub_cancel_left]
  unfold q1ShiftedSchurWeightPrefix
  exact ssv_old _ _ _ _ _

/-- Both actual copied output words equal the exact expression evaluations
fed by the actual original cosine/alias graph. No supplied numeric values. -/
private theorem q1_shifted_schur_produced_raw_values (N n q : ℕ) (slot : Fin 2)
    (x : Reg (q1NodalGreenInputWidth n)) :
    let v := booleanSignedExprInputValue (q+1) (ssvSource N n q x)
    q1ShiftedSchurProducedWeight N n q slot x =
      booleanSignedExprEval v (q1ShiftedSchurWeightExpr q slot) ∧
    q1ShiftedSchurProducedDelta N n q slot x =
      booleanSignedExprEval v (q1ShiftedSchurDeltaExpr q) := by
  constructor
  · unfold q1ShiftedSchurProducedWeight
    dsimp only
    rw [funext (ssv_output_weight N n q slot x),ssv_weight_word]
    exact boolean_signed_expr_value _ _ _
  · unfold q1ShiftedSchurProducedDelta
    dsimp only
    rw [funext (ssv_output_delta N n q slot x),ssv_delta_word]
    exact boolean_signed_expr_value _ _ _

/-- Original legal labels produce the original primitive cosine integers,
the actual transverse alias sign, and therefore the exact endpoint/difference
integer weight and signed delta. All are outputs of the same native graph. -/
theorem q1_shifted_schur_produced_literal_values (N : ℕ) [NeZero N]
    (k l : Fin N) (e : Fin 2) (q : ℕ) (slot : Fin 2) :
    let A := q1AngleCosineNumerator N k q q q
    let B := q1AngleCosineNumerator N l q q q
    let R : ℤ := (2:ℤ)^(2*q)
    let X : ℤ := 2*A^2-R
    let Y : ℤ := (2:ℤ)^q*(1-2*(if e=1 then 1 else 0))*B
    let x := q1NodalGreenInput N k l (0,e)
    q1ShiftedSchurProducedWeight N N.size q slot x =
      (if slot=0 then 3*R*(R-Y)*(5*R+Y) else (R+2*Y)^2*(R-X)) ∧
    q1ShiftedSchurProducedDelta N N.size q slot x = R+2*Y := by
  let x := q1NodalGreenInput N k l (0,e)
  let v := booleanSignedExprInputValue (q+1) (ssvSource N N.size q x)
  have hv := q1_nodal_green_literal_source_values N k l e q
  have hv0 : v 0 = q1AngleCosineNumerator N k q q q := hv.1
  have hv1 : v 1 = q1AngleCosineNumerator N l q q q := hv.2.1
  have hv3 : v 3 = if e=1 then 1 else 0 := hv.2.2
  have hraw := q1_shifted_schur_produced_raw_values N N.size q slot x
  constructor
  · rw [hraw.1]
    have h := q1_shifted_schur_weight_expr_value q slot v
    simpa only [hv0,hv1,hv3] using h
  · rw [hraw.2]
    change booleanSignedExprEval v (q1ShiftedSchurDeltaExpr q) = _
    simp only [q1ShiftedSchurDeltaExpr,q1ShiftedSchurFullYExpr,
      booleanSignedExprEval,hv1,hv3]
    ring

private theorem ssv_double_angle_stability (u a eps : ℝ)
    (hu : -1 ≤ u ∧ u ≤ 1) (ha : -1 ≤ a ∧ a ≤ 1)
    (heps : 0 ≤ eps) (herr : |u-a| ≤ eps) :
    -1 ≤ 2*u^2-1 ∧ 2*u^2-1 ≤ 1 ∧
      |(2*u^2-1)-(2*a^2-1)| ≤ 4*eps := by
  have huabs : |u| ≤ 1 := abs_le.mpr hu
  have haabs : |a| ≤ 1 := abs_le.mpr ha
  have hsum : |u+a| ≤ 2 := (abs_add_le u a).trans (by linarith)
  have hsquare : u^2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ 1-u by linarith) (show 0 ≤ 1+u by linarith)]
  refine ⟨by nlinarith [sq_nonneg u],by nlinarith,?_⟩
  calc
    |(2*u^2-1)-(2*a^2-1)| = |2*(u-a)*(u+a)| := congrArg abs (by ring)
    _ = 2 * |u-a| * |u+a| := by rw [abs_mul,abs_mul]; norm_num
    _ ≤ 4*eps := by
      have hp := mul_le_mul herr hsum (abs_nonneg (u+a)) heps
      nlinarith

/-- The actual primitive integer recipe targets the original periodic full
cosines. Longitudinal doubling is proved via the original exact identity;
the transverse sign comes from the literal fine alias, not a phase oracle. -/
theorem q1_shifted_schur_full_cosine_error (N : ℕ) [NeZero N]
    (k l : Fin N) (e : Fin 2) (q : ℕ) :
    let A := q1AngleCosineNumerator N k q q q
    let B := q1AngleCosineNumerator N l q q q
    let d : ℝ := (2:ℝ)^q
    let x : ℝ := (2*(A:ℝ)^2-d^2)/d^2
    let y : ℝ := d*(1-2*(if e=1 then 1 else 0:ℝ))*(B:ℝ)/d^2
    let eps : ℝ := 2/(2:ℝ)^q+1/(2:ℝ)^q+1/(2:ℝ)^(q+2)
    (-1 ≤ x ∧ x ≤ 1) ∧ (-1 ≤ y ∧ y ≤ 1) ∧
      |x-q1PeriodicCos N k| ≤ 4*eps ∧
      |y-q1PeriodicCos (2*N) (q1AliasIndex N e l)| ≤ eps := by
  let d : ℝ := (2:ℝ)^q
  let u : ℝ := (q1AngleCosineNumerator N k q q q:ℝ)/d
  let v : ℝ := (q1AngleCosineNumerator N l q q q:ℝ)/d
  let eps : ℝ := 2/(2:ℝ)^q+1/(2:ℝ)^q+1/(2:ℝ)^(q+2)
  have hd : d ≠ 0 := by dsimp [d]; positivity
  have hu : -1 ≤ u ∧ u ≤ 1 := q1_angle_cosine_bounds N k q q q
  have hv : -1 ≤ v ∧ v ≤ 1 := q1_angle_cosine_bounds N l q q q
  have hk : |u-q1AliasCos N k| ≤ eps := q1_angle_cosine_error N k q q q
  have hl : |v-q1AliasCos N l| ≤ eps := q1_angle_cosine_error N l q q q
  have heps : 0 ≤ eps := by dsimp [eps]; positivity
  have hx := ssv_double_angle_stability u (q1AliasCos N k) eps hu
    (q1_alias_cos_bounds N k) heps hk
  have hxr : (2*(q1AngleCosineNumerator N k q q q:ℝ)^2-d^2)/d^2 = 2*u^2-1 := by
    dsimp [u]
    field_simp [hd]
  have hyr : d*(1-2*(if e=1 then 1 else 0:ℝ))*(q1AngleCosineNumerator N l q q q:ℝ)/d^2 =
      if e=1 then -v else v := by
    fin_cases e <;> norm_num <;> dsimp [v] <;> field_simp [hd]
  change ((-1 ≤ (2*(q1AngleCosineNumerator N k q q q:ℝ)^2-d^2)/d^2 ∧
      (2*(q1AngleCosineNumerator N k q q q:ℝ)^2-d^2)/d^2 ≤ 1) ∧
    (-1 ≤ d*(1-2*(if e=1 then 1 else 0:ℝ))*(q1AngleCosineNumerator N l q q q:ℝ)/d^2 ∧
      d*(1-2*(if e=1 then 1 else 0:ℝ))*(q1AngleCosineNumerator N l q q q:ℝ)/d^2 ≤ 1) ∧
    |(2*(q1AngleCosineNumerator N k q q q:ℝ)^2-d^2)/d^2-q1PeriodicCos N k| ≤ 4*eps ∧
    |d*(1-2*(if e=1 then 1 else 0:ℝ))*(q1AngleCosineNumerator N l q q q:ℝ)/d^2-
      q1PeriodicCos (2*N) (q1AliasIndex N e l)| ≤ eps)
  rw [hxr,hyr,q1_alias_cos_coarse]
  refine ⟨⟨hx.1,hx.2.1⟩,?_,hx.2.2,?_⟩
  · fin_cases e
    · change -1 ≤ v ∧ v ≤ 1
      exact hv
    · change -1 ≤ -v ∧ -v ≤ 1
      constructor <;> linarith [hv.1,hv.2]
  · fin_cases e
    · change |v-q1PeriodicCos (2*N) (q1AliasIndex N 0 l)| ≤ eps
      rw [q1_alias_cos_low]
      exact hl
    · change |-v-q1PeriodicCos (2*N) (q1AliasIndex N 1 l)| ≤ eps
      rw [q1_alias_cos_high]
      rw [show -v-(-q1AliasCos N l) = -(v-q1AliasCos N l) by ring,abs_neg]
      exact hl

/-- Four guard bits beyond the requested full-cosine precision cover the
actual primitive 13/4 error and longitudinal factor-four doubling. -/
theorem q1_shifted_schur_full_cosine_precision_margin (Q : ℕ) :
    4*(2/(2:ℝ)^(Q+4)+1/(2:ℝ)^(Q+4)+1/(2:ℝ)^((Q+4)+2)) ≤
      1/(2:ℝ)^Q := by
  have hid : 4*(2/(2:ℝ)^(Q+4)+1/(2:ℝ)^(Q+4)+1/(2:ℝ)^((Q+4)+2)) =
      (13/16:ℝ)/(2:ℝ)^Q := by
    simp only [pow_add]
    norm_num
    field_simp; ring
  rw [hid]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

end QuantumAlgorithmResearch.RitzQuantumAccess
