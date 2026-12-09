import QuantumAlgorithmResearch.RitzQuantumAccess.Q1BoundedAngleWordData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1AngleWord
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicReduction
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Valid grid angles do not wrap; the common-precision reduction is an actual fixed shift. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] q1BoundedAngleWordProgram q1AngleWordProgram gaussianIntegerPi

private theorem ba_pi_bounds (k : ℕ) :
    0 < ((gaussianIntegerPi k).denominator : ℤ) ∧ 0 < (gaussianIntegerPi k).numerator ∧
      (gaussianIntegerPi k).numerator < 4*((gaussianIntegerPi k).denominator : ℤ) ∧
      2*((gaussianIntegerPi k).denominator : ℤ) < (gaussianIntegerPi k).numerator := by
  have hp := gaussian_integer_pi_correct k
  have hdI : (0:ℤ)<(gaussianIntegerPi k).denominator := by exact_mod_cast hp.1
  have hdQ : (0:ℚ)<(gaussianIntegerPi k).denominator := by exact_mod_cast hp.1
  have hnI : (0:ℤ)<(gaussianIntegerPi k).numerator := by
    by_contra h
    have hnQ : ((gaussianIntegerPi k).numerator : ℚ) ≤ 0 := by exact_mod_cast (le_of_not_gt h)
    have hdiv := div_nonpos_of_nonpos_of_nonneg hnQ hdQ.le
    exact (not_lt_of_ge hdiv) hp.2.2.1
  have huQ : ((gaussianIntegerPi k).numerator : ℚ) < 4*((gaussianIntegerPi k).denominator : ℚ) :=
    (div_lt_iff₀ hdQ).mp hp.2.2.2.1
  have huI : (gaussianIntegerPi k).numerator < 4*((gaussianIntegerPi k).denominator : ℤ) := by exact_mod_cast huQ
  have hdR : (0:ℝ)<(gaussianIntegerPi k).denominator := by exact_mod_cast hp.1
  have he : (1:ℝ)/2^(k+2) ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hlR : (2:ℝ) < ((gaussianIntegerPi k).numerator : ℝ)/(gaussianIntegerPi k).denominator := by
    have hlo := (abs_le.mp (hp.2.2.2.2.trans he)).1
    have hpi := Real.pi_gt_three
    linarith
  have hnR : (2:ℝ)*((gaussianIntegerPi k).denominator : ℝ) < ((gaussianIntegerPi k).numerator : ℝ) :=
    (lt_div_iff₀ hdR).mp hlR
  exact ⟨hdI,hnI,huI,by exact_mod_cast hnR⟩
private theorem ba_scan_range (N : ℕ) [NeZero N] (k : Fin N) (a p : ℕ) :
    0 ≤ (q1AngleScan (gaussianIntegerPi p) N k.val a).quotient ∧
      (q1AngleScan (gaussianIntegerPi p) N k.val a).quotient < 4*(2:ℤ)^a := by
  have hp := ba_pi_bounds p
  have hN : (0:ℤ)<N := by exact_mod_cast NeZero.pos N
  have hD : (0:ℤ)<((gaussianIntegerPi p).denominator : ℤ)*(N:ℤ) := mul_pos hp.1 hN
  have hk0 : (0:ℤ) ≤ k.val := by positivity
  have hkN : (k.val:ℤ)<N := by exact_mod_cast k.isLt
  have h1 := mul_le_mul_of_nonneg_right hp.2.2.1.le hk0
  have h2 := mul_lt_mul_of_pos_left hkN (mul_pos (by norm_num : (0:ℤ)<4) hp.1)
  have hA : (2:ℤ)^a*((gaussianIntegerPi p).numerator*(k.val:ℤ)) <
      (4*(2:ℤ)^a)*(((gaussianIntegerPi p).denominator : ℤ)*(N:ℤ)) := by
    calc
      (2:ℤ)^a*((gaussianIntegerPi p).numerator*(k.val:ℤ)) <
          (2:ℤ)^a*((4*((gaussianIntegerPi p).denominator : ℤ))*(N:ℤ)) :=
        mul_lt_mul_of_pos_left (h1.trans_lt h2) (by positivity)
      _ = _ := by ring
  have hA0 : (0:ℤ) ≤ (2:ℤ)^a*((gaussianIntegerPi p).numerator*(k.val:ℤ)) :=
    mul_nonneg (by positivity) (mul_nonneg hp.2.1.le hk0)
  rw [(q1_angle_scan_value _ _ _ _).2.2,Int.natCast_natAbs,abs_of_pos hD]
  exact ⟨Int.ediv_nonneg hA0 hD.le,(Int.ediv_lt_iff_lt_mul hD).mpr hA⟩
private theorem ba_reduce (a b : ℕ) (y : ℤ) (hy0 : 0≤y) (hy4 : y<4*(2:ℤ)^a) :
    gaussianReducedAngle a y b=(2:ℤ)^(b+3)*y/(2:ℤ)^a := by
  let pi := gaussianIntegerPi (b+y.natAbs.size+2)
  have hp := ba_pi_bounds (b+y.natAbs.size+2)
  have h0 : (0:ℤ) ≤ y*(pi.denominator : ℤ) := mul_nonneg hy0 hp.1.le
  have h1 : y*(pi.denominator : ℤ) < (4*(2:ℤ)^a)*(pi.denominator : ℤ) :=
    mul_lt_mul_of_pos_right hy4 hp.1
  have h2 : (4*(2:ℤ)^a)*(pi.denominator : ℤ) < (2:ℤ)^(a+1)*pi.numerator := by
    calc
      (4*(2:ℤ)^a)*(pi.denominator : ℤ) = (2*(2:ℤ)^a)*(2*(pi.denominator : ℤ)) := by ring
      _ < (2*(2:ℤ)^a)*pi.numerator := mul_lt_mul_of_pos_left hp.2.2.2 (by positivity)
      _ = _ := by rw [pow_succ]; ring
  have hr : (y*(pi.denominator : ℤ)) % ((2:ℤ)^(a+1)*pi.numerator)=y*(pi.denominator : ℤ) :=
    Int.emod_eq_of_lt h0 (h1.trans h2)
  unfold gaussianReducedAngle gaussianPhaseReduction
  change (2:ℤ)^(b+3)*((y*(pi.denominator : ℤ)) % ((2:ℤ)^(a+1)*pi.numerator)) /
    (((2^a*pi.denominator : ℕ):ℤ)) = _
  rw [hr]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  simpa only [mul_assoc] using Int.mul_ediv_mul_of_pos_left ((2:ℤ)^(b+3)*y) ((2:ℤ)^a) hp.1

theorem q1_angle_reduction_nowrap (N : ℕ) [NeZero N] (k : Fin N) (a p b : ℕ) :
    gaussianReducedAngle a (q1AngleScan (gaussianIntegerPi p) N k.val a).quotient b =
      (2:ℤ)^(b+3)*(q1AngleScan (gaussianIntegerPi p) N k.val a).quotient/(2:ℤ)^a := by
  have h := ba_scan_range N k a p
  exact ba_reduce a b _ h.1 h.2

private theorem ba_shift_map {α : Type*} (w q : ℕ) (z : α) (a : Fin (w+1) → α)
    (f : α → Bool) (hz : f z=false) :
    (fun j => f (booleanSignedWordShift w q z a j))=booleanSignedWordShift w q false (fun j => f (a j)) := by
  funext j
  dsimp only [booleanSignedWordShift]
  split_ifs <;> first | rfl | exact hz

private def baDecode (w : ℕ) (x : Reg (w+1)) : ℤ :=
  booleanWordSignedValue w (fun j => x j.castSucc) (x (Fin.last w))
private theorem ba_word (N n q : ℕ) (x : Reg n) :
    q1BoundedAngleWordResult N n q x = booleanSignedWordShift (q1AngleWordDivWidth N n q q+2) 3 false
      (q1AngleWordResult N n q q x) := by
  unfold q1BoundedAngleWordResult q1BoundedAngleWordProgram q1AngleWordResult
  exact ba_shift_map (q1AngleWordDivWidth N n q q+2) 3 _
    (q1AngleWordProgram N n q q).output _ (q1_angle_word_zero N n q q x)

theorem q1_bounded_angle_word_value (N n q : ℕ) (x : Reg n) :
    q1BoundedAngleWordValue N n q x=
      (8:ℤ)*(q1AngleScan (gaussianIntegerPi q) N (booleanWordLSBValue n x) q).quotient := by
  change baDecode (q1BoundedAngleWordWidth N n q) (q1BoundedAngleWordResult N n q x)=_
  rw [ba_word]
  have h := boolean_signed_word_shift_value (q1AngleWordDivWidth N n q q+2) 3 (q1AngleWordResult N n q q x)
  change baDecode (q1BoundedAngleWordWidth N n q) _=(2:ℤ)^3*q1AngleWordValue N n q q x at h
  rw [h,q1_angle_word_value]
  norm_num

theorem q1_bounded_angle_word_zero (N n q : ℕ) (x : Reg n) :
    let P := q1BoundedAngleWordProgram N n q
    booleanDAGValue P.graph x P.zero=false := by
  unfold q1BoundedAngleWordProgram
  exact q1_angle_word_zero N n q q x

theorem q1_bounded_angle_word_resources (N n q : ℕ) :
    let U := q1BoundedAngleWordWidth N n q
    let V := q1BoundedAngleWidthBound N n q
    let C := q1BoundedAngleNodeBound N n q
    let P := q1BoundedAngleWordProgram N n q
    let gs := booleanDAGSteps P.graph P.output
    U ≤ V ∧ P.nodes ≤ C ∧ reflectionLegal gs ∧ gs.length ≤ 30*C+V+1 ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      n+P.nodes+(U+1) ≤ n+C+V+1 := by
  have ha := q1_angle_word_resources N n q q
  have hu : q1BoundedAngleWordWidth N n q ≤ q1BoundedAngleWidthBound N n q := by
    have hw := ha.1
    dsimp only [q1BoundedAngleWordWidth,q1BoundedAngleWidthBound,q1AngleWordDivWidth]
    omega
  have hn : (q1BoundedAngleWordProgram N n q).nodes ≤ q1BoundedAngleNodeBound N n q := by
    unfold q1BoundedAngleWordProgram q1BoundedAngleNodeBound
    exact ha.2.1
  have h := boolean_dag_resources (q1BoundedAngleWordProgram N n q).graph (q1BoundedAngleWordProgram N n q).output
  refine ⟨hu,hn,h.1,by have := h.2.1; omega,h.2.2.1,h.2.2.2,?_⟩
  omega

theorem q1_bounded_angle_word_basis (N n q : ℕ) (x : Reg n) (y : Reg (q1BoundedAngleWordWidth N n q+1)) :
    let U := q1BoundedAngleWordWidth N n q
    let P := q1BoundedAngleWordProgram N n q
    Run (1 : Matrix (Reg (n+P.nodes+(U+1))) (Reg (n+P.nodes+(U+1))) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes (U+1) x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes (U+1) x (fun j => y j ^^ q1BoundedAngleWordResult N n q x j)) := boolean_dag_basis _ _ _ _

theorem q1_bounded_angle_word_coherent (N n q : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg (q1BoundedAngleWordWidth N n q+1))) :
    let U := q1BoundedAngleWordWidth N n q
    let P := q1BoundedAngleWordProgram N n q
    Run (1 : Matrix (Reg (n+P.nodes+(U+1))) (Reg (n+P.nodes+(U+1))) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (booleanDAGEmbed n P.nodes (U+1) ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes (U+1) xy.1 (fun j => xy.2 j ^^ q1BoundedAngleWordResult N n q xy.1 j)) := boolean_dag_coherent _ _ _

theorem q1_bounded_angle_word_label (N : ℕ) [NeZero N] (k : Fin N) (q : ℕ) :
    q1BoundedAngleWordValue N N.size q (booleanWordEncode N.size k.val)=
      gaussianReducedAngle q (q1AngleScan (gaussianIntegerPi q) N k.val q).quotient q := by
  rw [q1_bounded_angle_word_value,boolean_word_encode_exact N.size k.val (Nat.size_le_size (Nat.le_of_lt k.isLt)),
    q1_angle_reduction_nowrap N k q q q]
  have he : (2:ℤ)^(q+3)*(q1AngleScan (gaussianIntegerPi q) N k.val q).quotient =
      ((8:ℤ)*(q1AngleScan (gaussianIntegerPi q) N k.val q).quotient)*(2:ℤ)^q := by
    rw [pow_add]
    norm_num
    ring
  rw [he,Int.mul_ediv_cancel _ (by positivity : (2:ℤ)^q ≠ 0)]

end QuantumAlgorithmResearch.RitzQuantumAccess
