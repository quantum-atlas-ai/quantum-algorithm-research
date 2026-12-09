import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWDyadicSolveEndpoint
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPRHWDyadicSolveRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Matrix.Norms.L2Operator

-- Complete original G613.
example : ∀ (d k : ℕ) (a : GaussianDyadicArray d),
  1≤rhwDyadicCondition d a ∧
  rhwHankelCondition d (rhwDyadicCoefficients a)≤(rhwDyadicCondition d a:ℝ) ∧
  ∀ i j : RHWHankelIndex d k,
    (rhwDyadicBlock d k a i j:ℝ)/(2:ℝ)^a.precision=
      rhwHankelBlock d k (rhwDyadicCoefficients a) i j := rhw_dyadic_data_certificate
#print axioms rhw_dyadic_data_certificate

-- Complete original G614.
example : ∀ (d k : ℕ) (a : GaussianDyadicArray d) (K : ℕ)
    (x : RHWDyadicState d k), 0<K → 0<x.denominator →
  let y := rhwDyadicStep d k a K x
  y.denominator=K^2*2^a.precision*x.denominator ∧ 0<y.denominator ∧
  rhwDyadicDecode y.denominator y.words=
    rhwDyadicDecode x.denominator x.words+(1/(K:ℝ)^2) •
      (rhwHankelUnit d k-rhwHankelSystem d k (rhwDyadicCoefficients a)
        (rhwDyadicDecode x.denominator x.words)) := rhw_dyadic_step_certificate
#print axioms rhw_dyadic_step_certificate

-- Complete original G615.
example : ∀ (d k n : ℕ) (a : GaussianDyadicArray d),
  let K := rhwDyadicCondition d a
  let x := rhwDyadicLoop d k a K n
  x.denominator=(K^2*2^a.precision)^n ∧ 0<x.denominator ∧
  ‖rhwDyadicDecode x.denominator x.words-rhwHankelSolution d k (rhwDyadicCoefficients a)‖≤
    (1-1/(2*(K:ℝ)^2))^n := rhw_dyadic_loop_certificate
#print axioms rhw_dyadic_loop_certificate

-- Complete original G616.
example : ∀ (d k r : ℕ) (a : GaussianDyadicArray d),
  let out := rhwDyadicRun d k r a
  out.iterations=2*(rhwDyadicCondition d a)^2*(r+2) ∧
  out.exactState.denominator=((rhwDyadicCondition d a)^2*2^a.precision)^out.iterations ∧
  ‖rhwDyadicDecode out.exactState.denominator out.exactState.words-
    rhwHankelSolution d k (rhwDyadicCoefficients a)‖≤1/(2:ℝ)^(r+2) := rhw_dyadic_stopping_certificate
#print axioms rhw_dyadic_stopping_certificate

-- Complete original G617.
example : ∀ (d k p : ℕ) (x : RHWDyadicState d k), 0<x.denominator →
  (∀ i : RHWHankelIndex d k,
    |(rhwDyadicWord (rhwDyadicRound d k p x) i:ℝ)/(2:ℝ)^p-
      (rhwDyadicWord x.words i:ℝ)/(x.denominator:ℝ)|≤1/(2:ℝ)^p) ∧
  ‖rhwDyadicDecode (2^p) (rhwDyadicRound d k p x)-
    rhwDyadicDecode x.denominator x.words‖≤(2*(d-k+1):ℕ)/(2:ℝ)^p := rhw_dyadic_rounding_certificate
#print axioms rhw_dyadic_rounding_certificate

-- Complete original G618.
example : ∀ (d k r : ℕ) (a : GaussianDyadicArray d),
  let out := rhwDyadicRun d k r a
  out.precision=r+(2*(d-k+1)).size+2 ∧
  ‖rhwDyadicValue out-rhwHankelSolution d k (rhwDyadicCoefficients a)‖≤1/(2:ℝ)^r ∧
  ∀ i : RHWHankelIndex d k,
    |rhwDyadicValue out i-rhwHankelSolution d k (rhwDyadicCoefficients a) i|≤1/(2:ℝ)^r ∧
    (rhwDyadicWord out.words i).natAbs.size≤out.precision+2 := rhw_dyadic_run_certificate
#print axioms rhw_dyadic_run_certificate

-- Complete original G619.
example : ∀ (d k s : ℕ) (a : GaussianDyadicArray d),
  let K := rhwDyadicCondition d a
  let out := rhwDyadicGuardedRun d k s a
  1/(2*(K:ℝ)^2)≤rhwDyadicValue out (Sum.inl ⟨0,by omega⟩) ∧
  0<rhwDyadicValue out (Sum.inl ⟨0,by omega⟩) ∧
  0<rhwDyadicWord out.words (Sum.inl ⟨0,by omega⟩) := rhw_dyadic_positive_certificate
#print axioms rhw_dyadic_positive_certificate

-- Complete original G620.
example : ∀ (d k s : ℕ) (a : GaussianDyadicArray d),
  let out := rhwDyadicGuardedRun d k s a
  |rhwDyadicResultAngle out-rhwHankelAngle d k (rhwDyadicCoefficients a)|≤1/(2:ℝ)^s := rhw_dyadic_angle_certificate
#print axioms rhw_dyadic_angle_certificate

private def halfInput : GaussianDyadicArray 0 := ⟨1,#v[(7,1)]⟩
private def negativeInput : GaussianDyadicArray 0 := ⟨1,#v[(7,-1)]⟩

example : rhwDyadicCondition 0 halfInput=5 := by
  norm_num [rhwDyadicCondition,halfInput,Fin.sum_univ_succ]

-- The REAL part is not silently mistaken for the Hankel coefficient.
example : rhwDyadicCoefficients halfInput=(fun _ : Fin 1 => (1/2:ℝ)) := by
  funext i
  fin_cases i
  norm_num [rhwDyadicCoefficients,halfInput]

-- Two genuine integer steps with a nonzero matrix and common denominators.
example : (rhwDyadicLoop 0 0 halfInput 5 2).denominator=2500 ∧
    rhwDyadicWord (rhwDyadicLoop 0 0 halfInput 5 2).words (Sum.inl 0)=196 ∧
    rhwDyadicWord (rhwDyadicLoop 0 0 halfInput 5 2).words (Sum.inr 0)=2 := by
  norm_num [rhwDyadicLoop,rhwDyadicStep,rhwDyadicPack,rhwDyadicWord,rhwDyadicBlock,
    rhwDyadicHankel,halfInput,Matrix.fromBlocks,Fintype.sum_sum_type,Fin.sum_univ_succ]

-- Signed binary division rounds downward, including a negative second coordinate.
example : rhwDyadicWord (rhwDyadicRound 0 0 6 (rhwDyadicLoop 0 0 negativeInput 5 2)) (Sum.inr 0)=-1 := by
  simp only [rhwDyadicRound,rhw_dyadic_word_pack,gaussian_scan_int_div_value]
  norm_num [rhwDyadicLoop,rhwDyadicStep,rhwDyadicPack,rhwDyadicWord,rhwDyadicBlock,
    rhwDyadicHankel,negativeInput,Matrix.fromBlocks,Fintype.sum_sum_type,Fin.sum_univ_succ]

private theorem half_reference : rhwHankelAngle 0 0 (rhwDyadicCoefficients halfInput)=Real.arctan (1/2) := by
  have hc : rhwDyadicCoefficients halfInput=(fun _ : Fin 1 => (1/2:ℝ)) := by
    funext i; fin_cases i; norm_num [rhwDyadicCoefficients,halfInput]
  rw [hc]
  let c : Fin 1 → ℝ := fun _ => 1/2
  let x : RHWHankelSpace 0 0 := WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 => (4/5:ℝ)) (fun _ : Fin 1 => (2/5:ℝ)))
  have hx : rhwHankelSystem 0 0 c x=rhwHankelUnit 0 0 := by
    ext i
    change x i+∑ j, rhwHankelBlock 0 0 c i j*x j=rhwHankelUnit 0 0 i
    rcases i with i|i <;> fin_cases i <;>
      norm_num [x,c,rhwHankelBlock,rhwHankelMatrix,rhwHankelUnit,Matrix.fromBlocks,
        Fintype.sum_sum_type,Fin.sum_univ_succ]
  have hs := (rhw_hankel_solve_certificate 0 0 c).2.2.2 (rhwHankelUnit 0 0)
  have hsol : rhwHankelSolution 0 0 c=x := (hs.2.1 x hx).symm
  change Real.arctan (rhwHankelSolution 0 0 c (Sum.inr 0)/rhwHankelSolution 0 0 c (Sum.inl 0))=_
  rw [hsol]
  norm_num [x]

-- Every target consumes actual finite words, a strictly positive numerator and nonzero angle.
example (s : ℕ) :
    let r := rhwDyadicGuardedRun 0 0 s halfInput
    0<rhwDyadicWord r.words (Sum.inl 0) ∧
    |rhwDyadicResultAngle r-Real.arctan (1/2)|≤1/(2:ℝ)^s := by
  refine ⟨(rhw_dyadic_positive_certificate 0 0 s halfInput).2.2,?_⟩
  rw [←half_reference]
  exact rhw_dyadic_angle_certificate 0 0 s halfInput

private def mixedInput : GaussianDyadicArray 2 := ⟨2,#v[(5,2),(-3,-1),(1,0)]⟩
example (k s : ℕ) :
    let r := rhwDyadicGuardedRun 2 k s mixedInput
    0<rhwDyadicWord r.words (Sum.inl 0) ∧
    |rhwDyadicResultAngle r-rhwHankelAngle 2 k (rhwDyadicCoefficients mixedInput)|≤1/(2:ℝ)^s :=
  ⟨(rhw_dyadic_positive_certificate 2 k s mixedInput).2.2,rhw_dyadic_angle_certificate 2 k s mixedInput⟩

example (d k : ℕ) (a : GaussianDyadicArray d) :
    (rhwDyadicLoop d k a 0 0).denominator=1 := rfl
end Qatlib.Tests.QSPRHWDyadicSolveRegression
