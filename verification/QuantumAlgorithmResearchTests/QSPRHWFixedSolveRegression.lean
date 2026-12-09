import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFixedSolveEndpoint
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPRHWFixedSolveRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Matrix.Norms.L2Operator

-- Complete literal contract G629; no contract-module import.
example : ∀ (d k p : ℕ) (a : GaussianDyadicArray d) (v : RHWDyadicWords d k),
  let K := rhwDyadicCondition d a
  let x : RHWDyadicState d k := ⟨v,2^p⟩
  let y := rhwDyadicStep d k a K x
  let V := rhwDyadicDecode (2^p) v
  (rhwFixedStep d k a K p v)=rhwDyadicRound d k p y ∧
  y.denominator=K^2*2^a.precision*2^p ∧ 0<y.denominator ∧
  ‖rhwDyadicDecode (2^p) (rhwFixedStep d k a K p v)-
    (V+(1/(K:ℝ)^2) • (rhwHankelUnit d k-rhwHankelSystem d k (rhwDyadicCoefficients a) V))‖≤
      (2*(d-k+1):ℕ)/(2:ℝ)^p := rhw_fixed_step_certificate
#print axioms rhw_fixed_step_certificate

-- Complete literal contract G630; no contract-module import.
example : ∀ (d k p n : ℕ) (a : GaussianDyadicArray d),
  let K := rhwDyadicCondition d a
  let v := rhwFixedLoop d k a K p n
  ‖rhwDyadicDecode (2^p) v-rhwHankelSolution d k (rhwDyadicCoefficients a)‖≤
    (1-1/(2*(K:ℝ)^2))^n+2*(K:ℝ)^2*(2*(d-k+1):ℕ)/(2:ℝ)^p := rhw_fixed_loop_certificate
#print axioms rhw_fixed_loop_certificate

-- Complete literal contract G631; no contract-module import.
example : ∀ (d k r : ℕ) (a : GaussianDyadicArray d),
  let K := rhwDyadicCondition d a
  let out := rhwFixedRun d k r a
  out.condition=K ∧ out.iterations=2*K^2*(r+2) ∧
  out.precision=r+(2*(d-k+1)).size+2*K.size+4 ∧
  ‖rhwFixedValue out-rhwHankelSolution d k (rhwDyadicCoefficients a)‖≤1/(2:ℝ)^r ∧
  ∀ i : RHWHankelIndex d k,
    |rhwFixedValue out i-rhwHankelSolution d k (rhwDyadicCoefficients a) i|≤1/(2:ℝ)^r ∧
    (rhwDyadicWord out.words i).natAbs.size≤out.precision+2 := rhw_fixed_run_certificate
#print axioms rhw_fixed_run_certificate

-- Complete literal contract G632; no contract-module import.
example : ∀ (d k r n : ℕ) (a : GaussianDyadicArray d),
  let K := rhwDyadicCondition d a
  let p := rhwFixedPrecision d k r a
  let v := rhwFixedLoop d k a K p n
  let child := rhwDyadicStep d k a K ⟨v,2^p⟩
  (2^p:ℕ).size=p+1 ∧
  child.denominator=K^2*2^a.precision*2^p ∧
  child.denominator.size≤2*K.size+a.precision+p+2 ∧
  ∀ i : RHWHankelIndex d k,
    (rhwDyadicWord v i).natAbs.size≤p+2 ∧
    (rhwDyadicWord child.words i).natAbs.size≤2*K.size+a.precision+p+4 ∧
    ((2:ℤ)^p*rhwDyadicWord child.words i).natAbs.size≤2*K.size+a.precision+2*p+5 := rhw_fixed_state_words_certificate
#print axioms rhw_fixed_state_words_certificate

-- Complete literal contract G633; no contract-module import.
example : ∀ (d k s : ℕ) (a : GaussianDyadicArray d),
  let K := rhwDyadicCondition d a
  let out := rhwFixedGuardedRun d k s a
  1/(2*(K:ℝ)^2)≤rhwFixedValue out (Sum.inl ⟨0,by omega⟩) ∧
  0<(rhwFixedPhaseWords out).first ∧
  |rhwDyadicWordAngle (rhwFixedPhaseWords out)-rhwHankelAngle d k (rhwDyadicCoefficients a)|≤1/(2:ℝ)^s := rhw_fixed_guarded_certificate
#print axioms rhw_fixed_guarded_certificate

private def halfInput (sign : ℤ) : GaussianDyadicArray 0 := ⟨1,#v[(7,sign)]⟩
example : rhwDyadicCondition 0 (halfInput 1)=5 ∧ rhwFixedPrecision 0 0 3 (halfInput 1)=15 ∧
    rhwDyadicIterations 0 3 (halfInput 1)=250 := by decide

-- Each step is rounded before the next step, rather than only after the loop.
example : rhwFixedLoop 0 0 (halfInput 1) 5 6 1=(#v[2],#v[0]) := by decide
example : rhwFixedLoop 0 0 (halfInput 1) 5 6 2=(#v[4],#v[0]) := by decide
example : rhwFixedStep 0 0 (halfInput (-1)) 5 6 (#v[2],#v[0])=(#v[4],#v[-1]) := by decide
example (d k p : ℕ) (a : GaussianDyadicArray d) :
    rhwFixedLoop d k a (rhwDyadicCondition d a) p 0=rhwDyadicPack d k (fun _ => 0) := rfl

private theorem half_angle : rhwHankelAngle 0 0 (rhwDyadicCoefficients (halfInput 1))=Real.arctan (1/2) := by
  let c : Fin 1 → ℝ := fun _ => 1/2
  let x : RHWHankelSpace 0 0 := WithLp.toLp 2
    (Sum.elim (fun _ : Fin 1 => (4/5:ℝ)) (fun _ : Fin 1 => (2/5:ℝ)))
  have hx : rhwHankelSystem 0 0 c x=rhwHankelUnit 0 0 := by
    ext i
    change x i+∑ j, rhwHankelBlock 0 0 c i j*x j=rhwHankelUnit 0 0 i
    rcases i with i|i <;> fin_cases i <;>
      norm_num [x,c,rhwHankelBlock,rhwHankelMatrix,rhwHankelUnit,Matrix.fromBlocks,
        Fintype.sum_sum_type,Fin.sum_univ_succ]
  have hs := (rhw_hankel_solve_certificate 0 0 c).2.2.2 (rhwHankelUnit 0 0)
  have hsol : rhwHankelSolution 0 0 c=x := (hs.2.1 x hx).symm
  have hc : rhwDyadicCoefficients (halfInput 1)=c := by
    funext i
    fin_cases i
    norm_num [rhwDyadicCoefficients,halfInput,c]
  rw [hc]
  unfold rhwHankelAngle rhwHankelA rhwHankelB
  rw [hsol]
  norm_num [x]

example (s : ℕ) :
    0<(rhwFixedPhaseWords (rhwFixedGuardedRun 0 0 s (halfInput 1))).first ∧
    |rhwDyadicWordAngle (rhwFixedPhaseWords (rhwFixedGuardedRun 0 0 s (halfInput 1)))-
      Real.arctan (1/2)|≤1/(2:ℝ)^s := by
  have h := rhw_fixed_guarded_certificate 0 0 s (halfInput 1)
  exact ⟨h.2.1,by simpa only [half_angle] using h.2.2⟩

-- Uniform retained sizes at every n, including beyond the stopping time.
example (n : ℕ) :
    let v := rhwFixedLoop 0 0 (halfInput 1) 5 15 n
    ∀ i : RHWHankelIndex 0 0,(rhwDyadicWord v i).natAbs.size≤17 := by
  have h := rhw_fixed_state_words_certificate 0 0 3 n (halfInput 1)
  exact fun i => (h.2.2.2 i).1

private def mixedInput : GaussianDyadicArray 2 := ⟨2,#v[(0,2),(0,-1),(0,1)]⟩
example (k s : ℕ) :
    0<(rhwFixedPhaseWords (rhwFixedGuardedRun 2 k s mixedInput)).first ∧
    |rhwDyadicWordAngle (rhwFixedPhaseWords (rhwFixedGuardedRun 2 k s mixedInput))-
      rhwHankelAngle 2 k (rhwDyadicCoefficients mixedInput)|≤1/(2:ℝ)^s :=
  (rhw_fixed_guarded_certificate 2 k s mixedInput).2

end Qatlib.Tests.QSPRHWFixedSolveRegression
