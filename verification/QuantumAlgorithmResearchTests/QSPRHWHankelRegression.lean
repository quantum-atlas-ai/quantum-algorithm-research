import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWHankelEndpoint
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPRHWHankelRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

/-- Literal complete original frozen G558 at f50ec84d. -/
theorem full558 : ∀ (d : ℕ) (input : GaussianDyadicArray d),
  let p := rhwHankelProjection d input
  p.output.precision=input.precision ∧ p.output.coefficients.toArray.size=d+1 ∧
  (∀ j : Fin (d+1), p.stages[j.val].value=input.coefficients[j.val].2 ∧
    p.output.coefficients[j.val]=((0:ℤ),input.coefficients[j.val].2)) ∧
  (∀ (W : ℕ) (j : Fin (d+1)), GaussianScalarBits input.coefficients[j.val] W →
    GaussianScalarBits p.output.coefficients[j.val] W) ∧
  (∀ (j : Fin (d+1)) (z : ℂ), z.re=0 →
    ‖gaussianScalarDecode p.output.precision p.output.coefficients[j.val]-z‖≤
    ‖gaussianScalarDecode input.precision input.coefficients[j.val]-z‖) ∧
  p.charge≤512*(gaussianArrayPayload input+(d+1)*(d+2).size+input.precision.size+32) :=
  rhw_hankel_projection_certificate
#print axioms rhw_hankel_projection_certificate

/-- Literal complete original frozen G559 at f50ec84d. -/
theorem full559 : ∀ (d k : ℕ) (c : Fin (d+1) → ℝ),
  (rhwHankelMatrix d k c).transpose=rhwHankelMatrix d k c ∧
  (rhwHankelBlock d k c).transpose=-rhwHankelBlock d k c ∧
  Function.Bijective (rhwHankelSystem d k c) ∧
  ∀ y : RHWHankelSpace d k,
    let x := rhwHankelSolve d k c y
    rhwHankelSystem d k c x=y ∧
    (∀ z : RHWHankelSpace d k, rhwHankelSystem d k c z=y → z=x) ∧ ‖x‖≤‖y‖ :=
  rhw_hankel_solve_certificate
#print axioms rhw_hankel_solve_certificate

/-- Literal complete original frozen G560 at f50ec84d. -/
theorem full560 : ∀ (d k : ℕ) (c : Fin (d+1) → ℝ),
  let K := rhwHankelCondition d c
  1≤K ∧ (∀ x : RHWHankelSpace d k, ‖rhwHankelSystem d k c x‖≤K*‖x‖) ∧
  rhwHankelA d k c=‖rhwHankelSolution d k c‖^2 ∧
  0<rhwHankelA d k c ∧ 1/K^2≤rhwHankelA d k c ∧
  rhwHankelA d k c≤1 ∧ |rhwHankelB d k c|≤1 :=
  rhw_hankel_denominator_certificate
#print axioms rhw_hankel_denominator_certificate

/-- Literal complete original frozen G561 at f50ec84d. -/
theorem full561 : ∀ (d k : ℕ) (c c' : Fin (d+1) → ℝ) (ε : ℝ),
  0≤ε → (∀ j : Fin (d+1), |c j-c' j|≤ε) →
  (∀ y : RHWHankelSpace d k, ‖rhwHankelSolve d k c y-rhwHankelSolve d k c' y‖≤
    4*((d+1:ℕ):ℝ)^2*ε*‖y‖) ∧
  |rhwHankelA d k c-rhwHankelA d k c'|≤4*((d+1:ℕ):ℝ)^2*ε ∧
  |rhwHankelB d k c-rhwHankelB d k c'|≤4*((d+1:ℕ):ℝ)^2*ε :=
  rhw_hankel_solution_stability
#print axioms rhw_hankel_solution_stability

/-- Literal complete original frozen G562 at f50ec84d. -/
theorem full562 : ∀ (d k : ℕ) (c c' : Fin (d+1) → ℝ) (ε : ℝ),
  0≤ε → (∀ j : Fin (d+1), |c j-c' j|≤ε) →
  |rhwHankelAngle d k c-rhwHankelAngle d k c'|≤
    64*((d+1:ℕ):ℝ)^2*(rhwHankelCondition d c)^4*ε :=
  rhw_hankel_angle_stability
#print axioms rhw_hankel_angle_stability

/-- Literal complete original frozen G563 at f50ec84d. -/
theorem full563 : ∀ (d u s : ℕ) (c : Fin (d+1) → ℝ) (input : GaussianDyadicArray d),
  (∀ j : Fin (d+1), |c j|≤(2:ℝ)^u) →
  (∀ j : Fin (d+1), ‖gaussianScalarDecode input.precision input.coefficients[j.val]-
    Complex.I*(c j:ℂ)‖≤1/(2:ℝ)^(rhwHankelTarget d u s)) →
  let p := rhwHankelProjection d input
  let c' := rhwHankelDecoded p.output
  p.output.precision=input.precision ∧
  (∀ j : Fin (d+1), c' j=rhwHankelDecoded input j ∧
    (gaussianScalarDecode p.output.precision p.output.coefficients[j.val]).re=0) ∧
  p.charge≤512*(gaussianArrayPayload input+(d+1)*(d+2).size+input.precision.size+32) ∧
  ∀ k : ℕ, k≤d →
    rhwHankelSystem d k c' (rhwHankelSolution d k c')=rhwHankelUnit d k ∧
    0<rhwHankelA d k c' ∧ |rhwHankelAngle d k c'-rhwHankelAngle d k c|≤1/(2:ℝ)^s :=
  rhw_hankel_finite_data_endpoint
#print axioms rhw_hankel_finite_data_endpoint
#print axioms rhw_hankel_complex_realification

private theorem size_two : Nat.size 2=2 := Nat.size_pow (n:=1)
private theorem size_three : Nat.size 3=2 := by
  apply Nat.le_antisymm (Nat.size_le.mpr (by norm_num))
  have h := Nat.size_le_size (show 2≤3 by decide)
  simpa only [size_two] using h

/-- Actual non-imaginary data test the executed repair, not a supplied symmetry oracle. -/
def dirtyInput : GaussianDyadicArray 2 := ⟨2,#v[((7:ℤ),2),(-9,-1),(1,0)]⟩

example : (rhwHankelProjection 2 dirtyInput).output.coefficients=#v[((0:ℤ),2),(0,-1),(0,0)] := by
  ext i hi <;> interval_cases i <;> simp [rhwHankelProjection,dirtyInput,gaussianScanIntAdd,size_two,size_three]
example : (rhwHankelProjection 2 dirtyInput).output.precision=2 := by decide
example : (rhwHankelProjection 2 dirtyInput).charge=300 := by
  norm_num [rhwHankelProjection,dirtyInput,gaussianScanIntAdd,Vector.getElem_map,Fin.sum_univ_succ,size_two,size_three]
example : ((rhwHankelProjection 2 dirtyInput).stages.map (fun r => r.charge))=#v[16,12,8] := by
  ext i hi
  interval_cases i <;> simp [rhwHankelProjection,dirtyInput,gaussianScanIntAdd,size_two,size_three]

/-- Nonconstant finite imaginary data are valid at every requested target precision. -/
def pureInput : GaussianDyadicArray 2 := ⟨2,#v[((0:ℤ),2),(0,-1),(0,1)]⟩

theorem nonconstant_actual_consumer (s : ℕ) :
    let p := rhwHankelProjection 2 pureInput
    let c := rhwHankelDecoded pureInput
    let c' := rhwHankelDecoded p.output
    p.charge=320 ∧ ∀ k : ℕ, k≤2 →
      rhwHankelSystem 2 k c' (rhwHankelSolution 2 k c')=rhwHankelUnit 2 k ∧
      0<rhwHankelA 2 k c' ∧ |rhwHankelAngle 2 k c'-rhwHankelAngle 2 k c|≤1/(2:ℝ)^s := by
  have hc : ∀ j : Fin 3, |rhwHankelDecoded pureInput j|≤(2:ℝ)^0 := by
    intro j
    fin_cases j <;> norm_num [rhwHankelDecoded,pureInput]
  have heq (j : Fin 3) : gaussianScalarDecode pureInput.precision pureInput.coefficients[j.val]=
      Complex.I*(rhwHankelDecoded pureInput j:ℂ) := by
    fin_cases j <;> apply Complex.ext <;> norm_num [gaussianScalarDecode,rhwHankelDecoded,pureInput]
  have herr : ∀ j : Fin 3, ‖gaussianScalarDecode pureInput.precision pureInput.coefficients[j.val]-
      Complex.I*(rhwHankelDecoded pureInput j:ℂ)‖≤1/(2:ℝ)^(rhwHankelTarget 2 0 s) := by
    intro j
    rw [heq j,sub_self,norm_zero]
    positivity
  have h := rhw_hankel_finite_data_endpoint 2 0 s (rhwHankelDecoded pureInput) pureInput hc herr
  refine ⟨?_,h.2.2.2⟩
  norm_num [rhwHankelProjection,pureInput,gaussianScanIntAdd,Vector.getElem_map,Fin.sum_univ_succ,size_two,size_three]

/-- The bandwidth-zero mathematical solve really has a=4/5,b=2/5, not an arbitrary zero angle. -/
theorem zero_bandwidth_actual_solve :
    rhwHankelA 0 0 (fun _ => (1/2:ℝ))=4/5 ∧
    rhwHankelB 0 0 (fun _ => (1/2:ℝ))=2/5 ∧
    rhwHankelAngle 0 0 (fun _ => (1/2:ℝ))=Real.arctan (1/2) := by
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
  have hA : rhwHankelA 0 0 c=4/5 := by unfold rhwHankelA; rw [hsol]; rfl
  have hB : rhwHankelB 0 0 c=2/5 := by unfold rhwHankelB; rw [hsol]; rfl
  refine ⟨hA,hB,?_⟩
  change Real.arctan (rhwHankelB 0 0 c/rhwHankelA 0 0 c)=_
  rw [hA,hB]
  norm_num

end Qatlib.Tests.QSPRHWHankelRegression
