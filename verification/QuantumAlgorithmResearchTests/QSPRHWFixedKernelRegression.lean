import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFixedKernelLoop
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPRHWFixedKernelRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

example : ∀ xs : List (ℤ × ℤ),
  (rhwKernelDot xs).value=(xs.map (fun x => x.1*x.2)).sum ∧
  ∀ W : ℕ, (∀ x∈xs,x.1.natAbs.size≤W ∧ x.2.natAbs.size≤W) →
    (rhwKernelDot xs).value.natAbs.size≤2*W+xs.length ∧
    (rhwKernelDot xs).charge≤1024*(xs.length+1)^2*(W+1)^2 := rhw_kernel_dot_certificate
#print axioms rhw_kernel_dot_certificate

example : ∀ e K p : ℕ,
  (rhwKernelPrepare e K p).value=
    ⟨((K:ℤ)^2-1)*(2:ℤ)^e,(2:ℤ)^e*(2:ℤ)^p,K^2*2^e*2^p,2^p⟩ ∧
  (0<K → 0<(rhwKernelPrepare e K p).value.denominator) ∧
  ∀ W : ℕ, e≤W → p≤W → K.size≤W →
    (rhwKernelPrepare e K p).value.factor.natAbs.size≤8*(W+1) ∧
    (rhwKernelPrepare e K p).value.rhs.natAbs.size≤8*(W+1) ∧
    (rhwKernelPrepare e K p).value.denominator.size≤8*(W+1) ∧
    (rhwKernelPrepare e K p).value.scale.size≤8*(W+1) ∧
    (rhwKernelPrepare e K p).charge≤(2:ℕ)^20*(W+1)^2 := rhw_kernel_prepare_certificate
#print axioms rhw_kernel_prepare_certificate

example : ∀ (b : RHWKernelSetup) (rhs v : ℤ) (xs : List (ℤ × ℤ)),
  (rhwKernelRow b rhs v xs).value=
    ((b.scale:ℤ)*(b.factor*v-(xs.map (fun x => x.1*x.2)).sum+rhs))/(b.denominator:ℤ) ∧
  ∀ W : ℕ, b.factor.natAbs.size≤W → rhs.natAbs.size≤W → v.natAbs.size≤W →
    b.scale.size≤W → b.denominator.size≤W →
    (∀ x∈xs,x.1.natAbs.size≤W ∧ x.2.natAbs.size≤W) →
    (rhwKernelRow b rhs v xs).value.natAbs.size≤3*W+xs.length+2 ∧
    (rhwKernelRow b rhs v xs).charge≤(2:ℕ)^20*(xs.length+1)^2*(W+1)^2 := rhw_kernel_row_certificate
#print axioms rhw_kernel_row_certificate

example : ∀ (d k : ℕ) (a : GaussianDyadicArray d) (K p : ℕ) (v : RHWDyadicWords d k),
  (rhwKernelStep d k a K p v).value=rhwFixedStep d k a K p v ∧
  ∀ W : ℕ, a.precision≤W → p≤W → K.size≤W → d.size+k.size≤W →
    (∀ j : Fin (d+1),a.coefficients[j.val].2.natAbs.size≤W) →
    (∀ i : RHWHankelIndex d k,(rhwDyadicWord v i).natAbs.size≤W) →
    (rhwKernelStep d k a K p v).charge≤rhwKernelStepBound d k W := rhw_kernel_step_certificate
#print axioms rhw_kernel_step_certificate

example : ∀ (d k r n : ℕ) (a : GaussianDyadicArray d),
  let K := rhwDyadicCondition d a
  let p := rhwFixedPrecision d k r a
  (rhwKernelLoop d k a K p n).value=rhwFixedLoop d k a K p n ∧
    (rhwKernelLoop d k a K p n).charge≤rhwKernelLoopBound d k r n a := rhw_kernel_loop_certificate
#print axioms rhw_kernel_loop_certificate

example : ∀ (d k s : ℕ) (a : GaussianDyadicArray d),
  let r := rhwDyadicGuard d s a
  let out := rhwKernelGuardedRun d k s a
  out.value=rhwFixedGuardedRun d k s a ∧
  out.charge≤rhwKernelLoopBound d k r (rhwDyadicIterations d r a) a ∧
  0<(rhwFixedPhaseWords out.value).first ∧
  1/(2*(rhwDyadicCondition d a:ℝ)^2)≤rhwFixedValue out.value (Sum.inl ⟨0,by omega⟩) ∧
  |rhwDyadicWordAngle (rhwFixedPhaseWords out.value)-rhwHankelAngle d k (rhwDyadicCoefficients a)|≤1/(2:ℝ)^s := rhw_kernel_guarded_certificate
#print axioms rhw_kernel_guarded_certificate

private def halfData (sign : ℤ) : GaussianDyadicArray 0 := ⟨1,#v[(7,sign)]⟩
private def mixedData : GaussianDyadicArray 2 := ⟨2,#v[(0,1),(0,-2),(0,1)]⟩

example : (rhwKernelDot [(2,-3),(5,7),(-4,9)]).value = -7 := by decide
example : (rhwKernelDot []).value=0 ∧ (rhwKernelDot []).charge=1 := by decide
example : (rhwKernelPrepare 1 5 15).value=⟨48,65536,1638400,32768⟩ := by decide
example : (rhwKernelPrepare 2 0 3).value.denominator=0 := by decide
example : (rhwKernelRow ⟨1,0,2,1⟩ 0 (-1) []).value = -1 := by decide
example : (rhwKernelRow ⟨1,0,0,1⟩ 0 (-1) []).value = 0 := by decide

-- The real signed data, not a zero-only or external solution fixture.
example (s : ℕ) (z : ℤ) :
    let out := rhwKernelGuardedRun 0 0 s (halfData z)
    out.value=rhwFixedGuardedRun 0 0 s (halfData z) ∧
    out.charge≤rhwKernelLoopBound 0 0 (rhwDyadicGuard 0 s (halfData z))
      (rhwDyadicIterations 0 (rhwDyadicGuard 0 s (halfData z)) (halfData z)) (halfData z) ∧
    0<(rhwFixedPhaseWords out.value).first ∧
    |rhwDyadicWordAngle (rhwFixedPhaseWords out.value)-rhwHankelAngle 0 0 (rhwDyadicCoefficients (halfData z))|≤1/(2:ℝ)^s := by
  have h := rhw_kernel_guarded_certificate 0 0 s (halfData z)
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩

-- Every intermediate count, including beyond the chosen stopping time, is covered.
example (k r n : ℕ) :
    (rhwKernelLoop 2 k mixedData (rhwDyadicCondition 2 mixedData)
      (rhwFixedPrecision 2 k r mixedData) n).charge≤rhwKernelLoopBound 2 k r n mixedData :=
  (rhw_kernel_loop_certificate 2 k r n mixedData).2

-- The source-independent kernel keeps every numerical field, not merely the decoded limit.
example (d k r : ℕ) (a : GaussianDyadicArray d) :
    (rhwKernelRun d k r a).value=rhwFixedRun d k r a := rhw_kernel_run_value d k r a

end Qatlib.Tests.QSPRHWFixedKernelRegression
