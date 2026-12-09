import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFixedKernelStep
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

theorem rhw_kernel_loop_value (d k : ℕ) (a : GaussianDyadicArray d) (K p n : ℕ) :
    (rhwKernelLoop d k a K p n).value=rhwFixedLoop d k a K p n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rhwKernelLoop,rhwFixedLoop,ih,rhw_kernel_step_value]

private theorem original_width (d k r : ℕ) (a : GaussianDyadicArray d) :
    a.precision≤rhwKernelWidth d k r a ∧
    rhwFixedPrecision d k r a+2≤rhwKernelWidth d k r a ∧
    (rhwDyadicCondition d a).size≤rhwKernelWidth d k r a ∧
    d.size+k.size≤rhwKernelWidth d k r a ∧
    ∀ j : Fin (d+1),a.coefficients[j.val].2.natAbs.size≤rhwKernelWidth d k r a := by
  dsimp only [rhwKernelWidth]
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro j
  have h : a.coefficients[j.val].2.natAbs.size≤∑ i : Fin (d+1),a.coefficients[i.val].2.natAbs.size :=
    Finset.single_le_sum (f:=fun i : Fin (d+1) => a.coefficients[i.val].2.natAbs.size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  omega

private theorem kernel_initial_charge (d k p W : ℕ) (hp : p≤W) :
    16*(2*(d-k+1)+1)*(p+p.size+1)≤rhwKernelStepBound d k W := by
  let J := 2*(d-k+1)
  have ps := rhw_kernel_size_self p
  have hh : p+p.size+1≤3*(W+1) := by omega
  have hJ : J+1≤(J+1)^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1≤J+1) (by decide : 1≤4)
  have hW : W+1≤(W+1)^2 := by nlinarith only [Nat.zero_le W,Nat.zero_le (W^2)]
  calc
    _ ≤ 16*(J+1)*(3*(W+1)) := Nat.mul_le_mul_left _ hh
    _ = 48*((J+1)*(W+1)) := by ring
    _ ≤ 48*((J+1)^4*(W+1)^2) := by gcongr
    _ ≤ (2:ℕ)^32*((J+1)^4*(W+1)^2) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by dsimp only [rhwKernelStepBound,J]; ring

private theorem original_step_charge (d k r n : ℕ) (a : GaussianDyadicArray d) :
    (rhwKernelStep d k a (rhwDyadicCondition d a) (rhwFixedPrecision d k r a)
      (rhwFixedLoop d k a (rhwDyadicCondition d a) (rhwFixedPrecision d k r a) n)).charge≤
        rhwKernelStepBound d k (rhwKernelWidth d k r a) := by
  obtain ⟨he,hp,hK,hi,ha⟩ := original_width d k r a
  apply (rhw_kernel_step_certificate d k a _ _ _).2 (rhwKernelWidth d k r a)
    he (by omega) hK hi ha
  intro i
  have hv := ((rhw_fixed_state_words_certificate d k r n a).2.2.2 i).1
  exact hv.trans hp

private theorem loop_charge (d k r n : ℕ) (a : GaussianDyadicArray d) :
    (rhwKernelLoop d k a (rhwDyadicCondition d a) (rhwFixedPrecision d k r a) n).charge≤
      rhwKernelLoopBound d k r n a := by
  let K := rhwDyadicCondition d a
  let p := rhwFixedPrecision d k r a
  let W := rhwKernelWidth d k r a
  let B := rhwKernelStepBound d k W
  have hp : p≤W := by have h := (original_width d k r a).2.1; omega
  change (rhwKernelLoop d k a K p n).charge≤(n+1)*(B+32*((n+1).size+1))
  induction n with
  | zero =>
    have h := kernel_initial_charge d k p W hp
    change 16*(2*(d-k+1)+1)*(p+p.size+1)≤(0+1)*(B+32*((0+1).size+1))
    omega
  | succ n ih =>
    change (rhwKernelLoop d k a K p n).charge+
      (rhwKernelStep d k a K p (rhwKernelLoop d k a K p n).value).charge+16*(n.size+1)≤_
    rw [rhw_kernel_loop_value]
    have hs : (rhwKernelStep d k a K p (rhwFixedLoop d k a K p n)).charge≤B := original_step_charge d k r n a
    have hm : (n+1).size≤(n+1+1).size := Nat.size_le_size (by omega)
    have hn : n.size≤(n+1+1).size := Nat.size_le_size (by omega)
    have hi' : (rhwKernelLoop d k a K p n).charge≤(n+1)*(B+32*((n+1+1).size+1)) :=
      ih.trans (Nat.mul_le_mul_left _ (by omega))
    calc
      _ ≤ (n+1)*(B+32*((n+1+1).size+1))+B+32*((n+1+1).size+1) := by omega
      _ = _ := by ring

/-- G639: the genuine charged loop consumes the same fixed words at every iteration. -/
theorem rhw_kernel_loop_certificate : ∀ (d k r n : ℕ) (a : GaussianDyadicArray d),
  let K := rhwDyadicCondition d a
  let p := rhwFixedPrecision d k r a
  (rhwKernelLoop d k a K p n).value=rhwFixedLoop d k a K p n ∧
    (rhwKernelLoop d k a K p n).charge≤rhwKernelLoopBound d k r n a := by
  intro d k r n a
  exact ⟨rhw_kernel_loop_value d k a _ _ n,loop_charge d k r n a⟩

theorem rhw_kernel_run_value (d k r : ℕ) (a : GaussianDyadicArray d) :
    (rhwKernelRun d k r a).value=rhwFixedRun d k r a := by
  simp only [rhwKernelRun,rhwFixedRun,rhw_kernel_loop_value]

/-- G640: the charged execution, its actual positive coordinate and its own cost. -/
theorem rhw_kernel_guarded_certificate : ∀ (d k s : ℕ) (a : GaussianDyadicArray d),
  let r := rhwDyadicGuard d s a
  let out := rhwKernelGuardedRun d k s a
  out.value=rhwFixedGuardedRun d k s a ∧
  out.charge≤rhwKernelLoopBound d k r (rhwDyadicIterations d r a) a ∧
  0<(rhwFixedPhaseWords out.value).first ∧
  1/(2*(rhwDyadicCondition d a:ℝ)^2)≤rhwFixedValue out.value (Sum.inl ⟨0,by omega⟩) ∧
  |rhwDyadicWordAngle (rhwFixedPhaseWords out.value)-rhwHankelAngle d k (rhwDyadicCoefficients a)|≤1/(2:ℝ)^s := by
  intro d k s a
  have hv : (rhwKernelGuardedRun d k s a).value=rhwFixedGuardedRun d k s a := rhw_kernel_run_value d k _ a
  have hc := (rhw_kernel_loop_certificate d k (rhwDyadicGuard d s a)
    (rhwDyadicIterations d (rhwDyadicGuard d s a) a) a).2
  dsimp only
  refine ⟨hv,hc,?_⟩
  rw [hv]
  have h := rhw_fixed_guarded_certificate d k s a
  exact ⟨h.2.1,h.1,h.2.2⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
