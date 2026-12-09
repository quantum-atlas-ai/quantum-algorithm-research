import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedArithmetic
set_option backward.isDefEq.respectTransparency false
/-! Endpoint bridges for the existing open-step exponential data audits.
They add no caller premise and do not allocate work lists during execution. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

private theorem exp_state_after_audited_step (x : GaussianDyadicScalar) (D j W : ℕ)
    (hw : ∀ z ∈ gaussianExpIntegerWork x D j, z.natAbs.size ≤ W) :
    GaussianExpStateBits (gaussianExpIntegerRun x D (j + 1)) W := by
  let r := gaussianExpIntegerRun x D j
  have hp1 := hw (gaussianIntegerMul r.power x).1 (by simp [gaussianExpIntegerWork, r])
  have hp2 := hw (gaussianIntegerMul r.power x).2 (by simp [gaussianExpIntegerWork, r])
  have hn1 := hw (gaussianIntegerScale ((j + 1) * D) (gaussianScalarAdd r.numerator r.power)).1
    (by simp [gaussianExpIntegerWork, r])
  have hn2 := hw (gaussianIntegerScale ((j + 1) * D) (gaussianScalarAdd r.numerator r.power)).2
    (by simp [gaussianExpIntegerWork, r])
  have hd := hw (((j + 1) * D * r.denominator : ℕ) : ℤ)
    (by simp [gaussianExpIntegerWork, r])
  simpa only [GaussianExpStateBits, GaussianScalarBits, gaussianExpIntegerRun,
    Int.natAbs_natCast, r] using And.intro (And.intro hp1 hp2) (And.intro (And.intro hn1 hn2) hd)

/-- The final Taylor state is already paid/audited by its last executed step. -/
theorem gaussian_exp_open_audit_final (x : GaussianDyadicScalar) (D n W : ℕ) (hn : 0 < n)
    (hw : ∀ i : ℕ, i < n → ∀ z ∈ gaussianExpIntegerWork x D i, z.natAbs.size ≤ W) :
    GaussianExpStateBits (gaussianExpIntegerRun x D n) W := by
  cases n with
  | zero => omega
  | succ j => exact exp_state_after_audited_step x D j W (hw j (by omega))

/-- Extend the old strict-step predicate only in the proof. The unused next
step costs a constant-factor word allowance, not an extra executed loop. -/
theorem gaussian_exp_open_audit_closed (x : GaussianDyadicScalar) (D n W : ℕ) (hn : 0 < n)
    (hw : ∀ i : ℕ, i < n → ∀ z ∈ gaussianExpIntegerWork x D i, z.natAbs.size ≤ W) :
    ∀ i : ℕ, i ≤ n → ∀ z ∈ gaussianExpIntegerWork x D i,
      z.natAbs.size ≤ 3 * W + (n + 1).size + 2 := by
  have h0 := hw 0 hn
  have hx : GaussianScalarBits x W :=
    ⟨h0 x.1 (by simp [gaussianExpIntegerWork]), h0 x.2 (by simp [gaussianExpIntegerWork])⟩
  have hD : D.size ≤ W := by
    simpa only [Int.natAbs_natCast] using h0 (D : ℤ) (by simp [gaussianExpIntegerWork])
  have hr := gaussian_exp_open_audit_final x D n W hn hw
  intro i hi z hz
  by_cases hlt : i < n
  · exact (hw i hlt z hz).trans (by omega)
  · have heq : i = n := by omega
    subst i
    have hs := (gaussian_exp_integer_step_bits x D n W W (n + 1).size W hx hD (le_refl _) hr).2 z hz
    omega

private theorem square_state_after_audited_step (x : GaussianIntegerFraction) (j W : ℕ)
    (hw : ∀ z ∈ gaussianIntegerSquareWork x j, z.natAbs.size ≤ W) :
    GaussianFractionBits (gaussianIntegerSquareRun x (j + 1)).value W := by
  let r := (gaussianIntegerSquareRun x j).value
  have h1 := hw (gaussianIntegerMul r.numerator r.numerator).1 (by simp [gaussianIntegerSquareWork, r])
  have h2 := hw (gaussianIntegerMul r.numerator r.numerator).2 (by simp [gaussianIntegerSquareWork, r])
  have hd := hw ((r.denominator * r.denominator : ℕ) : ℤ) (by simp [gaussianIntegerSquareWork, r])
  simpa only [GaussianFractionBits, GaussianScalarBits, gaussianIntegerSquareRun,
    Int.natAbs_natCast, r] using And.intro (And.intro h1 h2) hd

/-- The last executed square already exposes every final fraction field. -/
theorem gaussian_square_open_audit_final (x : GaussianIntegerFraction) (h W : ℕ) (hh : 0 < h)
    (hw : ∀ i : ℕ, i < h → ∀ z ∈ gaussianIntegerSquareWork x i, z.natAbs.size ≤ W) :
    GaussianFractionBits (gaussianIntegerSquareRun x h).value W := by
  cases h with
  | zero => omega
  | succ j => exact square_state_after_audited_step x j W (hw j (by omega))

/-- The endpoint-only extra square is a proof bound, never executed. -/
theorem gaussian_square_open_audit_closed (x : GaussianIntegerFraction) (h W : ℕ) (hh : 0 < h)
    (hw : ∀ i : ℕ, i < h → ∀ z ∈ gaussianIntegerSquareWork x i, z.natAbs.size ≤ W) :
    ∀ i : ℕ, i ≤ h → ∀ z ∈ gaussianIntegerSquareWork x i, z.natAbs.size ≤ 2 * W + 1 := by
  have hr := gaussian_square_open_audit_final x h W hh hw
  intro i hi z hz
  by_cases hlt : i < h
  · exact (hw i hlt z hz).trans (by omega)
  · have heq : i = h := by omega
    subst i
    exact (gaussian_integer_square_step_bits x h W hr).2 z hz

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
