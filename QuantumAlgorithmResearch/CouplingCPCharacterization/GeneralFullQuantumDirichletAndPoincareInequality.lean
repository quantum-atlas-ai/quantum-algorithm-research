import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralFullQuantumKMSOrthogonalDecompositionAndContraction
set_option backward.isDefEq.respectTransparency false
/-!
# Full-operator quantum Dirichlet energy, off-diagonal coherence dissipation orthogonal decomposition, and full-operator quantum Poincaré inequalities

This module develops the multi-step full-operator quantum Dirichlet energy calculus,
orthogonal diagonal/coherence dissipation splitting, reversible $2t$-step energy-drop
identity, $\gamma$-damped block-decoupled quantum Dirichlet energy, and full-operator
quantum Poincaré inequalities for `refreshSource` and `lazyRefreshSource`:
1. **Off-Diagonal Coherence Dirichlet Dissipation & Full-Operator Quantum Dirichlet Energy**:
   - Defines the $\gamma$-damped block-decoupled quantum lift `dampedDecoupledLift S π γ`
     and the diagonal-projecting quantum lift `diagWeightedLift S π = dampedDecoupledLift S π 0`.
   - Defines `offDiagCoherenceDirichlet S π t A` and `fullQuantumDirichletEnergy S π t A`.
   - Proves base evaluations at $t = 0$, exact coherence dissipation `= frobNormSq (offDiagPart A)`
     for $1 \le t$, non-negativity, monotonicity, the orthogonal decomposition
     `fullQuantumDirichletEnergy_orthogonal_decomp`, and compatibility with `diagObservable`.
2. **Reversible $2t$-Step Total Centered Quantum Energy Relaxation Identity & Monotonicity**:
   - Under `S.DetailedBalanced π.prob`, proves
     `fullQuantumDirichletEnergy_two_mul_eq_totalCenteredQuantumEnergy_diff`:
     `fullQuantumDirichletEnergy S π (2 * t) A = totalCenteredQuantumEnergy π.prob A - totalCenteredQuantumEnergy π.prob (((diagWeightedLift S π)^[t]) A)`.
   - Deduces non-negativity, upper bound by `totalCenteredQuantumEnergy π.prob A`, and
     monotonicity in $t$.
3. **$\gamma$-Damped Decoupled Quantum Dirichlet Energy (`decoupledFullQuantumDirichlet`)**:
   - Defines `decoupledFullQuantumDirichlet S π γ t A` and proves the closed-form decomposition
     `quantumDiagDirichletEnergy S π.prob t A + (1 - γ ^ t) * frobNormSq (offDiagPart A)`,
     specialization at $\gamma = 0$, and $2t$-step non-negativity under `γ ^ (2 * t) ≤ 1`.
4. **Full-Operator Quantum Poincaré Inequalities for `refreshSource` and `lazyRefreshSource`**:
   - Proves 1-step and $2t$-step full-operator quantum Poincaré inequalities lower-bounding
     `fullQuantumDirichletEnergy` by `totalCenteredQuantumEnergy π.prob A`.
5. **Cesàro Full-Operator Quantum Dirichlet Energy & Master Synthesis**:
   - Defines `cesaroFullQuantumDirichletEnergy` and proves its exact Cesàro time-average
     decomposition `cesaroFullQuantumDirichletEnergy_eq_cesaro_fullQuantumDirichletEnergy`,
     packaging all results into `general_full_quantum_dirichlet_and_poincare_inequality_synthesis`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder


variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ## 1. Off-Diagonal Coherence Dirichlet Dissipation & Full-Operator Quantum Dirichlet Energy -/

/-- The $\gamma$-damped block-decoupled quantum channel lift
`dampedDecoupledLift S π γ A = diagPart (weightedLift S π A) + (γ : ℂ) • offDiagPart A`. -/
noncomputable def dampedDecoupledLift
    (S : CouplingSource Ω) (π : StationaryLaw S) (γ : ℝ) (A : Matrix Ω Ω ℂ) :
    Matrix Ω Ω ℂ :=
  diagPart (weightedLift S π A) + (γ : ℂ) • offDiagPart A

/-- The diagonal-projecting quantum channel lift `diagWeightedLift S π = dampedDecoupledLift S π 0`. -/
noncomputable def diagWeightedLift
    (S : CouplingSource Ω) (π : StationaryLaw S) (A : Matrix Ω Ω ℂ) :
    Matrix Ω Ω ℂ :=
  dampedDecoupledLift S π 0 A

/-- Exact $t$-step iterate formula for `dampedDecoupledLift S π γ`:
`((dampedDecoupledLift S π γ)^[t]) A = diagPart (((weightedLift S π)^[t]) A) + ((γ ^ t : ℝ) : ℂ) • offDiagPart A`. -/
theorem dampedDecoupledLift_iter_apply
    (S : CouplingSource Ω) (π : StationaryLaw S) (γ : ℝ) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    ((dampedDecoupledLift S π γ)^[t]) A =
      diagPart (((weightedLift S π)^[t]) A) +
        ((γ ^ t : ℝ) : ℂ) • offDiagPart A := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold dampedDecoupledLift
    have hdiag :
        diagPart (weightedLift S π
          (diagPart (((weightedLift S π)^[t]) A) + ((γ ^ t : ℝ) : ℂ) • offDiagPart A)) =
          diagPart (((weightedLift S π)^[t + 1]) A) := by
      rw [weightedLift_add, weightedLift_smul, diagPart_add, diagPart_smul,
        diagPart_weightedLift_offDiagPart_eq_zero, smul_zero, add_zero,
        ← diagPart_weightedLift_eq_diagPart_weightedLift_diagPart,
        ← Function.iterate_succ_apply' (weightedLift S π) t A]
    have hoff :
        (γ : ℂ) • offDiagPart
          (diagPart (((weightedLift S π)^[t]) A) + ((γ ^ t : ℝ) : ℂ) • offDiagPart A) =
          ((γ ^ (t + 1) : ℝ) : ℂ) • offDiagPart A := by
      rw [offDiagPart_add, offDiagPart_diagPart, zero_add,
        offDiagPart_smul, offDiagPart_idem, smul_smul,
        ← Complex.ofReal_mul, ← pow_succ']
    rw [hdiag, hoff]

@[simp] theorem realDiag_dampedDecoupledLift_iter
    (S : CouplingSource Ω) (π : StationaryLaw S) (γ : ℝ) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    realDiag π.prob (((dampedDecoupledLift S π γ)^[t]) A) =
      realDiag π.prob (((weightedLift S π)^[t]) A) := by
  rw [← realDiag_diagPart, dampedDecoupledLift_iter_apply, diagPart_add,
    diagPart_idem, diagPart_smul, diagPart_offDiagPart, smul_zero, add_zero,
    realDiag_diagPart]

@[simp] theorem offDiagPart_dampedDecoupledLift_iter
    (S : CouplingSource Ω) (π : StationaryLaw S) (γ : ℝ) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    offDiagPart (((dampedDecoupledLift S π γ)^[t]) A) =
      ((γ ^ t : ℝ) : ℂ) • offDiagPart A := by
  rw [dampedDecoupledLift_iter_apply, offDiagPart_add, offDiagPart_diagPart,
    zero_add, offDiagPart_smul, offDiagPart_idem]

@[simp] theorem realDiag_diagWeightedLift_iter
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    realDiag π.prob (((diagWeightedLift S π)^[t]) A) =
      realDiag π.prob (((weightedLift S π)^[t]) A) :=
  realDiag_dampedDecoupledLift_iter S π 0 t A

@[simp] theorem offDiagFrobInner_dampedDecoupledLift_iter
    (S : CouplingSource Ω) (π : StationaryLaw S) (γ : ℝ) (t : ℕ)
    (A B : Matrix Ω Ω ℂ) :
    offDiagFrobInner (((dampedDecoupledLift S π γ)^[t]) A) B =
      γ ^ t * offDiagFrobInner A B := by
  rw [← offDiagFrobInner_offDiagPart_left (((dampedDecoupledLift S π γ)^[t]) A) B,
    offDiagPart_dampedDecoupledLift_iter]
  unfold offDiagFrobInner
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [offDiagPart_smul, offDiagPart_idem, Matrix.smul_apply, smul_eq_mul,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

/-- The $t$-step off-diagonal coherence Dirichlet dissipation:
`offDiagCoherenceDirichlet S π t A = offDiagFrobInner A A - offDiagFrobInner (((diagWeightedLift S π)^[t]) A) A`. -/
noncomputable def offDiagCoherenceDirichlet
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) : ℝ :=
  offDiagFrobInner A A - offDiagFrobInner (((diagWeightedLift S π)^[t]) A) A

/-- The $t$-step full-operator quantum Dirichlet energy:
`fullQuantumDirichletEnergy S π t A = fullKMSCoherenceInner π.prob A A - fullKMSCoherenceInner π.prob (((diagWeightedLift S π)^[t]) A) A`. -/
noncomputable def fullQuantumDirichletEnergy
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) : ℝ :=
  fullKMSCoherenceInner π.prob A A -
    fullKMSCoherenceInner π.prob (((diagWeightedLift S π)^[t]) A) A

/-- Closed-form expression for `offDiagCoherenceDirichlet`:
`offDiagCoherenceDirichlet S π t A = (1 - 0 ^ t) * frobNormSq (offDiagPart A)`. -/
theorem offDiagCoherenceDirichlet_eq
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    offDiagCoherenceDirichlet S π t A =
      (1 - (0 : ℝ) ^ t) * frobNormSq (offDiagPart A) := by
  unfold offDiagCoherenceDirichlet diagWeightedLift
  rw [offDiagFrobInner_dampedDecoupledLift_iter,
    offDiagFrobInner_self_eq_frobNormSq_offDiagPart]
  ring

/-- At $t = 0$, `offDiagCoherenceDirichlet S π 0 A = 0`. -/
@[simp] theorem offDiagCoherenceDirichlet_zero
    (S : CouplingSource Ω) (π : StationaryLaw S) (A : Matrix Ω Ω ℂ) :
    offDiagCoherenceDirichlet S π 0 A = 0 := by
  rw [offDiagCoherenceDirichlet_eq]
  simp

/-- For $1 \le t$, `offDiagCoherenceDirichlet S π t A = frobNormSq (offDiagPart A)`. -/
theorem offDiagCoherenceDirichlet_of_pos
    (S : CouplingSource Ω) (π : StationaryLaw S) {t : ℕ} (ht : 1 ≤ t)
    (A : Matrix Ω Ω ℂ) :
    offDiagCoherenceDirichlet S π t A = frobNormSq (offDiagPart A) := by
  rw [offDiagCoherenceDirichlet_eq, zero_pow (Nat.one_le_iff_ne_zero.mp ht),
    sub_zero, one_mul]

/-- Non-negativity of `offDiagCoherenceDirichlet S π t A` for all $t \in \mathbb{N}$. -/
theorem offDiagCoherenceDirichlet_nonneg
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    0 ≤ offDiagCoherenceDirichlet S π t A := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · rw [offDiagCoherenceDirichlet_of_pos S π ht A]
    exact frobeniusNormSq_nonneg (offDiagPart A)

/-- Monotonicity of `offDiagCoherenceDirichlet S π t A` in $t \in \mathbb{N}$. -/
theorem offDiagCoherenceDirichlet_mono
    (S : CouplingSource Ω) (π : StationaryLaw S) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (A : Matrix Ω Ω ℂ) :
    offDiagCoherenceDirichlet S π t₁ A ≤ offDiagCoherenceDirichlet S π t₂ A := by
  rcases Nat.eq_zero_or_pos t₁ with rfl | ht₁
  · rw [offDiagCoherenceDirichlet_zero]
    exact offDiagCoherenceDirichlet_nonneg S π t₂ A
  · have ht₂ : 1 ≤ t₂ := le_trans ht₁ ht
    rw [offDiagCoherenceDirichlet_of_pos S π ht₁ A,
      offDiagCoherenceDirichlet_of_pos S π ht₂ A]

/-- At $t = 0$, `fullQuantumDirichletEnergy S π 0 A = 0`. -/
@[simp] theorem fullQuantumDirichletEnergy_zero
    (S : CouplingSource Ω) (π : StationaryLaw S) (A : Matrix Ω Ω ℂ) :
    fullQuantumDirichletEnergy S π 0 A = 0 := by
  unfold fullQuantumDirichletEnergy
  simp

/-- Orthogonal decomposition of `fullQuantumDirichletEnergy` into
`quantumDiagDirichletEnergy` and `offDiagCoherenceDirichlet`. -/
theorem fullQuantumDirichletEnergy_orthogonal_decomp
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    fullQuantumDirichletEnergy S π t A =
      quantumDiagDirichletEnergy S π.prob t A +
        offDiagCoherenceDirichlet S π t A := by
  unfold fullQuantumDirichletEnergy offDiagCoherenceDirichlet fullKMSCoherenceInner
  rw [quantumDiagDirichletEnergy_eq_kmsDiagInner_sub]
  have hdiag :
      kmsDiagInner π.prob (((diagWeightedLift S π)^[t]) A) A =
        kmsDiagInner π.prob A (((weightedLift S π)^[t]) A) := by
    rw [kmsDiagInner_comm]
    unfold kmsDiagInner
    rw [realDiag_diagWeightedLift_iter]
  rw [hdiag]
  ring

/-- For $1 \le t$, `fullQuantumDirichletEnergy S π t A = quantumDiagDirichletEnergy S π.prob t A + frobNormSq (offDiagPart A)`. -/
theorem fullQuantumDirichletEnergy_of_pos
    (S : CouplingSource Ω) (π : StationaryLaw S) {t : ℕ} (ht : 1 ≤ t)
    (A : Matrix Ω Ω ℂ) :
    fullQuantumDirichletEnergy S π t A =
      quantumDiagDirichletEnergy S π.prob t A + frobNormSq (offDiagPart A) := by
  rw [fullQuantumDirichletEnergy_orthogonal_decomp,
    offDiagCoherenceDirichlet_of_pos S π ht A]

/-- On an embedded classical observable `diagObservable π.prob f`,
`fullQuantumDirichletEnergy` coincides with `iterDirichletEnergy S π.prob t f`. -/
@[simp] theorem fullQuantumDirichletEnergy_diagObservable
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (f : Ω → ℝ) :
    fullQuantumDirichletEnergy S π t (diagObservable π.prob f) =
      iterDirichletEnergy S π.prob t f := by
  rw [fullQuantumDirichletEnergy_orthogonal_decomp,
    quantumDiagDirichletEnergy_diagObservable S π.positive t f,
    offDiagCoherenceDirichlet_eq, offDiagPart_diagObservable]
  have hzero : frobNormSq (0 : Matrix Ω Ω ℂ) = 0 := by
    unfold frobNormSq frobeniusNormSq
    simp
  rw [hzero, mul_zero, add_zero]

/-! ## 2. Reversible $2t$-Step Total Centered Quantum Energy Relaxation Identity & Monotonicity -/

/-- Under `S.DetailedBalanced π.prob`, the $2t$-step full-operator quantum Dirichlet energy
equals the $t$-step drop in `totalCenteredQuantumEnergy` along `diagWeightedLift S π`:
`fullQuantumDirichletEnergy S π (2 * t) A = totalCenteredQuantumEnergy π.prob A - totalCenteredQuantumEnergy π.prob (((diagWeightedLift S π)^[t]) A)`. -/
theorem fullQuantumDirichletEnergy_two_mul_eq_totalCenteredQuantumEnergy_diff
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    fullQuantumDirichletEnergy S π (2 * t) A =
      totalCenteredQuantumEnergy π.prob A -
        totalCenteredQuantumEnergy π.prob (((diagWeightedLift S π)^[t]) A) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · have h2t : 1 ≤ 2 * t := by omega
    rw [fullQuantumDirichletEnergy_of_pos S π h2t A,
      quantumDiagDirichletEnergy_two_mul_eq_variance_diff S π hDB t A]
    unfold totalCenteredQuantumEnergy diagWeightedLift
    rw [realDiag_dampedDecoupledLift_iter, offDiagPart_dampedDecoupledLift_iter,
      zero_pow (Nat.one_le_iff_ne_zero.mp ht), Complex.ofReal_zero, zero_smul]
    have hzero : frobNormSq (0 : Matrix Ω Ω ℂ) = 0 := by
      unfold frobNormSq frobeniusNormSq
      simp
    rw [hzero]
    ring

/-- Under `S.DetailedBalanced π.prob`, `0 ≤ fullQuantumDirichletEnergy S π (2 * t) A`. -/
theorem fullQuantumDirichletEnergy_two_mul_nonneg
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    0 ≤ fullQuantumDirichletEnergy S π (2 * t) A := by
  rw [fullQuantumDirichletEnergy_orthogonal_decomp]
  exact add_nonneg
    (quantumDiagDirichletEnergy_two_mul_nonneg S π hDB t A)
    (offDiagCoherenceDirichlet_nonneg S π (2 * t) A)

/-- Under `S.DetailedBalanced π.prob`, `fullQuantumDirichletEnergy S π (2 * t) A ≤ totalCenteredQuantumEnergy π.prob A`. -/
theorem fullQuantumDirichletEnergy_two_mul_le_totalCenteredQuantumEnergy
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    fullQuantumDirichletEnergy S π (2 * t) A ≤
      totalCenteredQuantumEnergy π.prob A := by
  rw [fullQuantumDirichletEnergy_two_mul_eq_totalCenteredQuantumEnergy_diff S π hDB t A]
  have hnonneg :
      0 ≤ totalCenteredQuantumEnergy π.prob (((diagWeightedLift S π)^[t]) A) :=
    totalCenteredQuantumEnergy_nonneg (fun x => le_of_lt (π.positive x)) _
  linarith

/-- Monotonicity of `fullQuantumDirichletEnergy S π (2 * t) A` in $t$ under `S.DetailedBalanced π.prob`. -/
theorem fullQuantumDirichletEnergy_two_mul_mono
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (A : Matrix Ω Ω ℂ) :
    fullQuantumDirichletEnergy S π (2 * t₁) A ≤
      fullQuantumDirichletEnergy S π (2 * t₂) A := by
  rw [fullQuantumDirichletEnergy_orthogonal_decomp,
    fullQuantumDirichletEnergy_orthogonal_decomp]
  exact add_le_add
    (quantumDiagDirichletEnergy_two_mul_mono S π hDB ht A)
    (offDiagCoherenceDirichlet_mono S π (Nat.mul_le_mul_left 2 ht) A)

/-! ## 3. $\gamma$-Damped Decoupled Quantum Lift Dirichlet Energy (`decoupledFullQuantumDirichlet`) -/

/-- The $t$-step full-operator quantum Dirichlet energy along `dampedDecoupledLift S π γ`. -/
noncomputable def decoupledFullQuantumDirichlet
    (S : CouplingSource Ω) (π : StationaryLaw S) (γ : ℝ) (t : ℕ) (A : Matrix Ω Ω ℂ) : ℝ :=
  fullKMSCoherenceInner π.prob A A -
    fullKMSCoherenceInner π.prob (((dampedDecoupledLift S π γ)^[t]) A) A

/-- Closed-form decomposition of `decoupledFullQuantumDirichlet`:
`decoupledFullQuantumDirichlet S π γ t A = quantumDiagDirichletEnergy S π.prob t A + (1 - γ ^ t) * frobNormSq (offDiagPart A)`. -/
theorem decoupledFullQuantumDirichlet_eq
    (S : CouplingSource Ω) (π : StationaryLaw S) (γ : ℝ) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    decoupledFullQuantumDirichlet S π γ t A =
      quantumDiagDirichletEnergy S π.prob t A +
        (1 - γ ^ t) * frobNormSq (offDiagPart A) := by
  unfold decoupledFullQuantumDirichlet fullKMSCoherenceInner
  rw [quantumDiagDirichletEnergy_eq_kmsDiagInner_sub,
    offDiagFrobInner_dampedDecoupledLift_iter,
    offDiagFrobInner_self_eq_frobNormSq_offDiagPart]
  have hdiag :
      kmsDiagInner π.prob (((dampedDecoupledLift S π γ)^[t]) A) A =
        kmsDiagInner π.prob A (((weightedLift S π)^[t]) A) := by
    rw [kmsDiagInner_comm]
    unfold kmsDiagInner
    rw [realDiag_dampedDecoupledLift_iter]
  rw [hdiag]
  ring

/-- At $\gamma = 0$, `decoupledFullQuantumDirichlet` coincides with `fullQuantumDirichletEnergy`. -/
@[simp] theorem decoupledFullQuantumDirichlet_zero_gamma
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    decoupledFullQuantumDirichlet S π 0 t A =
      fullQuantumDirichletEnergy S π t A := rfl

/-- Under `S.DetailedBalanced π.prob` and `γ ^ (2 * t) ≤ 1`,
`0 ≤ decoupledFullQuantumDirichlet S π γ (2 * t) A`. -/
theorem decoupledFullQuantumDirichlet_two_mul_nonneg
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) {γ : ℝ} {t : ℕ}
    (hγ : γ ^ (2 * t) ≤ 1) (A : Matrix Ω Ω ℂ) :
    0 ≤ decoupledFullQuantumDirichlet S π γ (2 * t) A := by
  rw [decoupledFullQuantumDirichlet_eq]
  exact add_nonneg
    (quantumDiagDirichletEnergy_two_mul_nonneg S π hDB t A)
    (mul_nonneg (sub_nonneg.mpr hγ) (frobeniusNormSq_nonneg (offDiagPart A)))

/-! ## 4. Full-Operator Quantum Poincaré Inequalities for `refreshSource` and `lazyRefreshSource` -/

/-- Unconditional 1-step full-operator quantum Poincaré inequality for `refreshSource`:
`α * totalCenteredQuantumEnergy π.prob A ≤ fullQuantumDirichletEnergy (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1) 1 A`. -/
theorem fullQuantumDirichletEnergy_one_RefreshSource_ge
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (A : Matrix Ω Ω ℂ) :
    α * totalCenteredQuantumEnergy π.prob A ≤
      fullQuantumDirichletEnergy (refreshSource S π α hα0 hα1)
        (refreshLaw S π α hα0 hα1) 1 A := by
  rw [fullQuantumDirichletEnergy_of_pos _ _ (le_refl 1) A]
  unfold totalCenteredQuantumEnergy quantumDiagDirichletEnergy
  have h1 :
      iterDirichletEnergy (refreshSource S π α hα0 hα1)
        (refreshLaw S π α hα0 hα1).prob 1 (realDiag (refreshLaw S π α hα0 hα1).prob A) =
      dirichletForm (refreshSource S π α hα0 hα1) π.prob (realDiag π.prob A) :=
    iterDirichletEnergy_one (refreshSource S π α hα0 hα1)
      (refreshLaw S π α hα0 hα1) (realDiag π.prob A)
  rw [h1]
  have hpoinc := poincare_inequality_refreshSource S π α hα0 hα1 (realDiag π.prob A)
  have hcoh : α * frobNormSq (offDiagPart A) ≤ 1 * frobNormSq (offDiagPart A) :=
    mul_le_mul_of_nonneg_right hα1 (frobeniusNormSq_nonneg (offDiagPart A))
  linarith

/-- Multi-step ($2t$-step) full-operator quantum Poincaré inequality for `refreshSource`
under `S.DetailedBalanced π.prob`:
`(1 - (1 - α) ^ (2 * t)) * totalCenteredQuantumEnergy π.prob A ≤ fullQuantumDirichletEnergy (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1) (2 * t) A`. -/
theorem fullQuantumDirichletEnergy_two_mul_RefreshSource_ge
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hDB : S.DetailedBalanced π.prob) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    (1 - (1 - α) ^ (2 * t)) * totalCenteredQuantumEnergy π.prob A ≤
      fullQuantumDirichletEnergy (refreshSource S π α hα0 hα1)
        (refreshLaw S π α hα0 hα1) (2 * t) A := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · have h2t : 1 ≤ 2 * t := by omega
    rw [fullQuantumDirichletEnergy_of_pos _ _ h2t A]
    unfold totalCenteredQuantumEnergy
    have hdiag :
        (1 - (1 - α) ^ (2 * t)) * stationaryVariance π.prob (realDiag π.prob A) ≤
          quantumDiagDirichletEnergy (refreshSource S π α hα0 hα1)
            (refreshLaw S π α hα0 hα1).prob (2 * t) A :=
      quantumDiagDirichletEnergy_two_mul_refreshSource_ge S π α hα0 hα1 hDB t A
    have hpow : 0 ≤ (1 - α) ^ (2 * t) := pow_nonneg (sub_nonneg.mpr hα1) (2 * t)
    have hle1 : 1 - (1 - α) ^ (2 * t) ≤ 1 := by linarith
    have hcoh :
        (1 - (1 - α) ^ (2 * t)) * frobNormSq (offDiagPart A) ≤
          1 * frobNormSq (offDiagPart A) :=
      mul_le_mul_of_nonneg_right hle1 (frobeniusNormSq_nonneg (offDiagPart A))
    linarith

/-- Unconditional 1-step full-operator quantum Poincaré inequality for `lazyRefreshSource`. -/
theorem fullQuantumDirichletEnergy_one_LazyRefreshSource_ge
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1) (A : Matrix Ω Ω ℂ) :
    α_ref * totalCenteredQuantumEnergy π.prob A ≤
      fullQuantumDirichletEnergy
        (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1)
        (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1) 1 A :=
  fullQuantumDirichletEnergy_one_RefreshSource_ge
    (lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0))
    (lazyLaw S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π)
    α_ref hr0 hr1 A

/-- Multi-step ($2t$-step) full-operator quantum Poincaré inequality for `lazyRefreshSource`
under `S.DetailedBalanced π.prob`. -/
theorem fullQuantumDirichletEnergy_two_mul_LazyRefreshSource_ge
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    (hDB : S.DetailedBalanced π.prob) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    (1 - (1 - α_ref) ^ (2 * t)) * totalCenteredQuantumEnergy π.prob A ≤
      fullQuantumDirichletEnergy
        (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1)
        (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1) (2 * t) A :=
  fullQuantumDirichletEnergy_two_mul_RefreshSource_ge
    (lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0))
    (lazyLaw S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π)
    α_ref hr0 hr1
    (detailedBalanced_lazySource (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) hDB)
    t A

/-! ## 5. Cesàro Full-Operator Quantum Dirichlet Energy & Master Synthesis -/

/-- Cesàro time-average of `diagWeightedLift S π`. -/
noncomputable def diagCesaroLift
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    Matrix Ω Ω ℂ :=
  (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • ∑ s ∈ Finset.range (t + 1), ((diagWeightedLift S π)^[s]) A

/-- The $t$-step Cesàro full-operator quantum Dirichlet energy:
`cesaroFullQuantumDirichletEnergy S π t A = fullKMSCoherenceInner π.prob A A - fullKMSCoherenceInner π.prob (diagCesaroLift S π t A) A`. -/
noncomputable def cesaroFullQuantumDirichletEnergy
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) : ℝ :=
  fullKMSCoherenceInner π.prob A A -
    fullKMSCoherenceInner π.prob (diagCesaroLift S π t A) A

/-- `cesaroFullQuantumDirichletEnergy` equals the $(t + 1)$-point Cesàro time-average of
`fullQuantumDirichletEnergy`. -/
theorem cesaroFullQuantumDirichletEnergy_eq_cesaro_fullQuantumDirichletEnergy
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    cesaroFullQuantumDirichletEnergy S π t A =
      (t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), fullQuantumDirichletEnergy S π s A := by
  unfold cesaroFullQuantumDirichletEnergy fullQuantumDirichletEnergy
  have hdiag :
      kmsDiagInner π.prob (diagCesaroLift S π t A) A =
        (t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1),
          kmsDiagInner π.prob (((diagWeightedLift S π)^[s]) A) A := by
    have hreal :
        realDiag π.prob (diagCesaroLift S π t A) =
          cesaroKernelAct S t (realDiag π.prob A) := by
      ext x
      have hfun (s : ℕ) :
          (((diagWeightedLift S π)^[s]) A x x).re / π.prob x =
            iterKernelAct S s (realDiag π.prob A) x := by
        have h1 := congr_fun (realDiag_diagWeightedLift_iter S π s A) x
        have h2 := congr_fun (realDiag_weightedLift_iter S π s A) x
        exact h1.trans h2
      dsimp [realDiag, diagCesaroLift, cesaroKernelAct]
      simp only [Matrix.sum_apply, Complex.re_ofReal_mul, Complex.re_sum]
      rw [mul_div_assoc, Finset.sum_div]
      congr 1
      apply Finset.sum_congr rfl
      intro s _
      exact hfun s
    unfold kmsDiagInner
    rw [hreal]
    simp_rw [realDiag_diagWeightedLift_iter, realDiag_weightedLift_iter]
    unfold stationaryInner cesaroKernelAct
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hoff :
      offDiagFrobInner (diagCesaroLift S π t A) A =
        (t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1),
          offDiagFrobInner (((diagWeightedLift S π)^[s]) A) A := by
    have hpart :
        offDiagPart (diagCesaroLift S π t A) =
          (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • offDiagPart A := by
      unfold diagCesaroLift
      rw [offDiagPart_smul]
      congr 1
      have hsum_mat :
          (∑ s ∈ Finset.range (t + 1), ((diagWeightedLift S π)^[s]) A) =
            A + ∑ s ∈ Finset.Ico 1 (t + 1),
              diagPart (((weightedLift S π)^[s]) A) := by
        rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_pos t),
          Finset.range_one, Finset.sum_singleton, Function.iterate_zero_apply]
        congr 1
        apply Finset.sum_congr rfl
        intro s hs
        have hs0 : s ≠ 0 := Nat.one_le_iff_ne_zero.mp (Finset.mem_Ico.mp hs).1
        unfold diagWeightedLift
        rw [dampedDecoupledLift_iter_apply, zero_pow hs0,
          Complex.ofReal_zero, zero_smul, add_zero]
      rw [hsum_mat, offDiagPart_add]
      have hzero_sum :
          offDiagPart (∑ s ∈ Finset.Ico 1 (t + 1),
            diagPart (((weightedLift S π)^[s]) A)) = 0 := by
        ext x y
        by_cases hxy : x = y <;> simp [offDiagPart, diagPart, Matrix.sum_apply, hxy]
      rw [hzero_sum, add_zero]
    rw [← offDiagFrobInner_offDiagPart_left (diagCesaroLift S π t A) A, hpart]
    have hsum :
        (∑ s ∈ Finset.range (t + 1),
          offDiagFrobInner (((diagWeightedLift S π)^[s]) A) A) =
          offDiagFrobInner A A := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro s _ hs0
        unfold diagWeightedLift
        rw [offDiagFrobInner_dampedDecoupledLift_iter, zero_pow hs0, zero_mul]
      · intro h0
        exact False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos t)))
    rw [hsum]
    unfold offDiagFrobInner
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [offDiagPart_smul, offDiagPart_idem, Matrix.smul_apply, smul_eq_mul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  have hinner :
      fullKMSCoherenceInner π.prob (diagCesaroLift S π t A) A =
        (t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1),
          fullKMSCoherenceInner π.prob (((diagWeightedLift S π)^[s]) A) A := by
    unfold fullKMSCoherenceInner
    rw [hdiag, hoff, ← mul_add, ← Finset.sum_add_distrib]
  have hne : (t : ℝ) + 1 ≠ 0 := by positivity
  have hmul : (t + 1 : ℝ)⁻¹ * ((t + 1 : ℕ) : ℝ) = 1 := by
    push_cast
    exact inv_mul_cancel₀ hne
  rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_sub, ← mul_assoc, hmul, one_mul]

/-- Master synthesis theorem bundling orthogonal diagonal/coherence Dirichlet splitting,
reversible $2t$-step energy drop, $\gamma$-damped decoupled Dirichlet energy,
1-step and $2t$-step full-operator quantum Poincaré inequalities for `refreshSource`,
and Cesàro full-operator quantum Dirichlet averaging. -/
theorem general_full_quantum_dirichlet_and_poincare_inequality_synthesis
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob)
    (α γ : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (A : Matrix Ω Ω ℂ) :
    (fullQuantumDirichletEnergy S π t₂ A =
       quantumDiagDirichletEnergy S π.prob t₂ A +
         offDiagCoherenceDirichlet S π t₂ A ∧
     decoupledFullQuantumDirichlet S π γ t₂ A =
       quantumDiagDirichletEnergy S π.prob t₂ A +
         (1 - γ ^ t₂) * frobNormSq (offDiagPart A) ∧
     cesaroFullQuantumDirichletEnergy S π t₂ A =
       (t₂ + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t₂ + 1),
         fullQuantumDirichletEnergy S π s A) ∧
    (fullQuantumDirichletEnergy S π (2 * t₂) A =
       totalCenteredQuantumEnergy π.prob A -
         totalCenteredQuantumEnergy π.prob (((diagWeightedLift S π)^[t₂]) A) ∧
     0 ≤ fullQuantumDirichletEnergy S π (2 * t₂) A ∧
     fullQuantumDirichletEnergy S π (2 * t₂) A ≤
       totalCenteredQuantumEnergy π.prob A ∧
     fullQuantumDirichletEnergy S π (2 * t₁) A ≤
       fullQuantumDirichletEnergy S π (2 * t₂) A) ∧
    (α * totalCenteredQuantumEnergy π.prob A ≤
       fullQuantumDirichletEnergy (refreshSource S π α hα0 hα1)
         (refreshLaw S π α hα0 hα1) 1 A ∧
     (1 - (1 - α) ^ (2 * t₂)) * totalCenteredQuantumEnergy π.prob A ≤
       fullQuantumDirichletEnergy (refreshSource S π α hα0 hα1)
         (refreshLaw S π α hα0 hα1) (2 * t₂) A) :=
  ⟨⟨fullQuantumDirichletEnergy_orthogonal_decomp S π t₂ A,
    decoupledFullQuantumDirichlet_eq S π γ t₂ A,
    cesaroFullQuantumDirichletEnergy_eq_cesaro_fullQuantumDirichletEnergy S π t₂ A⟩,
   ⟨fullQuantumDirichletEnergy_two_mul_eq_totalCenteredQuantumEnergy_diff S π hDB t₂ A,
    fullQuantumDirichletEnergy_two_mul_nonneg S π hDB t₂ A,
    fullQuantumDirichletEnergy_two_mul_le_totalCenteredQuantumEnergy S π hDB t₂ A,
    fullQuantumDirichletEnergy_two_mul_mono S π hDB ht A⟩,
   ⟨fullQuantumDirichletEnergy_one_RefreshSource_ge S π α hα0 hα1 A,
    fullQuantumDirichletEnergy_two_mul_RefreshSource_ge S π α hα0 hα1 hDB t₂ A⟩⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralFullQuantumDirichletAndPoincareInequality

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (dampedDecoupledLift
   diagWeightedLift
   dampedDecoupledLift_iter_apply
   realDiag_dampedDecoupledLift_iter
   offDiagPart_dampedDecoupledLift_iter
   realDiag_diagWeightedLift_iter
   offDiagFrobInner_dampedDecoupledLift_iter
   offDiagCoherenceDirichlet
   fullQuantumDirichletEnergy
   offDiagCoherenceDirichlet_eq
   offDiagCoherenceDirichlet_zero
   offDiagCoherenceDirichlet_of_pos
   offDiagCoherenceDirichlet_nonneg
   offDiagCoherenceDirichlet_mono
   fullQuantumDirichletEnergy_zero
   fullQuantumDirichletEnergy_orthogonal_decomp
   fullQuantumDirichletEnergy_of_pos
   fullQuantumDirichletEnergy_diagObservable
   fullQuantumDirichletEnergy_two_mul_eq_totalCenteredQuantumEnergy_diff
   fullQuantumDirichletEnergy_two_mul_nonneg
   fullQuantumDirichletEnergy_two_mul_le_totalCenteredQuantumEnergy
   fullQuantumDirichletEnergy_two_mul_mono
   decoupledFullQuantumDirichlet
   decoupledFullQuantumDirichlet_eq
   decoupledFullQuantumDirichlet_zero_gamma
   decoupledFullQuantumDirichlet_two_mul_nonneg
   fullQuantumDirichletEnergy_one_RefreshSource_ge
   fullQuantumDirichletEnergy_two_mul_RefreshSource_ge
   fullQuantumDirichletEnergy_one_LazyRefreshSource_ge
   fullQuantumDirichletEnergy_two_mul_LazyRefreshSource_ge
   diagCesaroLift
   cesaroFullQuantumDirichletEnergy
   cesaroFullQuantumDirichletEnergy_eq_cesaro_fullQuantumDirichletEnergy
   general_full_quantum_dirichlet_and_poincare_inequality_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralFullQuantumDirichletAndPoincareInequality

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (dampedDecoupledLift
   diagWeightedLift
   dampedDecoupledLift_iter_apply
   realDiag_dampedDecoupledLift_iter
   offDiagPart_dampedDecoupledLift_iter
   realDiag_diagWeightedLift_iter
   offDiagFrobInner_dampedDecoupledLift_iter
   offDiagCoherenceDirichlet
   fullQuantumDirichletEnergy
   offDiagCoherenceDirichlet_eq
   offDiagCoherenceDirichlet_zero
   offDiagCoherenceDirichlet_of_pos
   offDiagCoherenceDirichlet_nonneg
   offDiagCoherenceDirichlet_mono
   fullQuantumDirichletEnergy_zero
   fullQuantumDirichletEnergy_orthogonal_decomp
   fullQuantumDirichletEnergy_of_pos
   fullQuantumDirichletEnergy_diagObservable
   fullQuantumDirichletEnergy_two_mul_eq_totalCenteredQuantumEnergy_diff
   fullQuantumDirichletEnergy_two_mul_nonneg
   fullQuantumDirichletEnergy_two_mul_le_totalCenteredQuantumEnergy
   fullQuantumDirichletEnergy_two_mul_mono
   decoupledFullQuantumDirichlet
   decoupledFullQuantumDirichlet_eq
   decoupledFullQuantumDirichlet_zero_gamma
   decoupledFullQuantumDirichlet_two_mul_nonneg
   fullQuantumDirichletEnergy_one_RefreshSource_ge
   fullQuantumDirichletEnergy_two_mul_RefreshSource_ge
   fullQuantumDirichletEnergy_one_LazyRefreshSource_ge
   fullQuantumDirichletEnergy_two_mul_LazyRefreshSource_ge
   diagCesaroLift
   cesaroFullQuantumDirichletEnergy
   cesaroFullQuantumDirichletEnergy_eq_cesaro_fullQuantumDirichletEnergy
   general_full_quantum_dirichlet_and_poincare_inequality_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
