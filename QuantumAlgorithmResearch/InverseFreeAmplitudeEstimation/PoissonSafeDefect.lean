import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonClockCompression
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonClockExecution
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Mathlib.Tactic.Ext
import Mathlib.Tactic.SplitIfs
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryComplexity.Amplification

/-! # Exact one-query defect on the no-wrap input domain

The gates below are the actual selected finite clocks, including their last
columns. The small opposite-sign defect is asserted only for two input states
whose amplitudes vanish whenever any table coordinate is the last column.
The states may be complex, entangled, and unnormalized. This input-domain
statement does not establish a query-prefix support invariant for a program.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

open Qatlib Matrix
open scoped BigOperators Classical

/-- Every table coordinate avoids the clock's last input column on the support. -/
def PoissonNoWrap {N n d : ℕ}
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N + 2)))) : Prop :=
  ∀ i a j, a j = Fin.last (N + 1) → psi (i, a) = 0

/-- The selected table coordinate is empty; a reference (`none`) contributes zero. -/
noncomputable def poissonEmptySelected {N n d : ℕ}
    (select : Fin d → Option (Fin n)) :
    Matrix (Fin d × (Fin n → Fin (N + 2)))
      (Fin d × (Fin n → Fin (N + 2))) ℂ :=
  Matrix.diagonal (fun x => match select x.1 with
    | none => 0
    | some j => if x.2 j = 0 then 1 else 0)

/-- Selection of an empty coordinate is an orthogonal projector, also in empty dimensions. -/
theorem poisson_empty_selected_projector {N n d : ℕ}
    (select : Fin d → Option (Fin n)) :
    IsOrthogonalProjector (poissonEmptySelected (N := N) select) := by
  refine ⟨?_, ?_⟩
  · change poissonEmptySelected (N := N) select * poissonEmptySelected select = poissonEmptySelected select
    unfold poissonEmptySelected
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    cases h : select x.1 with
    | none => simp
    | some j => dsimp only; split_ifs <;> simp
  · change (poissonEmptySelected (N := N) select).conjTranspose = _
    unfold poissonEmptySelected
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext x
    simp only [Pi.star_apply]
    cases h : select x.1 with
    | none => simp
    | some j => dsimp only; split_ifs <;> simp

/-- A scalar-clock Gram entry is the small defect when both input columns are safe.
No statement about unrestricted last-column entries is made. -/
theorem poissonClock_safe_cross_entry {N : ℕ}
    (rho : ℝ) (h0 : 0 ≤ rho) (h1 : rho ≤ 1)
    (a b : Fin (N + 2))
    (ha : a ≠ Fin.last (N + 1)) (hb : b ≠ Fin.last (N + 1)) :
    ((poissonClock N (-rho)).conjTranspose * poissonClock N rho) a b =
      ((1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ) -
        (2 * (rho : ℂ) ^ 2) •
          Matrix.diagonal (fun k : Fin (N + 2) => if k = 0 then (1 : ℂ) else 0) : Matrix (Fin (N+2)) (Fin (N+2)) ℂ) a b := by
  rcases Fin.eq_castSucc_or_eq_last a with ⟨a, rfl⟩ | rfl
  · rcases Fin.eq_castSucc_or_eq_last b with ⟨b, rfl⟩ | rfl
    · have h := congrArg
        (fun M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ => M a b)
        (poissonClock_safe_cross N rho h0 h1)
      rw [poissonClock_embed, poissonClock_embed] at h
      have he :
          ((poissonClock N (-rho)).conjTranspose * poissonClock N rho)
            a.castSucc b.castSucc =
          (if a = b then 1 else 0) -
            (2 * (rho : ℂ) ^ 2) *
              (if a.val = 0 ∧ b.val = 0 then 1 else 0) := by
        simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply,
          poissonClock_restrict, Matrix.sub_apply, Matrix.one_apply,
          Matrix.smul_apply, smul_eq_mul, emptyCounterProjector] using h
      rw [he]
      by_cases hab : a = b
      · subst b
        by_cases hz : a = 0
        · subst a
          simp [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
            Matrix.diagonal_apply]
        · have hv : a.val ≠ 0 := fun hh => hz (Fin.ext hh)
          have hc : a.castSucc ≠ 0 := by
            intro hh
            apply hv
            exact congrArg (fun x : Fin (N+2) => x.val) hh
          simp [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
            Matrix.diagonal_apply, hz, hv, hc]
      · have hab' : a.castSucc ≠ b.castSucc := by
          intro hh
          apply hab
          apply Fin.ext
          exact congrArg (fun x : Fin (N+2) => x.val) hh
        have hz : ¬ (a.val = 0 ∧ b.val = 0) := by
          intro hzero
          exact hab (Fin.ext (hzero.1.trans hzero.2.symm))
        simp only [if_neg hab, if_neg hz, mul_zero, sub_zero]
        simp [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
          Matrix.diagonal_apply, hab']
    · exact False.elim (hb rfl)
  · exact False.elim (ha rfl)

/-! The factor-gate algebra in `ParallelCopies` is private. These local bridges
use its literal entry definition, without assuming a tensor-product input state. -/

private theorem defect_factor_apply {m n : ℕ} (j : Fin n)
    (U : Matrix (Fin m) (Fin m) ℂ) (a b : Fin n → Fin m) :
    FactorGate j U a b =
      if (∀ k, k ≠ j → a k = b k) then U (a j) (b j) else 0 := by
  by_cases h : ∀ k, k ≠ j → a k = b k
  · simp [FactorGate, h]
  · simp [FactorGate, h]

private theorem defect_sum_factor {m n : ℕ} (j : Fin n) (a : Fin n → Fin m)
    (F : (Fin n → Fin m) → ℂ) :
    (∑ b : Fin n → Fin m, if (∀ k, k ≠ j → a k = b k) then F b else 0) =
      ∑ v : Fin m, F (Function.update a j v) := by
  have hinj : ∀ v w : Fin m,
      Function.update a j v = Function.update a j w → v = w := by
    intro v w h
    have he := congrFun h j
    rwa [Function.update_self, Function.update_self] at he
  have hzero : ∀ b ∈ (Finset.univ : Finset (Fin n → Fin m)),
      b ∉ Finset.univ.image (fun v => Function.update a j v) →
      (if (∀ k, k ≠ j → a k = b k) then F b else 0) = 0 := by
    intro b _ hb
    refine if_neg (fun hoff => hb ?_)
    have hupd : Function.update a j (b j) = b := by
      funext k
      by_cases hk : k = j
      · subst k
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne hk (b j) a]
        exact hoff k hk
    rw [← hupd]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (b j))
  rw [← Finset.sum_subset (Finset.subset_univ _) hzero,
    Finset.sum_image (fun v _ w _ h => hinj v w h)]
  apply Finset.sum_congr rfl
  intro v _
  apply if_pos
  intro k hk
  exact (Function.update_of_ne hk v a).symm

private theorem defect_factor_conjTranspose {m n : ℕ} (j : Fin n)
    (U : Matrix (Fin m) (Fin m) ℂ) :
    (FactorGate j U).conjTranspose = FactorGate j U.conjTranspose := by
  ext a b
  by_cases h : ∀ k, k ≠ j → b k = a k
  · simp only [defect_factor_apply, Matrix.conjTranspose_apply, if_pos h]
    rw [if_pos fun k hk => (h k hk).symm]
  · simp only [defect_factor_apply, Matrix.conjTranspose_apply, if_neg h, star_zero]
    rw [if_neg fun hoff => h fun k hk => (hoff k hk).symm]

private theorem defect_factor_mul {m n : ℕ} (j : Fin n)
    (U V : Matrix (Fin m) (Fin m) ℂ) :
    FactorGate j U * FactorGate j V = FactorGate j (U * V) := by
  ext a b
  simp only [defect_factor_apply, Matrix.mul_apply]
  by_cases h : ∀ k, k ≠ j → a k = b k
  · rw [if_pos h]
    have hterm (c : Fin n → Fin m) :
        (if (∀ k, k ≠ j → a k = c k) then U (a j) (c j) else 0) *
          (if (∀ k, k ≠ j → c k = b k) then V (c j) (b j) else 0) =
        if (∀ k, k ≠ j → a k = c k) then U (a j) (c j) * V (c j) (b j)
          else 0 := by
      by_cases hac : ∀ k, k ≠ j → a k = c k
      · simp only [if_pos hac, if_pos fun k hk => (hac k hk).symm.trans (h k hk)]
      · simp only [if_neg hac, zero_mul]
    rw [Finset.sum_congr rfl fun c _ => hterm c,
      defect_sum_factor j a (fun c => U (a j) (c j) * V (c j) (b j))]
    exact Finset.sum_congr rfl fun v _ => by rw [Function.update_self]
  · rw [if_neg h]
    have hterm (c : Fin n → Fin m) :
        (if (∀ k, k ≠ j → a k = c k) then U (a j) (c j) else 0) *
          (if (∀ k, k ≠ j → c k = b k) then V (c j) (b j) else 0) = 0 := by
      by_cases hac : ∀ k, k ≠ j → a k = c k
      · rw [if_pos hac, if_neg ?_, mul_zero]
        intro hcb
        exact h fun k hk => (hac k hk).trans (hcb k hk)
      · rw [if_neg hac, zero_mul]
    simp [hterm]

private theorem defect_factor_cross_entry {N n : ℕ}
    (rho : ℝ) (h0 : 0 ≤ rho) (h1 : rho ≤ 1) (j : Fin n)
    (a b : Fin n → Fin (N + 2))
    (ha : a j ≠ Fin.last (N + 1)) (hb : b j ≠ Fin.last (N + 1)) :
    ((FactorGate j (poissonClock N (-rho))).conjTranspose *
      FactorGate j (poissonClock N rho)) a b =
    ((1 : Matrix (Fin n → Fin (N + 2)) (Fin n → Fin (N + 2)) ℂ) -
      (2 * (rho : ℂ) ^ 2) •
        Matrix.diagonal (fun c : Fin n → Fin (N + 2) => if c j = 0 then (1 : ℂ) else 0) : Matrix (Fin n → Fin (N+2)) (Fin n → Fin (N+2)) ℂ)
      a b := by
  rw [defect_factor_conjTranspose, defect_factor_mul]
  by_cases hab : a = b
  · subst b
    rw [defect_factor_apply, if_pos (fun _ _ => rfl),
      poissonClock_safe_cross_entry rho h0 h1 (a j) (a j) ha ha]
    simp [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.diagonal_apply]
  · simp only [Matrix.sub_apply, Matrix.one_apply, if_neg hab, Matrix.smul_apply,
      Matrix.diagonal_apply, smul_zero, sub_zero]
    rw [defect_factor_apply]
    by_cases hoff : ∀ k, k ≠ j → a k = b k
    · have hj : a j ≠ b j := by
        intro he
        apply hab
        funext k
        by_cases hk : k = j
        · subst k
          exact he
        · exact hoff k hk
      rw [if_pos hoff, poissonClock_safe_cross_entry rho h0 h1 (a j) (b j) ha hb]
      simp [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.diagonal_apply, hj]
    · rw [if_neg hoff]

private theorem defect_selected_cross_entry {N n d : ℕ}
    (rho : ℝ) (h0 : 0 ≤ rho) (h1 : rho ≤ 1)
    (select : Fin d → Option (Fin n))
    (x y : Fin d × (Fin n → Fin (N + 2)))
    (hx : ∀ j, x.2 j ≠ Fin.last (N + 1))
    (hy : ∀ j, y.2 j ≠ Fin.last (N + 1)) :
    ((poissonSelectedClock select (poissonClock N (-rho))).conjTranspose *
      poissonSelectedClock select (poissonClock N rho)) x y =
    ((1 : Matrix (Fin d × (Fin n → Fin (N + 2)))
      (Fin d × (Fin n → Fin (N + 2))) ℂ) -
        (2 * (rho : ℂ) ^ 2) • poissonEmptySelected (N := N) select) x y := by
  rcases x with ⟨i, a⟩
  rcases y with ⟨k, b⟩
  have hblock :
      ((poissonSelectedClock select (poissonClock N (-rho))).conjTranspose *
        poissonSelectedClock select (poissonClock N rho)) (i, a) (k, b) =
      if i = k then
        ((poissonSelectorAction (poissonClock N (-rho)) (select i)).conjTranspose *
          poissonSelectorAction (poissonClock N rho) (select i)) a b else 0 := by
    by_cases hik : i = k
    · subst k
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, poissonSelectedClock,
        Fintype.sum_prod_type, ite_mul, mul_ite]
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, poissonSelectedClock,
        Fintype.sum_prod_type, hik, Ne.symm hik, ite_mul, mul_ite]
  rw [hblock]
  by_cases hik : i = k
  · subst k
    simp only [if_pos rfl]
    cases hs : select i with
    | none =>
      simp [poissonSelectorAction, hs, poissonEmptySelected, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, Prod.mk.injEq]
    | some j =>
      have he := defect_factor_cross_entry rho h0 h1 j a b (hx j) (hy j)
      simpa [poissonSelectorAction, hs, poissonEmptySelected, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, Prod.mk.injEq] using he
  · simp [hik, poissonEmptySelected, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.diagonal_apply, Prod.mk.injEq]

/-- Exact cross defect for one application of the actual selected multi-clock.
Both support hypotheses concern the input amplitudes; no normalization is needed. -/
theorem poisson_selected_safe_inner {N n d : ℕ}
    (rho : ℝ) (h0 : 0 ≤ rho) (h1 : rho ≤ 1)
    (select : Fin d → Option (Fin n))
    (psi phi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N + 2))))
    (hpsi : PoissonNoWrap psi) (hphi : PoissonNoWrap phi) :
    Qatlib.Foundations.PureStateMath.Inner (ApplyGate (poissonSelectedClock select (poissonClock N (-rho))) psi)
      (ApplyGate (poissonSelectedClock select (poissonClock N rho)) phi) =
    Qatlib.Foundations.PureStateMath.Inner psi phi - (2 * (rho : ℂ) ^ 2) *
      Qatlib.Foundations.PureStateMath.Inner psi (ApplyGate (poissonEmptySelected (N := N) select) phi) := by
  have hadjoint :
      Qatlib.Foundations.PureStateMath.Inner (ApplyGate (poissonSelectedClock select (poissonClock N (-rho))) psi)
        (ApplyGate (poissonSelectedClock select (poissonClock N rho)) phi) =
      Qatlib.Foundations.PureStateMath.Inner psi (ApplyGate
        ((poissonSelectedClock select (poissonClock N (-rho))).conjTranspose *
          poissonSelectedClock select (poissonClock N rho)) phi) := by
    simp only [Qatlib.Foundations.PureStateMath.Inner, ApplyGate]
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.dotProduct_mulVec]
  rw [hadjoint]
  have hrestricted :
      Qatlib.Foundations.PureStateMath.Inner psi (ApplyGate
        ((poissonSelectedClock select (poissonClock N (-rho))).conjTranspose *
          poissonSelectedClock select (poissonClock N rho)) phi) =
      Qatlib.Foundations.PureStateMath.Inner psi (ApplyGate
        ((1 : Matrix (Fin d × (Fin n → Fin (N + 2)))
          (Fin d × (Fin n → Fin (N + 2))) ℂ) -
            (2 * (rho : ℂ) ^ 2) • poissonEmptySelected (N := N) select) phi) := by
    simp only [Qatlib.Foundations.PureStateMath.Inner, ApplyGate, Matrix.mulVec, dotProduct, Pi.star_apply]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : ∃ j, x.2 j = Fin.last (N + 1)
    · obtain ⟨j, hj⟩ := hx
      simp only [hpsi x.1 x.2 j hj, star_zero, zero_mul]
    · have hx' : ∀ j, x.2 j ≠ Fin.last (N + 1) := by
        intro j hj
        exact hx ⟨j, hj⟩
      apply congrArg (fun z : ℂ => star (psi x) * z)
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : ∃ j, y.2 j = Fin.last (N + 1)
      · obtain ⟨j, hj⟩ := hy
        simp only [hphi y.1 y.2 j hj, mul_zero]
      · have hy' : ∀ j, y.2 j ≠ Fin.last (N + 1) := by
          intro j hj
          exact hy ⟨j, hj⟩
        rw [defect_selected_cross_entry rho h0 h1 select x y hx' hy']
  rw [hrestricted]
  simp only [Qatlib.Foundations.PureStateMath.Inner, ApplyGate, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
