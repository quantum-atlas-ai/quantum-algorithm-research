import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelRetryReference
import Mathlib.Order.Interval.Finset.Fin
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Derived clean and uniform-label frame isometries

These matrices are proof coordinates. They do not add a state-preparation
instruction or replace the actual bounded measured/reset program.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Matrix
open scoped BigOperators Classical Kronecker

private theorem address_isometry {J : Type*} [Fintype J] [DecidableEq J] {E : ℕ}
    (address : J → Fin E) (hinj : Function.Injective address) :
    let V : Matrix (Fin E) J ℂ := fun p s => if p = address s then 1 else 0
    V.conjTranspose * V = 1 := by
  ext s t
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hinj.eq_iff, Matrix.one_apply, eq_comm]

/-- Actual physical basis addresses for the given logical basis family. -/
noncomputable def labelCleanEmbedding {D N : ℕ} (basis : Fin D → Reg N) :
    Matrix (Fin (2 ^ N)) (Fin D) ℂ :=
  fun p s => if p = bitVecEquiv N (basis s) then 1 else 0

theorem labelCleanEmbedding_isometry {D N : ℕ} (basis : Fin D → Reg N)
    (hb : Function.Injective basis) :
    (labelCleanEmbedding basis).conjTranspose * labelCleanEmbedding basis = 1 :=
  address_isometry _ ((bitVecEquiv N).injective.comp hb)

/-- Joint logical/label addresses preserve all outside physical wires. -/
noncomputable def labelFilledEmbedding {q D N : ℕ} (label : Fin q → Fin N)
    (basis : Fin D → Reg N) : Matrix (Fin (2 ^ N)) (Fin D × Fin (2 ^ q)) ℂ :=
  fun p sj => if p = bitVecEquiv N (labelFill label (basis sj.1) sj.2) then 1 else 0

theorem labelFilledEmbedding_isometry {q D N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (basis : Fin D → Reg N)
    (hb : Function.Injective basis) (hl : ∀ s i, basis s (label i) = false) :
    (labelFilledEmbedding label basis).conjTranspose * labelFilledEmbedding label basis = 1 := by
  apply address_isometry
  intro a b hab
  have h := (bitVecEquiv N).injective hab
  have hbase := congrArg (labelCleared ((List.finRange q).map label)) h
  rw [labelFill_cleared label _ (hl a.1), labelFill_cleared label _ (hl b.1)] at hbase
  have hs := hb hbase
  have hj := congrArg (labelValue label) h
  simp only [labelFill_value label hinj] at hj
  exact Prod.ext hs (Fin.ext hj)

private theorem good_label_card (M n : ℕ) (hn : n ≤ M) :
    (Finset.univ.filter (fun j : Fin M => j.val < n)).card = n := by
  by_cases hnm : n < M
  · have he : Finset.univ.filter (fun j : Fin M => j.val < n) =
        Finset.Iio (⟨n, hnm⟩ : Fin M) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      rfl
    rw [he, Fin.card_Iio]
  · have he : n = M := by omega
    subst n
    simp

private noncomputable def uniformAmplitude (n : ℕ) : ℂ := (Real.sqrt (n : ℝ) : ℂ)⁻¹

private theorem uniformAmplitude_mass (n : ℕ) :
    star (uniformAmplitude n) * uniformAmplitude n = (n : ℂ)⁻¹ := by
  have hs : star (uniformAmplitude n) = uniformAmplitude n := by simp [uniformAmplitude]
  rw [hs, uniformAmplitude, ← _root_.mul_inv_rev, ← pow_two]
  have hsq : (Real.sqrt (n : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  rw [hsq]

private noncomputable def labelWeights (q D n : ℕ) :
    Matrix (Fin D × Fin (2 ^ q)) (Fin D) ℂ :=
  fun sj s => if sj.1 = s ∧ sj.2.val < n then uniformAmplitude n else 0

private theorem labelWeights_isometry (q D n : ℕ) (hn0 : 0 < n) (hn : n ≤ 2 ^ q) :
    (labelWeights q D n).conjTranspose * labelWeights q D n = 1 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn0)
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, labelWeights]
  by_cases hst : s = t
  · subst t
    have hdiag (a : Fin D) (j : Fin (2 ^ q)) :
        star (if a = s ∧ j.val < n then uniformAmplitude n else 0) *
          (if a = s ∧ j.val < n then uniformAmplitude n else 0) =
        if a = s then (if j.val < n then (n : ℂ)⁻¹ else 0) else 0 := by
      by_cases ha : a = s <;> by_cases hj : j.val < n <;>
        simp only [ha, hj, and_true, and_false, if_true, if_false, star_zero, mul_zero]
      exact uniformAmplitude_mass n
    simp_rw [hdiag]
    simp [Finset.sum_ite, good_label_card _ _ hn, hn']
  · have hz (a : Fin D) (j : Fin (2 ^ q)) :
        star (if a = s ∧ j.val < n then uniformAmplitude n else 0) *
          (if a = t ∧ j.val < n then uniformAmplitude n else 0) = 0 := by
      by_cases ha : a = s ∧ j.val < n <;> by_cases hb : a = t ∧ j.val < n <;>
        simp_all
    simp only [hz, Finset.sum_const_zero]
    simp [hst]

/-- Normalized uniform-label columns, derived from the filled physical addresses. -/
noncomputable def labelUniformEmbedding {q D N : ℕ} (label : Fin q → Fin N)
    (basis : Fin D → Reg N) (n : ℕ) : Matrix (Fin (2 ^ N)) (Fin D) ℂ :=
  labelFilledEmbedding label basis * labelWeights q D n

theorem labelUniformEmbedding_apply {q D N : ℕ} (label : Fin q → Fin N)
    (basis : Fin D → Reg N) (n : ℕ) (p : Fin (2 ^ N)) (s : Fin D) :
    labelUniformEmbedding label basis n p s =
      (Real.sqrt (n : ℝ) : ℂ)⁻¹ *
        relabelState (bitVecEquiv N) (labelSelectedFiber label (basis s) n 1) p := by
  simp only [labelUniformEmbedding, Matrix.mul_apply, Fintype.sum_prod_type,
    labelFilledEmbedding, labelWeights]
  rw [Finset.sum_comm]
  simp only [ite_and, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [labelSelectedFiber, relabelState_apply, Finset.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val < n
  · by_cases hp : p = bitVecEquiv N (labelFill label (basis s) j)
    · simp [hj, hp, uniformAmplitude, Qatlib.Foundations.PureStateMath.Ket]
    · have hh : (bitVecEquiv N).symm p ≠ labelFill label (basis s) j := by
        exact fun h => hp ((bitVecEquiv N).symm_apply_eq.mp h)
      simp [hj, hp, hh, uniformAmplitude, Qatlib.Foundations.PureStateMath.Ket]
  · simp [hj]

theorem labelUniformEmbedding_isometry {q D N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (basis : Fin D → Reg N)
    (hb : Function.Injective basis) (hl : ∀ s i, basis s (label i) = false)
    (n : ℕ) (hn0 : 0 < n) (hn : n ≤ 2 ^ q) :
    (labelUniformEmbedding label basis n).conjTranspose * labelUniformEmbedding label basis n = 1 := by
  rw [labelUniformEmbedding, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (labelFilledEmbedding label basis).conjTranspose,
    labelFilledEmbedding_isometry label hinj basis hb hl, Matrix.one_mul,
    labelWeights_isometry q D n hn0 hn]

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
