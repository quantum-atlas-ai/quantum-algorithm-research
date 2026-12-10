import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelTrialBranches
import Mathlib.Order.Interval.Finset.Fin
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # The full failed trial map returns the same clean input with paid probability

This sums all actual fine-grained label measurements through the genuine reset
channel. It does not replace failure by postselection or assume independence.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Matrix
open scoped BigOperators Classical

private theorem label_bad_card (M n : ℕ) (hn : n ≤ M) :
    (Finset.univ.filter (fun j : Fin M => ¬j.val < n)).card = M - n := by
  have hg : (Finset.univ.filter (fun j : Fin M => j.val < n)).card = n := by
    by_cases hnm : n < M
    · have he : Finset.univ.filter (fun j : Fin M => j.val < n) = Finset.Iio (⟨n, hnm⟩ : Fin M) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
        rfl
      rw [he, Fin.card_Iio]
    · have he : n = M := by omega
      subst n
      simp
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j : Fin M => j.val < n)
  rw [hg, Finset.card_univ, Fintype.card_fin] at h
  omega

private theorem sum_bad_matrix {D M n : ℕ} (hn : n ≤ M) (A : Operator D) :
    (∑ j : Fin M, if j.val < n then 0 else A) = (M - n) • A := by
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, zero_add, Finset.sum_const]
  rw [label_bad_card M n hn]

/-- Erasing the entire failed fiber keeps all outside raw coherences and its exact mass. -/
theorem labelFailedFiber_erasure {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (n : ℕ) (hn : n ≤ 2 ^ q) (x y : Reg N)
    (hx : ∀ i, x (label i) = false) (hy : ∀ i, y (label i) = false) :
    (labelEraseChannel ((List.finRange q).map label)).map
      (labelPair (labelSelectedFiber label x n 0) (labelSelectedFiber label y n 0)) =
        (2 ^ q - n) • Matrix.single (bitVecEquiv N x) (bitVecEquiv N y) 1 := by
  let E : Operator (2 ^ N) := Matrix.single (bitVecEquiv N x) (bitVecEquiv N y) 1
  have hterm (j k : Fin (2 ^ q)) :
      (labelEraseChannel ((List.finRange q).map label)).map
        (labelPair
          (if (if j.val < n then (1 : Fin 2) else 0) = 0 then Qatlib.Foundations.PureStateMath.Ket (labelFill label x j) else 0)
          (if (if k.val < n then (1 : Fin 2) else 0) = 0 then Qatlib.Foundations.PureStateMath.Ket (labelFill label y k) else 0)) =
      if j.val < n then 0 else if k.val < n then 0 else if j = k then E else 0 := by
    by_cases hj : j.val < n
    · simp [hj]
    · by_cases hk : k.val < n
      · simp [hk]
      · simp only [if_neg hj, if_neg hk, if_true]
        rw [labelPair_ket, labelEraseChannel_matrixUnit _ ((List.nodup_finRange q).map hinj),
          labelFill_history label hinj, labelFill_history label hinj,
          labelFill_cleared label x hx, labelFill_cleared label y hy]
        simp only [(labelNumberHistory_injective q).eq_iff]
        rfl
  have hsum (j : Fin (2 ^ q)) :
      (∑ k : Fin (2 ^ q), if j.val < n then (0 : Operator (2 ^ N))
        else if k.val < n then 0 else if j = k then E else 0) =
      if j.val < n then 0 else E := by
    by_cases hj : j.val < n
    · simp [hj]
    · simp only [if_neg hj]
      rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro k _ hkj
        by_cases hk : k.val < n <;> simp [hk, Ne.symm hkj]
      · simp
  unfold labelSelectedFiber
  rw [labelPair_sum, map_sum]
  simp only [map_sum]
  simp_rw [hterm, hsum]
  exact sum_bad_matrix hn E

/-- Exact failed and accepted CP branches of one actual trial, on all clean-frame raw units. -/
theorem labelTrialBranch_raw_endpoint {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag : Fin N) (work : List (Fin N))
    (hd : (flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (n : ℕ) (hn : n ≤ 2 ^ q) (x y : Reg N)
    (hxl : ∀ i, x (label i) = false) (hxf : x flag = false) (hxc : ∀ w ∈ work, x w = false)
    (hyl : ∀ i, y (label i) = false) (hyf : y flag = false) (hyc : ∀ w ∈ work, y w = false) :
    let e := bitVecEquiv N
    labelTrialBranch label flag work n false (Matrix.single (e x) (e y) 1) =
      (((2 ^ q - n : ℕ) : ℂ) / ((2 ^ q : ℕ) : ℂ)) • Matrix.single (e x) (e y) 1 ∧
      labelTrialBranch label flag work n true (Matrix.single (e x) (e y) 1) =
        ((2 ^ q : ℕ) : ℂ)⁻¹ • labelPair (labelSelectedFiber label x n 1) (labelSelectedFiber label y n 1) := by
  obtain ⟨hf, ht⟩ := labelTrialBranch_selected_pair label hinj flag work hd hw n hn x y
    hxl hxf hxc hyl hyf hyc
  refine ⟨?_, ht⟩
  rw [hf, labelFailedFiber_erasure label hinj n hn x y hxl hyl,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, div_eq_mul_inv, mul_comm]

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
