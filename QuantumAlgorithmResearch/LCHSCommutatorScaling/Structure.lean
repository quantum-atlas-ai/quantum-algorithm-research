import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.NoncommRing
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath

/-! # A singular positive loss for every anticommuting involution pair

The Gram identity proves positivity without a spectral decomposition. The image
of `1 + Q` supplies a nonzero loss-free vector, while the explicit commutator
proves that the Hamiltonian does not commute with this loss.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix
open scoped ComplexOrder

/-- G15: the nonempty anticommuting family has PSD singular loss and noncommuting dynamics. -/
theorem anticommuting_loss_structure
    (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (P Q : Matrix I I ℂ) (a ω : ℝ)
    (hPu : P ∈ Matrix.unitaryGroup I ℂ) (hQu : Q ∈ Matrix.unitaryGroup I ℂ)
    (hP : P * P = 1) (hQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (ha : 0 < a) (hω : 0 < ω) :
    let H := (ω : ℂ) • P
    let L := (a : ℂ) • ((1 : Matrix I I ℂ) - Q)
    L.PosSemidef ∧ (∃ v : Qatlib.Foundations.PureStateMath.QState I, v ≠ 0 ∧ L *ᵥ v = 0) ∧ H * L ≠ L * H := by
  dsimp only
  have hQstar : Qᴴ * Q = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').mp hQu
  have hQherm : Qᴴ = Q := by
    calc
      Qᴴ = Qᴴ * (Q * Q) := by rw [hQ, mul_one]
      _ = (Qᴴ * Q) * Q := by rw [mul_assoc]
      _ = Q := by rw [hQstar, one_mul]
  have hgram : (1 - Q)ᴴ * (1 - Q) = (2 : ℂ) • (1 - Q) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQherm]
    calc
      (1 - Q) * (1 - Q) = 1 - Q - Q + Q * Q := by noncomm_ring
      _ = (2 : ℂ) • (1 - Q) := by rw [hQ, two_smul]; abel
  have hloss : ((a : ℂ) • (1 - Q)).PosSemidef := by
    have hp := (Matrix.posSemidef_conjTranspose_mul_self (1 - Q)).smul
      (show 0 ≤ a / 2 by positivity)
    have he : (a / 2 : ℝ) • ((1 - Q)ᴴ * (1 - Q)) = (a : ℂ) • (1 - Q) := by
      rw [hgram]
      ext i j
      simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      push_cast
      ring
    rwa [he] at hp
  have hPne : P ≠ 0 := by
    intro hp
    have hh := (Matrix.mem_unitaryGroup_iff').mp hPu
    simp [hp] at hh
  have hplus : (1 : Matrix I I ℂ) + Q ≠ 0 := by
    intro hh
    have hQneg : Q = -(1 : Matrix I I ℂ) := by
      calc
        Q = (1 + Q) - 1 := by abel
        _ = -1 := by rw [hh]; simp
    have hhP : -P = P := by
      simpa only [hQneg, mul_neg, neg_mul, mul_one, one_mul, neg_neg] using hPQ
    apply hPne
    ext i j
    have he := congrFun (congrFun hhP i) j
    change -(P i j) = P i j at he
    exact CharZero.neg_eq_self_iff.mp he
  have hex : ∃ x : Qatlib.Foundations.PureStateMath.QState I, (1 + Q) *ᵥ x ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hplus
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    simpa only [Matrix.zero_mulVec] using hn x
  obtain ⟨x, hx⟩ := hex
  have hann : (1 - Q) * (1 + Q) = 0 := by
    calc
      (1 - Q) * (1 + Q) = 1 - Q * Q := by noncomm_ring
      _ = 0 := by rw [hQ, sub_self]
  have hkernel : ∃ v : Qatlib.Foundations.PureStateMath.QState I, v ≠ 0 ∧ ((a : ℂ) • (1 - Q)) *ᵥ v = 0 := by
    refine ⟨(1 + Q) *ᵥ x, hx, ?_⟩
    rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec, hann, Matrix.zero_mulVec, smul_zero]
  have hpqne : P * Q ≠ 0 := by
    intro hpq
    have hQzero : Q = 0 := by
      calc
        Q = (P * P) * Q := by rw [hP, one_mul]
        _ = P * (P * Q) := by rw [mul_assoc]
        _ = 0 := by rw [hpq, mul_zero]
    have hh := hQ
    simp [hQzero] at hh
  have hQP : Q * P = -(P * Q) := by rw [hPQ, neg_neg]
  have hcomm : ((ω : ℂ) • P) * ((a : ℂ) • (1 - Q)) -
      ((a : ℂ) • (1 - Q)) * ((ω : ℂ) • P) =
      (-2 * (a : ℂ) * (ω : ℂ)) • (P * Q) := by
    simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul,
      one_mul, mul_one, smul_smul, hQP]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  refine ⟨hloss, hkernel, ?_⟩
  intro hc
  have hz : (-2 * (a : ℂ) * (ω : ℂ)) • (P * Q) = 0 := by
    rw [← hcomm, hc, sub_self]
  have hs : -2 * (a : ℂ) * (ω : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast ha.ne'))
      (by exact_mod_cast hω.ne')
  exact hpqne ((smul_eq_zero.mp hz).resolve_left hs)

end QuantumAlgorithmResearch.LCHSCommutatorScaling
