import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.ConnectedIsingComplexifiedAction
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingCenter
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! Spectral transitions of the actual quadratic Majorana representation.
The diagonalizing unitary is explicit; no real skew normal frame is assumed. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

def conjugatedMajorana {n : ℕ} (V : Register n) (p : MajoranaIndex n) : Register n :=
  Vᴴ * majorana p * V

theorem conjugate_mul {n : ℕ} (V A B : Register n) (hV : V * Vᴴ = 1) :
    Vᴴ * (A * B) * V = (Vᴴ * A * V) * (Vᴴ * B * V) := by
  simp only [mul_assoc, ← Matrix.mul_assoc V Vᴴ, hV, one_mul]

/-- A transition between actual spin eigenstates is an eigenvector of Kᵀ.
The coefficient vector is complex and the sign follows rho's column convention. -/
theorem majorana_transition_equation {n : ℕ} (K : SingleParticle n)
    (hK : IsSkew K) (V : Register n) (hV : V * Vᴴ = 1)
    (lam : (Fin n → Fin 2) → ℝ)
    (hd : Vᴴ * rho K * V = diagonal (fun a => -Complex.I * (lam a : ℂ)))
    (a b : Fin n → Fin 2) :
    (Kᵀ.map Complex.ofReal).mulVec (fun p => conjugatedMajorana V p a b) =
      (-Complex.I * ((lam a - lam b : ℝ) : ℂ)) •
        (fun p => conjugatedMajorana V p a b) := by
  funext r
  have hc := congrArg (fun A : Register n => (Vᴴ * A * V) a b)
    (rho_majorana_action K hK r)
  have hl : Vᴴ * (rho K * majorana r - majorana r * rho K) * V =
      diagonal (fun a => -Complex.I * (lam a : ℂ)) * conjugatedMajorana V r -
        conjugatedMajorana V r * diagonal (fun a => -Complex.I * (lam a : ℂ)) := by
    rw [mul_sub, sub_mul, conjugate_mul V _ _ hV, conjugate_mul V _ _ hV, hd]
    rfl
  try dsimp only at hc
  rw [hl] at hc
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at hc
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul] at hc
  change _ = ∑ p, (K p r : ℂ) * conjugatedMajorana V p a b at hc
  change (∑ p, (K p r : ℂ) * conjugatedMajorana V p a b) =
    (-Complex.I * ((lam a - lam b : ℝ) : ℂ)) * conjugatedMajorana V r a b
  rw [← hc]
  push_cast
  ring

/-- Every nonzero Majorana transition changes energy by at most ‖K‖. -/
theorem majorana_transition_gap_le {n : ℕ} (K : SingleParticle n)
    (hK : IsSkew K) (V : Register n) (hV : V * Vᴴ = 1)
    (lam : (Fin n → Fin 2) → ℝ)
    (hd : Vᴴ * rho K * V = diagonal (fun a => -Complex.I * (lam a : ℂ)))
    (a b : Fin n → Fin 2)
    (hz : (fun p => conjugatedMajorana V p a b) ≠ 0) :
    |lam a - lam b| ≤ ‖K‖ := by
  have h := complexified_eigenvalue_norm_le Kᵀ _
    (-Complex.I * ((lam a - lam b : ℝ) : ℂ)) hz
    (majorana_transition_equation K hK V hV lam hd a b)
  have ht : Kᵀ = -K := by ext p q; exact hK q p
  simpa only [norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, ht] using h

theorem majorana_transition_zero_of_gap {n : ℕ} (K : SingleParticle n)
    (hK : IsSkew K) (V : Register n) (hV : V * Vᴴ = 1)
    (lam : (Fin n → Fin 2) → ℝ)
    (hd : Vᴴ * rho K * V = diagonal (fun a => -Complex.I * (lam a : ℂ)))
    (a b : Fin n → Fin 2) (hg : ‖K‖ < |lam a - lam b|)
    (p : MajoranaIndex n) : conjugatedMajorana V p a b = 0 := by
  have hz : (fun p => conjugatedMajorana V p a b) = 0 := by
    by_contra hn
    exact (not_le_of_gt hg) (majorana_transition_gap_le K hK V hV lam hd a b hn)
  exact congrFun hz p

/-- Irreducibility survives the actual unitary change of basis. -/
theorem conjugated_majorana_commutant_scalar {n : ℕ} (V D : Register n)
    (hVV : V * Vᴴ = 1) (hV : Vᴴ * V = 1)
    (hD : ∀ p, Commute D (conjugatedMajorana V p)) :
    ∃ c : ℂ, D = c • (1 : Register n) := by
  let U := V * D * Vᴴ
  have hu (p : MajoranaIndex n) : Commute U (majorana p) := by
    change U * majorana p = majorana p * U
    have h := congrArg (fun A : Register n => V * A * Vᴴ) (hD p).eq
    simpa only [U, conjugatedMajorana, mul_assoc, ← Matrix.mul_assoc V Vᴴ,
      hVV, one_mul, mul_one] using h
  obtain ⟨c, hc⟩ := majorana_commutant_scalar U hu
  refine ⟨c, ?_⟩
  have h := congrArg (fun A : Register n => Vᴴ * A * V) hc
  simpa only [U, mul_assoc, ← Matrix.mul_assoc Vᴴ V, hV, one_mul, mul_one,
    Matrix.mul_smul, Matrix.smul_mul] using h

/-- No nontrivial partition of the spin spectrum has every crossing wider than ‖K‖.
This proves the gap restriction through the full Majorana commutant. -/
theorem no_separated_spectral_partition {n : ℕ} (K : SingleParticle n)
    (hK : IsSkew K) (V : Register n) (hVV : V * Vᴴ = 1) (hV : Vᴴ * V = 1)
    (lam : (Fin n → Fin 2) → ℝ)
    (hd : Vᴴ * rho K * V = diagonal (fun a => -Complex.I * (lam a : ℂ)))
    (side : (Fin n → Fin 2) → Bool)
    (a b : Fin n → Fin 2) (ha : side a = false) (hb : side b = true) :
    ∃ x y, side x ≠ side y ∧ |lam x - lam y| ≤ ‖K‖ := by
  classical
  by_contra hn
  have hg (x y : Fin n → Fin 2) (hs : side x ≠ side y) :
      ‖K‖ < |lam x - lam y| := by
    by_contra he
    exact hn ⟨x, y, hs, le_of_not_gt he⟩
  let d : (Fin n → Fin 2) → ℂ := fun x => if side x then 1 else 0
  have hc (p : MajoranaIndex n) : Commute (diagonal d) (conjugatedMajorana V p) := by
    change diagonal d * conjugatedMajorana V p = conjugatedMajorana V p * diagonal d
    ext x y
    simp only [diagonal_mul, mul_diagonal]
    by_cases hs : side x = side y
    · simp only [d, hs]; ring
    · rw [majorana_transition_zero_of_gap K hK V hVV lam hd x y (hg x y hs) p]
      simp
  obtain ⟨c, hc⟩ := conjugated_majorana_commutant_scalar V (diagonal d) hVV hV hc
  have hca := congrArg (fun A : Register n => A a a) hc
  have hcb := congrArg (fun A : Register n => A b b) hc
  simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, d, ha, hb, Bool.false_eq_true, ↓reduceIte] at hca hcb
  exact zero_ne_one (hca.trans hcb.symm)

#print axioms conjugate_mul
#print axioms majorana_transition_equation
#print axioms majorana_transition_gap_le
#print axioms majorana_transition_zero_of_gap
#print axioms conjugated_majorana_commutant_scalar
#print axioms no_separated_spectral_partition
end TrotterConnectedIsingResearch
