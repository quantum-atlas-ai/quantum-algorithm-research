import QuantumAlgorithmResearch.DenseHistory.ChainRegroup
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge

/-! Physical center-X readout of the full open chain agrees with the local
integral model after a semantic basis relabeling. No global spectrum is
computed and no coordinate permutation is required by the estimator. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

open scoped Classical Matrix

variable {m : ℕ}

def chainFlip (q : Fin (m+1)) (v : Reg (m+3)) : Reg (m+3) :=
  fun i => if i = centerSite q then !(v i) else v i

noncomputable def chainX (q : Fin (m+1)) : Matrix (Reg (m+3)) (Reg (m+3)) ℂ :=
  permMatrix (chainFlip q)

noncomputable def chainIntegral (q : Fin (m+1)) (h : Fin (m+3)→ℝ) (J : Fin (m+2)→ℝ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (m+3))) (T : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..T,
    (Matrix.trace (chainX q * (HamiltonianEvolution (chainHamiltonian h J) t *
      ketDensity ψ * (HamiltonianEvolution (chainHamiltonian h J) t)ᴴ))).re

private theorem chain_regroup_flip (q : Fin (m+1)) (v : Reg (m+3)) :
    chainRegroup q (chainFlip q v) = (!(chainRegroup q v).1, (chainRegroup q v).2) := by
  apply Prod.ext
  · simp [chainRegroup, chainFlip]
  · apply Prod.ext
    · apply Prod.ext
      · have hc : leftSite q ≠ centerSite q := by
          intro he
          have := congrArg Fin.val he
          simp [leftSite, centerSite] at this
        simp [chainRegroup, chainFlip, hc]
      · have hc : rightSite q ≠ centerSite q := by
          intro he
          have := congrArg Fin.val he
          simp [rightSite, centerSite] at this
        simp [chainRegroup, chainFlip, hc]
    · funext i
      simp [chainRegroup, chainFlip, i.property.2.1]

theorem chain_x_regroup (q : Fin (m+1)) :
    relabelGate (chainRegroup q) (chainX q) =
      TensorGate PauliX (1 : Matrix (ChainSector q) (ChainSector q) ℂ) := by
  ext p r
  have he : (chainRegroup q).symm p = chainFlip q ((chainRegroup q).symm r) ↔
      p = (!r.1, r.2) := by
    rw [← (chainRegroup q).injective.eq_iff, chain_regroup_flip]
    simp only [Equiv.apply_symm_apply]
  change (if (chainRegroup q).symm p = chainFlip q ((chainRegroup q).symm r)
    then (1:ℂ) else 0) =
      (if p.1 = !r.1 then (1:ℂ) else 0) * (if p.2 = r.2 then 1 else 0)
  simp only [he, show p = (!r.1,r.2) ↔ p.1 = !r.1 ∧ p.2 = r.2 from Prod.ext_iff]
  by_cases hc : p.1 = !r.1 <;> by_cases hs : p.2 = r.2 <;> simp [hc, hs]

theorem chain_evolution_regroup (q : Fin (m+1)) (h : Fin (m+3)→ℝ)
    (J : Fin (m+2)→ℝ) (t : ℝ) :
    relabelGate (chainRegroup q) (HamiltonianEvolution (chainHamiltonian h J) t) =
      HamiltonianEvolution (localZZHamiltonian (chainBase q h J)
        (h (centerSite q)) (J q.castSucc) (J q.succ)) t := by
  rw [chain_hamiltonian_diagonal, local_zz_hamiltonian_diagonal]
  simp_rw [← diagonal_evolution_eq_hamiltonian]
  unfold relabelGate diagonalEvolution
  rw [Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]
  congr 1
  funext p
  simp only [Function.comp_apply]
  rw [chain_energy_regroup]

private theorem chain_relabel_mul {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] (e : I ≃ K) (A B : Matrix I I ℂ) :
    relabelGate e (A*B) = relabelGate e A * relabelGate e B := by
  exact (Matrix.submatrix_mul_equiv A B e.symm e.symm e.symm).symm

private theorem chain_relabel_trace {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] (e : I ≃ K) (A : Matrix I I ℂ) :
    Matrix.trace (relabelGate e A) = Matrix.trace A :=
  e.symm.sum_comp (fun i => A i i)

theorem chain_readout_integral (q : Fin (m+1)) (h : Fin (m+3)→ℝ)
    (J : Fin (m+2)→ℝ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (m+3))) (T : ℝ) :
    chainIntegral q h J ψ T =
      isingIntegral (chainBase q h J)
        (fun j => neighborField (h (centerSite q)) (J q.castSucc) (J q.succ) j.1)
        (relabelState (chainRegroup q) ψ) T := by
  rw [← local_zz_readout_integral]
  unfold chainIntegral
  congr 1
  funext t
  let e := chainRegroup q
  let U := HamiltonianEvolution (chainHamiltonian h J) t
  have hρ : relabelGate e (ketDensity ψ) = ketDensity (relabelState e ψ) := by
    rfl
  have hstar : relabelGate e Uᴴ = (relabelGate e U)ᴴ := rfl
  have ht := chain_relabel_trace e (chainX q * (U * ketDensity ψ * Uᴴ))
  rw [chain_relabel_mul, chain_relabel_mul, chain_relabel_mul, hρ, hstar,
    chain_x_regroup, chain_evolution_regroup] at ht
  exact congrArg Complex.re ht.symm

/-- Local records estimate the integral of the actual full-chain evolution.
The product law retains the fresh independent-copy input promise. -/
theorem chain_integral_median_error (q : Fin (m+1)) (h : Fin (m+3)→ℝ)
    (J : Fin (m+2)→ℝ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (m+3))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ)
    (T Δ ε : ℝ) (L M : ℕ) (hΔ : 0 < Δ)
    (hgap : ∀ s, Δ ≤ |neighborField (h (centerSite q)) (J q.castSucc) (J q.succ) s|)
    (hL : 0 < L) (hM : 0 < M) (hε : 0 < ε)
    (hsamples : 8*(min |T| (1/Δ))^2 ≤ (L:ℝ)*ε^2) :
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin M → Fin L → Bool × (Bool × (Bool × Bool)) =>
        ε < |(localPauliLaw (relabelState (chainRegroup q) ψ)
          (normalized_relabelState (chainRegroup q) hψ)).medianOfMeans
          (pauliScore
            (isingCosCoeff (neighborField (h (centerSite q)) (J q.castSucc) (J q.succ)) T)
            (isingSinCoeff (neighborField (h (centerSite q)) (J q.castSucc) (J q.succ)) T)) ω -
          chainIntegral q h J ψ T|),
      ∏ i, (localPauliLaw (relabelState (chainRegroup q) ψ)
        (normalized_relabelState (chainRegroup q) hψ)).probOf (ω i)) ≤ 3^(M/2)/2^M := by
  rw [chain_readout_integral]
  exact local_pauli_integral_median_error (chainBase q h J)
    (neighborField (h (centerSite q)) (J q.castSucc) (J q.succ))
    (relabelState (chainRegroup q) ψ) (normalized_relabelState (chainRegroup q) hψ)
    T Δ ε L M hΔ hgap hL hM hε hsamples

end QuantumAlgorithmResearch.DenseHistory
