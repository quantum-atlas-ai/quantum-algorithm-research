import QuantumAlgorithmResearch.DenseHistory.TiltedLocalODE
import QuantumAlgorithmResearch.DenseHistory.ChainReadout
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! A real transverse term at an actual internal site of the original open
chain feeds the noncommuting local Y orbit. All basis relabelings are semantic
identities; no register permutation, spectral oracle or preparation is supplied
by these identities. The true matrix exponential remains the physical evolution. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace QuantumAlgorithmResearch.DenseHistory

open scoped Classical Matrix Matrix.Norms.L2Operator

variable {m : ℕ}

noncomputable def tiltedChainHamiltonian (q : Fin (m+1)) (h : Fin (m+3) → ℝ)
    (J : Fin (m+2) → ℝ) (a : ℝ) : Matrix (Reg (m+3)) (Reg (m+3)) ℂ :=
  chainHamiltonian h J + (a : ℂ) • chainX q

noncomputable def chainY (q : Fin (m+1)) : Matrix (Reg (m+3)) (Reg (m+3)) ℂ :=
  Complex.I • (chainX q * chainSiteZ (centerSite q))

noncomputable def tiltedChainIntegral (q : Fin (m+1)) (h : Fin (m+3) → ℝ)
    (J : Fin (m+2) → ℝ) (a : ℝ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (m+3))) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T,
    (Matrix.trace (chainY q *
      (HamiltonianEvolution (tiltedChainHamiltonian q h J a) t * ketDensity ψ *
        (HamiltonianEvolution (tiltedChainHamiltonian q h J a) t)ᴴ))).re

private theorem tilted_chain_relabel_mul {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] (e : I ≃ K) (A B : Matrix I I ℂ) :
    relabelGate e (A*B) = relabelGate e A * relabelGate e B := by
  exact (Matrix.submatrix_mul_equiv A B e.symm e.symm e.symm).symm

private theorem tilted_chain_relabel_add {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] (e : I ≃ K) (A B : Matrix I I ℂ) :
    relabelGate e (A+B) = relabelGate e A + relabelGate e B := rfl

private theorem tilted_chain_relabel_smul {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] (e : I ≃ K) (c : ℂ) (A : Matrix I I ℂ) :
    relabelGate e (c • A) = c • relabelGate e A := rfl

private theorem tilted_chain_relabel_hermitian {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] (e : I ≃ K) (H : Matrix I I ℂ)
    (hH : (relabelGate e H).IsHermitian) : H.IsHermitian := by
  have hs : relabelGate e Hᴴ = (relabelGate e H)ᴴ := rfl
  have hh : relabelGate e Hᴴ = relabelGate e H := hs.trans hH
  have he := congrArg (relabelGate e.symm) hh
  change Hᴴ = H
  simpa only [relabelGate_relabelGate] using he

theorem chain_z_regroup (q : Fin (m+1)) :
    relabelGate (chainRegroup q) (chainSiteZ (centerSite q)) =
      TensorGate PauliZ (1 : Matrix (ChainSector q) (ChainSector q) ℂ) := by
  unfold relabelGate chainSiteZ
  rw [Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]
  ext ⟨z,j⟩ ⟨w,k⟩
  have hz : (spinSign z : ℂ) = if z then (-1 : ℂ) else 1 := by
    cases z <;> simp [spinSign]
  by_cases hjk : j = k
  · subst k
    by_cases hzw : z = w
    · subst w
      simp [TensorGate, PauliZ, hz]
    · have hne : (z,j) ≠ (w,j) := by
        rintro ⟨⟩
        exact hzw rfl
      simp [TensorGate, PauliZ, hne, hzw]
  · have hne : (z,j) ≠ (w,k) := by
      rintro ⟨⟩
      exact hjk rfl
    simp [TensorGate, PauliZ, Matrix.diagonal_apply, hne, hjk]

theorem chain_y_regroup (q : Fin (m+1)) :
    relabelGate (chainRegroup q) (chainY q) =
      TensorGate pauliY (1 : Matrix (ChainSector q) (ChainSector q) ℂ) := by
  rw [chainY, tilted_chain_relabel_smul, tilted_chain_relabel_mul,
    chain_x_regroup, chain_z_regroup, tensorGate_mul]
  ext ⟨a,j⟩ ⟨b,k⟩
  simp [pauliY, TensorGate, Matrix.smul_apply, Matrix.one_apply]

private theorem tilted_chain_sector_eq (q : Fin (m+1)) (v w : Reg (m+3)) :
    (chainRegroup q v).2 = (chainRegroup q w).2 ↔
      ∀ i : Fin (m+3), i ≠ centerSite q → v i = w i := by
  constructor
  · intro h i hi
    calc
      v i = chainAssemble q (chainRegroup q v) i :=
        (congrFun ((chainRegroup q).left_inv v) i).symm
      _ = chainAssemble q (false, (chainRegroup q v).2) i := by
        simp only [chainAssemble, dif_neg hi]
      _ = chainAssemble q (false, (chainRegroup q w).2) i := by rw [h]
      _ = chainAssemble q (chainRegroup q w) i := by
        simp only [chainAssemble, dif_neg hi]
      _ = w i := congrFun ((chainRegroup q).left_inv w) i
  · intro h
    change ((v (leftSite q), v (rightSite q)), fun i : ChainEnvSite q => v i.val) =
      ((w (leftSite q), w (rightSite q)), fun i : ChainEnvSite q => w i.val)
    apply Prod.ext
    · apply Prod.ext
      · apply h
        intro he
        have hv := congrArg Fin.val he
        simp [leftSite,centerSite] at hv
      · apply h
        intro he
        have hv := congrArg Fin.val he
        simp [rightSite,centerSite] at hv
    · funext i
      exact h i.val i.property.2.1

/-- Raw original-chain entries vanish unless all noncenter bits agree. -/
theorem chain_y_local (q : Fin (m+1)) (v w : Reg (m+3)) :
    chainY q v w =
      if ∀ i : Fin (m+3), i ≠ centerSite q → v i = w i
      then pauliY (v (centerSite q)) (w (centerSite q)) else 0 := by
  have he0 := congrArg
    (fun U : Matrix (Bool × ChainSector q) (Bool × ChainSector q) ℂ =>
      U (chainRegroup q v) (chainRegroup q w)) (chain_y_regroup q)
  simp only [relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply] at he0
  have he : chainY q v w =
      pauliY (v (centerSite q)) (w (centerSite q)) *
        (if (chainRegroup q v).2 = (chainRegroup q w).2 then (1 : ℂ) else 0) := by
    rw [he0]
    have h1 : (chainRegroup q v).1 = v (centerSite q) := rfl
    have h2 : (chainRegroup q w).1 = w (centerSite q) := rfl
    simp [TensorGate, Matrix.one_apply, h1, h2]
  have hsec : ((chainRegroup q v).2 = (chainRegroup q w).2) ↔
      (∀ i : Fin (m+3), i ≠ centerSite q → v i = w i) := tilted_chain_sector_eq q v w
  by_cases h : ∀ i : Fin (m+3), i ≠ centerSite q → v i = w i
  · have hs : (chainRegroup q v).2 = (chainRegroup q w).2 := hsec.mpr h
    rw [if_pos h, he, if_pos hs, mul_one]
  · have hs : ¬((chainRegroup q v).2 = (chainRegroup q w).2) := fun hi => h (hsec.mp hi)
    rw [if_neg h, he, if_neg hs, mul_zero]

theorem chain_y_hermitian (q : Fin (m+1)) : (chainY q).IsHermitian := by
  apply tilted_chain_relabel_hermitian (chainRegroup q)
  rw [chain_y_regroup]
  have hY : pauliYᴴ = pauliY := by
    ext i j
    cases i <;> cases j <;>
      simp [pauliY, PauliX, PauliZ, permMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply]
  change (TensorGate pauliY (1 : Matrix (ChainSector q) (ChainSector q) ℂ))ᴴ = _
  rw [tensorGate_conjTranspose,hY]
  simp

theorem tilted_chain_hamiltonian_regroup (q : Fin (m+1)) (h : Fin (m+3) → ℝ)
    (J : Fin (m+2) → ℝ) (a : ℝ) :
    relabelGate (chainRegroup q) (tiltedChainHamiltonian q h J a) =
      tiltedHamiltonian (chainBase q h J)
        (neighborField (h (centerSite q)) (J q.castSucc) (J q.succ)) a := by
  rw [tiltedChainHamiltonian, tilted_chain_relabel_add, tilted_chain_relabel_smul,
    chain_hamiltonian_regroup, chain_x_regroup]
  rw [local_zz_hamiltonian_diagonal]
  ext ⟨z,j⟩ ⟨w,k⟩
  by_cases hjk : j = k
  · subst k
    cases z <;> cases w <;>
      simp [tiltedHamiltonian, TensorGate, Matrix.smul_apply, sectorEnergy, PauliZ] <;> ring
  · cases z <;> cases w <;>
      simp [tiltedHamiltonian, TensorGate, Matrix.smul_apply, hjk, Prod.ext_iff]

theorem tilted_chain_hamiltonian_hermitian (q : Fin (m+1)) (h : Fin (m+3) → ℝ)
    (J : Fin (m+2) → ℝ) (a : ℝ) : (tiltedChainHamiltonian q h J a).IsHermitian := by
  apply tilted_chain_relabel_hermitian (chainRegroup q)
  rw [tilted_chain_hamiltonian_regroup]
  exact tilted_hamiltonian_hermitian _ _ _

private theorem tilted_chain_relabel_exp {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] (e : I ≃ K) (H : Matrix I I ℂ) :
    relabelGate e (NormedSpace.exp H) = NormedSpace.exp (relabelGate e H) := by
  letI : NormedAlgebra ℚ (Matrix I I ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp (Matrix.reindexAlgEquiv ℂ ℂ e)
    (Matrix.reindexAlgEquiv ℂ ℂ e).toLinearMap.continuous_of_finiteDimensional H

theorem tilted_chain_evolution_regroup (q : Fin (m+1)) (h : Fin (m+3) → ℝ)
    (J : Fin (m+2) → ℝ) (a t : ℝ) :
    relabelGate (chainRegroup q) (HamiltonianEvolution (tiltedChainHamiltonian q h J a) t) =
      HamiltonianEvolution (tiltedHamiltonian (chainBase q h J)
        (neighborField (h (centerSite q)) (J q.castSucc) (J q.succ)) a) t := by
  unfold HamiltonianEvolution
  rw [tilted_chain_relabel_exp, tilted_chain_relabel_smul, tilted_chain_hamiltonian_regroup]

private theorem tilted_chain_relabel_trace {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] (e : I ≃ K) (H : Matrix I I ℂ) :
    Matrix.trace (relabelGate e H) = Matrix.trace H := e.symm.sum_comp (fun i => H i i)

theorem tilted_chain_readout_integral (q : Fin (m+1)) (h : Fin (m+3) → ℝ)
    (J : Fin (m+2) → ℝ) (a : ℝ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (m+3))) (T : ℝ) :
    tiltedChainIntegral q h J a ψ T =
      (Matrix.trace (integratedTiltedY a
        (neighborField (h (centerSite q)) (J q.castSucc) (J q.succ)) T *
          ketDensity (relabelState (chainRegroup q) ψ))).re := by
  rw [← tilted_readout_integral (chainBase q h J)
    (neighborField (h (centerSite q)) (J q.castSucc) (J q.succ)) a
    (relabelState (chainRegroup q) ψ) T]
  unfold tiltedChainIntegral tiltedIntegral
  congr 1
  funext t
  let e := chainRegroup q
  let U := HamiltonianEvolution (tiltedChainHamiltonian q h J a) t
  have hρ : relabelGate e (ketDensity ψ) = ketDensity (relabelState e ψ) := rfl
  have hs : relabelGate e Uᴴ = (relabelGate e U)ᴴ := rfl
  have ht := tilted_chain_relabel_trace e (chainY q * (U * ketDensity ψ * Uᴴ))
  rw [tilted_chain_relabel_mul, tilted_chain_relabel_mul, tilted_chain_relabel_mul,
    hρ, hs, chain_y_regroup, tilted_chain_evolution_regroup] at ht
  exact congrArg Complex.re ht.symm

theorem tilted_chain_sector_radius_bound (q : Fin (m+1)) (h : Fin (m+3) → ℝ)
    (J : Fin (m+2) → ℝ) (a T : ℝ) (ha : a ≠ 0) (s : Bool × Bool) :
    tiltedXCoeff a (neighborField (h (centerSite q)) (J q.castSucc) (J q.succ) s) T ^ 2 +
      tiltedYCoeff a (neighborField (h (centerSite q)) (J q.castSucc) (J q.succ) s) T ^ 2 +
      tiltedZCoeff a (neighborField (h (centerSite q)) (J q.castSucc) (J q.succ) s) T ^ 2 ≤
        (min |T| (1/|a|)) ^ 2 :=
  tilted_coeff_radius_bound _ _ _ _ (abs_pos.mpr ha) (tilted_radius_ge_transverse _ _)

theorem tilted_chain_zero_generator (q : Fin (m+1)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (m+3))) (T : ℝ) :
    tiltedChainIntegral q (fun _ => 0) (fun _ => 0) 0 ψ T =
      T * (Matrix.trace (chainY q * ketDensity ψ)).re := by
  simp [tiltedChainIntegral, tiltedChainHamiltonian, chainHamiltonian,
    HamiltonianEvolution, NormedSpace.exp_zero]

/-- The actual transverse and onsite longitudinal terms of the original
chain fail to commute whenever both real coefficients are nonzero. -/
theorem chain_center_noncommuting (q : Fin (m+1)) (a b : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ((a : ℂ) • chainX q) * ((b : ℂ) • chainSiteZ (centerSite q)) ≠
      ((b : ℂ) • chainSiteZ (centerSite q)) * ((a : ℂ) • chainX q) := by
  intro he
  have hr := congrArg (relabelGate (chainRegroup q)) he
  simp only [tilted_chain_relabel_mul, tilted_chain_relabel_smul,
    chain_x_regroup, chain_z_regroup, Matrix.smul_mul, Matrix.mul_smul,
    tensorGate_mul, Matrix.one_mul] at hr
  let j : ChainSector q := ((false,false),fun _ => false)
  have hh := congrArg (fun U : Matrix (Bool × ChainSector q) (Bool × ChainSector q) ℂ =>
    (U (true,j) (false,j)).re) hr
  norm_num [TensorGate, Matrix.smul_apply, PauliX, PauliZ, permMatrix,
    Matrix.mul_apply, Matrix.one_apply, Complex.mul_re, Complex.mul_im] at hh
  exact (mul_ne_zero ha hb) (by linarith)

end QuantumAlgorithmResearch.DenseHistory
