import QuantumAlgorithmResearch.DenseHistory.LocalIsingModel
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Lean.Elab.Tactic.Omega
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge

/-! The actual open Z/ZZ chain, regrouped around an arbitrary internal site.
The regrouping reads three designated physical coordinates and the remaining
coordinates; it is a basis relabeling, not a state-preparation operation.
The center-independent sum is a proof object and need not be evaluated by the
local estimator. No Hamiltonian decomposition is supplied as a hypothesis. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

open scoped Classical Matrix

variable {m : ℕ}

def leftSite (q : Fin (m + 1)) : Fin (m + 3) := q.castSucc.castSucc

def centerSite (q : Fin (m + 1)) : Fin (m + 3) := q.succ.castSucc

def rightSite (q : Fin (m + 1)) : Fin (m + 3) := q.succ.succ

private theorem left_ne_center (q : Fin (m + 1)) : leftSite q ≠ centerSite q := by
  intro he
  have hv := congrArg Fin.val he
  simp [leftSite, centerSite] at hv

private theorem left_ne_right (q : Fin (m + 1)) : leftSite q ≠ rightSite q := by
  intro he
  have hv := congrArg Fin.val he
  simp [leftSite, rightSite] at hv
  omega

private theorem right_ne_center (q : Fin (m + 1)) : rightSite q ≠ centerSite q := by
  intro he
  have hv := congrArg Fin.val he
  simp [rightSite, centerSite] at hv

abbrev ChainEnvSite (q : Fin (m + 1)) :=
  {i : Fin (m + 3) // i ≠ leftSite q ∧ i ≠ centerSite q ∧ i ≠ rightSite q}

abbrev ChainEnv (q : Fin (m + 1)) := ChainEnvSite q → Bool

abbrev ChainSector (q : Fin (m + 1)) := (Bool × Bool) × ChainEnv q

/-- Reconstruct the actual bitstring from center, neighbors and environment. -/
def chainAssemble (q : Fin (m + 1)) (p : Bool × ChainSector q) : Reg (m + 3) :=
  fun i => if hc : i = centerSite q then p.1
    else if hl : i = leftSite q then p.2.1.1
    else if hr : i = rightSite q then p.2.1.2
    else p.2.2 ⟨i, hl, hc, hr⟩

@[simp] theorem chain_assemble_center (q : Fin (m + 1)) (p : Bool × ChainSector q) :
    chainAssemble q p (centerSite q) = p.1 := by
  simp [chainAssemble]

@[simp] theorem chain_assemble_left (q : Fin (m + 1)) (p : Bool × ChainSector q) :
    chainAssemble q p (leftSite q) = p.2.1.1 := by
  simp [chainAssemble, left_ne_center q]

@[simp] theorem chain_assemble_right (q : Fin (m + 1)) (p : Bool × ChainSector q) :
    chainAssemble q p (rightSite q) = p.2.1.2 := by
  simp [chainAssemble, right_ne_center q, (left_ne_right q).symm]

@[simp] theorem chain_assemble_environment (q : Fin (m + 1))
    (p : Bool × ChainSector q) (i : ChainEnvSite q) :
    chainAssemble q p i.val = p.2.2 i := by
  simp [chainAssemble, i.property.1, i.property.2.1, i.property.2.2]

/-- This equivalence extracts the actual center and two adjacent coordinates. -/
def chainRegroup (q : Fin (m + 1)) : Reg (m + 3) ≃ Bool × ChainSector q where
  toFun v := (v (centerSite q), ((v (leftSite q), v (rightSite q)), fun i => v i.val))
  invFun := chainAssemble q
  left_inv v := by
    funext i
    unfold chainAssemble
    split_ifs with hc hl hr
    · subst i
      rfl
    · subst i
      rfl
    · subst i
      rfl
    · rfl
  right_inv p := by
    apply Prod.ext
    · exact chain_assemble_center q p
    · apply Prod.ext
      · exact Prod.ext (chain_assemble_left q p) (chain_assemble_right q p)
      · funext i
        exact chain_assemble_environment q p i

@[simp] theorem chain_regroup_symm (q : Fin (m + 1)) (p : Bool × ChainSector q) :
    (chainRegroup q).symm p = chainAssemble q p := rfl

def spinSign (b : Bool) : ℝ := if b then -1 else 1

/-- The ordinary sum of onsite Z energies and open-chain ZZ energies. -/
noncomputable def chainEnergy (h : Fin (m + 3) → ℝ) (J : Fin (m + 2) → ℝ)
    (v : Reg (m + 3)) : ℝ :=
  (∑ i, h i * spinSign (v i)) +
    ∑ e, J e * spinSign (v e.castSucc) * spinSign (v e.succ)

/-- Physical Z at one actual bit coordinate of the full chain. -/
noncomputable def chainSiteZ (i : Fin (m + 3)) :
    Matrix (Reg (m + 3)) (Reg (m + 3)) ℂ :=
  Matrix.diagonal (fun v => (spinSign (v i) : ℂ))

/-- The full Hamiltonian is constructed from all its actual local terms. -/
noncomputable def chainHamiltonian (h : Fin (m + 3) → ℝ) (J : Fin (m + 2) → ℝ) :
    Matrix (Reg (m + 3)) (Reg (m + 3)) ℂ :=
  (∑ i, (h i : ℂ) • chainSiteZ i) +
    ∑ e, (J e : ℂ) • (chainSiteZ e.castSucc * chainSiteZ e.succ)

/-- Delete only the center onsite term and its two incident edges.
The remaining sum is evaluated at center `false` only to select a canonical
representative of the center-independent sector. -/
noncomputable def chainBase (q : Fin (m + 1)) (h : Fin (m + 3) → ℝ)
    (J : Fin (m + 2) → ℝ) (j : ChainSector q) : ℝ :=
  let v := (chainRegroup q).symm (false, j)
  (∑ i, if i = centerSite q then 0 else h i * spinSign (v i)) +
    ∑ e, if e = q.castSucc ∨ e = q.succ then 0
      else J e * spinSign (v e.castSucc) * spinSign (v e.succ)

private theorem chain_assemble_off_center (q : Fin (m + 1))
    (p : Bool × ChainSector q) (i : Fin (m + 3)) (hi : i ≠ centerSite q) :
    chainAssemble q p i = chainAssemble q (false, p.2) i := by
  simp only [chainAssemble, dif_neg hi]

private theorem left_edge_ne_right_edge (q : Fin (m + 1)) :
    q.castSucc ≠ q.succ := by
  intro he
  have hv := congrArg Fin.val he
  simp at hv

private theorem edge_left_off_center (q : Fin (m + 1)) (e : Fin (m + 2))
    (he : e ≠ q.succ) : e.castSucc ≠ centerSite q := by
  intro hc
  apply he
  apply Fin.ext
  have hv := congrArg Fin.val hc
  simpa [centerSite] using hv

private theorem edge_right_off_center (q : Fin (m + 1)) (e : Fin (m + 2))
    (he : e ≠ q.castSucc) : e.succ ≠ centerSite q := by
  intro hc
  apply he
  apply Fin.ext
  have hv := congrArg Fin.val hc
  simp [centerSite] at hv ⊢
  omega

/-- The full energy sum itself has exactly the four neighbor effective fields. -/
theorem chain_energy_regroup (q : Fin (m + 1)) (h : Fin (m + 3) → ℝ)
    (J : Fin (m + 2) → ℝ) (p : Bool × ChainSector q) :
    chainEnergy h J ((chainRegroup q).symm p) =
      sectorEnergy (chainBase q h J)
        (fun j => neighborField (h (centerSite q)) (J q.castSucc) (J q.succ) j.1) p := by
  let v := chainAssemble q p
  let v₀ := chainAssemble q (false, p.2)
  have hsite (i : Fin (m + 3)) :
      h i * spinSign (v i) =
        (if i = centerSite q then h i * spinSign p.1 else 0) +
        (if i = centerSite q then 0 else h i * spinSign (v₀ i)) := by
    by_cases hi : i = centerSite q
    · subst i
      simp [v]
    · simp only [if_neg hi, zero_add]
      exact congrArg (fun b => h i * spinSign b) (chain_assemble_off_center q p i hi)
  have hedge (e : Fin (m + 2)) :
      J e * spinSign (v e.castSucc) * spinSign (v e.succ) =
        (if e = q.castSucc then J e * spinSign p.1 * spinSign p.2.1.1 else 0) +
        (if e = q.succ then J e * spinSign p.1 * spinSign p.2.1.2 else 0) +
        (if e = q.castSucc ∨ e = q.succ then 0
          else J e * spinSign (v₀ e.castSucc) * spinSign (v₀ e.succ)) := by
    by_cases hel : e = q.castSucc
    · subst e
      have her := left_edge_ne_right_edge q
      change J q.castSucc * spinSign (v (leftSite q)) * spinSign (v (centerSite q)) = _
      simp [v, her]
      ring
    · by_cases her : e = q.succ
      · subst e
        have hel' := (left_edge_ne_right_edge q).symm
        change J q.succ * spinSign (v (centerSite q)) * spinSign (v (rightSite q)) = _
        simp [v, hel']
      · simp only [if_neg hel, if_neg her, if_neg (not_or.mpr ⟨hel, her⟩),
          zero_add]
        rw [show v e.castSucc = v₀ e.castSucc from
          chain_assemble_off_center q p e.castSucc (edge_left_off_center q e her),
          show v e.succ = v₀ e.succ from
          chain_assemble_off_center q p e.succ (edge_right_off_center q e hel)]
  change (∑ i, h i * spinSign (v i)) +
    (∑ e, J e * spinSign (v e.castSucc) * spinSign (v e.succ)) = _
  simp_rw [hsite, hedge]
  simp only [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  change h (centerSite q) * spinSign p.1 +
    (∑ i, if i = centerSite q then 0 else h i * spinSign (v₀ i)) +
    (J q.castSucc * spinSign p.1 * spinSign p.2.1.1 +
      J q.succ * spinSign p.1 * spinSign p.2.1.2 +
      ∑ e, if e = q.castSucc ∨ e = q.succ then 0
        else J e * spinSign (v₀ e.castSucc) * spinSign (v₀ e.succ)) = _
  unfold sectorEnergy chainBase
  simp only [chain_regroup_symm]
  change _ = ((∑ i, if i = centerSite q then 0 else h i * spinSign (v₀ i)) +
    ∑ e, if e = q.castSucc ∨ e = q.succ then 0
      else J e * spinSign (v₀ e.castSucc) * spinSign (v₀ e.succ)) + _
  cases hz : p.1 <;>
    simp only [spinSign, neighborField, Bool.false_eq_true, if_false, if_true] <;> ring

/-- The diagonal representation is derived from the physical local sum. -/
theorem chain_hamiltonian_diagonal (h : Fin (m + 3) → ℝ) (J : Fin (m + 2) → ℝ) :
    chainHamiltonian h J = Matrix.diagonal (fun v => (chainEnergy h J v : ℂ)) := by
  unfold chainHamiltonian chainSiteZ
  simp only [Matrix.diagonal_mul_diagonal]
  ext v w
  by_cases hvw : v = w
  · subst w
    simp [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      chainEnergy, Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_mul, mul_assoc]
  · simp [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.smul_apply, hvw]

/-- Every actual open chain feeds the concrete three-site tensor Hamiltonian. -/
theorem chain_hamiltonian_regroup (q : Fin (m + 1)) (h : Fin (m + 3) → ℝ)
    (J : Fin (m + 2) → ℝ) :
    relabelGate (chainRegroup q) (chainHamiltonian h J) =
      localZZHamiltonian (chainBase q h J) (h (centerSite q)) (J q.castSucc) (J q.succ) := by
  rw [chain_hamiltonian_diagonal, local_zz_hamiltonian_diagonal]
  ext p r
  by_cases hpr : p = r
  · subst r
    simp only [relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.diagonal_apply_eq]
    exact congrArg (fun x : ℝ => (x : ℂ)) (chain_energy_regroup q h J p)
  · have hsymm : (chainRegroup q).symm p ≠ (chainRegroup q).symm r :=
      fun he => hpr ((chainRegroup q).symm.injective he)
    change chainAssemble q p ≠ chainAssemble q r at hsymm
    simp [relabelGate, Matrix.diagonal_apply, hpr, hsymm]

end QuantumAlgorithmResearch.DenseHistory
