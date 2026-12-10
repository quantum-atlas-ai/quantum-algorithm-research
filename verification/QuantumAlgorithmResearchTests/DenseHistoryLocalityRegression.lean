import QuantumAlgorithmResearch.DenseHistory.LocalityComparison
import QuantumAlgorithmResearch.DenseHistory.ThreeSiteClifford
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs

/-! Static certificates are consumed by actual signed-time, full/cut matrix evolutions.
The finite fixture has a nonzero retained interaction, discarded boundary bond,
and far field. The symbolic clock consumer supplies no dynamical locality premise. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section
open MeasureTheory Matrix Set


open scoped BigOperators Interval Matrix.Norms.L2Operator ComplexOrder
open QuantumAlgorithmResearch.DenseHistory.FilteredEvolution

namespace QuantumAlgorithmResearchTests.DenseHistoryLocalityRegression

abbrev Spin := Matrix (Reg 3) (Reg 3) ℂ

def word (j : Fin 6) : PauliWord 3 :=
  ![![Qatlib.Concepts.PauliClifford.PauliAlgebra.Pauli1.Y, .I, .I], ![Qatlib.Concepts.PauliClifford.PauliAlgebra.Pauli1.X, .I, .I], ![Qatlib.Concepts.PauliClifford.PauliAlgebra.Pauli1.I, .X, .I],
    ![Qatlib.Concepts.PauliClifford.PauliAlgebra.Pauli1.Z, .Z, .I], ![Qatlib.Concepts.PauliClifford.PauliAlgebra.Pauli1.I, .I, .X], ![Qatlib.Concepts.PauliClifford.PauliAlgebra.Pauli1.I, .Z, .Z] ] j

def op (j : Fin 6) : Spin := pauliWordOp 3 (word j)

theorem op_hermitian (j : Fin 6) : (op j).IsHermitian := pauliWordOp_herm 3 (word j)

theorem op_norm (j : Fin 6) : ‖op j‖ = 1 :=
  CStarRing.norm_of_mem_unitary (pauliWordOp_unitary 3 (word j))

private theorem op_commutes (i j : Fin 6)
    (h : symplecticForm (symplecticX (word i), symplecticZ (word i))
      (symplecticX (word j), symplecticZ (word j)) = 0) : Commute (op i) (op j) := by
  have hs := pauliWordOp_symplectic 3 (word i) (word j)
  change op i*op j = _ at hs
  rw [h] at hs
  simpa [Commute, SemiconjBy, op] using hs

def neighbors (i : Fin 4) : Finset (Fin 4) := ![{1,3}, {0,3}, {3}, {0,1,2}] i

def family : CommutationFamily (Fin 4) (Reg 3) where
  term i := op i.castSucc.castSucc
  coefficient := ![0,1,-1,1]
  neighbors := neighbors
  hermitian i := op_hermitian _
  norm_le_one i := (op_norm _).le
  commutes_off i j hij := by
    apply op_commutes
    fin_cases i <;> fin_cases j <;> first | decide | simp [neighbors] at hij

def weights : Fin 4 → ℝ := ![2,2,1,2]

def full : Spin := family.hamiltonian+op 4+op 5

theorem full_hermitian : full.IsHermitian :=
  (family.hamiltonian_hermitian.add (op_hermitian 4)).add (op_hermitian 5)

private theorem weight_pos (i : Fin 4) : 0 < weights i := by fin_cases i <;> norm_num [weights]

private theorem rows (i : Fin 4) :
    2*∑ j ∈ family.neighbors i, |family.coefficient j| * (weights i/weights j) ≤ 8 := by
  fin_cases i <;> norm_num [family, neighbors, weights, Finset.sum_insert, Finset.sum_singleton,
    Matrix.cons_val_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private theorem boundary_commutes (i : Fin 4) (hi : i ≠ 2) :
    Commute (family.term i) (op 4+op 5) := by
  apply Commute.add_right <;> apply op_commutes <;>
    fin_cases i <;> first | decide | contradiction

private theorem initial (i : Fin 4) :
    weights i * ‖pfComm (family.term i) (full-family.hamiltonian)‖ ≤ 2 := by
  have hb : full-family.hamiltonian = op 4+op 5 := by unfold full; abel
  rw [hb]
  by_cases hi : i = 2
  · subst i
    have h4 : Commute (family.term 2) (op 4) := op_commutes 2 4 (by decide)
    have he : pfComm (family.term 2) (op 4+op 5) = pfComm (family.term 2) (op 5) := by
      unfold pfComm
      rw [Matrix.mul_add, Matrix.add_mul, h4.eq]
      abel
    rw [he]
    have h := commutator_norm (family.term 2) (op 5)
    simpa [family, weights, op_norm] using h
  · have h := boundary_commutes i hi
    simp only [pfComm, h.eq, sub_self, norm_zero, mul_zero]
    norm_num


/-- Nonvacuity: the discarded bond has an actual nonzero boundary commutator. -/
example : ‖pfComm (family.term 2) (full-family.hamiltonian)‖ = 2 := by
  have hb : full-family.hamiltonian = op 4+op 5 := by unfold full; abel
  have h4 : Commute (op 2) (op 4) := op_commutes 2 4 (by decide)
  have h5 : op 5*op 2 = -(op 2*op 5) := by
    have h := pauliWordOp_symplectic 3 (word 5) (word 2)
    have hs : symplecticForm (symplecticX (word 5), symplecticZ (word 5))
      (symplecticX (word 2), symplecticZ (word 2)) = 1 := by decide
    simpa only [op, hs, zmod2_val_one, pow_one, neg_one_smul] using h
  have he : pfComm (family.term 2) (full-family.hamiltonian) = (2:ℝ) • (op 2*op 5) := by
    rw [hb]
    change op 2*(op 4+op 5)-(op 4+op 5)*op 2 = _
    rw [Matrix.mul_add, Matrix.add_mul, h4.eq, h5]
    module
  have hn : ‖op 2*op 5‖ = 1 := CStarRing.norm_of_mem_unitary
    (Submonoid.mul_mem _ (pauliWordOp_unitary 3 (word 2)) (pauliWordOp_unitary 3 (word 5)))
  rw [he, norm_smul, hn]
  norm_num

/-- The two-site cut of an actual connected three-site chain, at either sign of time. -/
example (t : ℝ) :
    ‖(hamiltonianDynamics full full_hermitian).flow t (op 0)-
      (hamiltonianDynamics (op 1-op 2+op 3)
        (((op_hermitian 1).sub (op_hermitian 2)).add (op_hermitian 3))).flow t (op 0)‖ ≤
      |t| * Real.exp (8*|t|) := by
  have hK : family.hamiltonian = op 1-op 2+op 3 := by
    simp [CommutationFamily.hamiltonian, family, Fin.sum_univ_succ, sub_eq_add_neg, add_assoc]
  have h := family.locality_bound full full_hermitian weights weight_pos 2 8
    (by norm_num) (by norm_num) rows initial t 0
  change ‖(hamiltonianDynamics full full_hermitian).flow t (op 0)-
      (hamiltonianDynamics family.hamiltonian family.hamiltonian_hermitian).flow t (op 0)‖ ≤
      |t| * ((2:ℝ)/2) * Real.exp (8*|t|) at h
  simp only [hamiltonianDynamics_apply] at h ⊢
  rw [hK] at h
  norm_num only [div_self (by norm_num : (2:ℝ) ≠ 0), mul_one] at h
  exact h

variable {L : Type*} {I : Type} [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I]

/-- Literal final integral and finite clock: locality is supplied only as static data. -/
example (f : CommutationFamily L I) (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (w : L → ℝ) (hw : ∀ i, 0 < w i) (c v : ℝ) (hc : 0 ≤ c) (hv : 0 ≤ v)
    (hrow : ∀ i, 2*∑ j ∈ f.neighbors i, |f.coefficient j| * (w i/w j) ≤ v)
    (hinit : ∀ i, w i * ‖f.term i*(H-f.hamiltonian)-(H-f.hamiltonian)*f.term i‖ ≤ c)
    (i : L) (ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1)
    (N m d : ℕ) (hN : 0 < N) (hm : 1 ≤ m) (hd : Odd d) (Δ g T α : ℝ)
    (hΔ : 0 < Δ) (hg : 4/(∫ u : ℝ, Real.sinc u^(2*m)) ≤ g) (hT : 0 ≤ T)
    (hα : ‖f.hamiltonian‖ ≤ α)
    (hgap : ∀ E F : ℝ, 0 < |E-F| → |E-F| < Δ →
      energyProjector H hH E*f.term i*energyProjector H hH F = 0) :
    let S := (4*m : ℝ)/Δ
    |(∫ t in 0..T, (Matrix.trace
      ((NormedSpace.exp (t • (Complex.I • H))*f.term i*
        NormedSpace.exp ((-t) • (Complex.I • H)))*ρ)).re)-
      (Matrix.trace (Clock.polynomialClock f.dynamics N m d g T S (f.term i)*ρ)).re| ≤
        (9*T/(4 : ℝ)^m)*‖f.term i‖ +
          (T+2*S)*((T+S)*(c/w i)*Real.exp (v*(T+S))) +
          ((g-4/(∫ u : ℝ, Real.sinc u^(2*m)))+g*((m+1+2*α*S)/N+(2*m : ℕ)*
            ((2 : ℝ)^(2*d+2)/(Nat.factorial (2*d+3) : ℝ))))*(T+2*S)*‖f.term i‖ :=
  f.bohrGap_clock_budget H hH w hw c v hc hv hrow hinit i ρ hρ ht
    N m d hN hm hd Δ g T α hΔ hg hT hα hgap

end QuantumAlgorithmResearchTests.DenseHistoryLocalityRegression
