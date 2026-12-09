import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaGenerator
import QuantumAlgorithmResearch.DenseHistory.FilteredHamiltonian
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Concepts.HhlAlgorithms.GridExactHHL

/-!
Continuous semantics of the actual full-chain Majorana row generator.
The real coefficient column evolves by exp(t K-transpose), and its observable
is exactly the original positive-sign Heisenberg flow on the original n spins.
Closure is derived from the physical Generator theorem, not supplied as a law.

The proof transports the real matrix exponential through a finite-dimensional
real linear map, then differentiates a moving physical frame. All real times,
signed/zero h and J, arbitrary real coefficient vectors, and n=0 are included.
At n=0 the empty Majorana observable is zero; the original empty-tensor boundary
observable remains I. No numerical approximation, integral, gap, circuit or
runtime claim follows from this exact continuous identity.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaFlow

open Matrix BoundaryMajoranaAlgebra BoundaryMajoranaLinear
open scoped Classical BigOperators Matrix.Norms.L2Operator

noncomputable section

/-- The actual row generator, transposed for a real column of coefficients. -/
def coefficientGenerator (n : ℕ) (h J : ℕ → ℝ) :
    Matrix (MajoranaIndex n) (MajoranaIndex n) ℝ :=
  Matrix.transpose (BoundaryMajoranaGenerator.K n h J)

def coefficients (n : ℕ) (h J : ℕ → ℝ) (v : MajoranaIndex n → ℝ) (t : ℝ) :
    MajoranaIndex n → ℝ :=
  NormedSpace.exp (t • coefficientGenerator n h J) *ᵥ v

private theorem observable_real {n : ℕ} (v : MajoranaIndex n → ℝ) :
    observable v = ∑ u : MajoranaIndex n, v u • gamma u := by
  simp only [observable, Complex.coe_smul]

private theorem observable_add {n : ℕ} (v w : MajoranaIndex n → ℝ) :
    observable (v+w) = observable v+observable w := by
  simp only [observable_real, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private theorem observable_smul {n : ℕ} (r : ℝ) (v : MajoranaIndex n → ℝ) :
    observable (r • v) = r • observable v := by
  simp only [observable_real, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private def adLinear (n : ℕ) (h J : ℕ → ℝ) :
    Matrix (Reg n) (Reg n) ℂ →ₗ[ℝ] Matrix (Reg n) (Reg n) ℂ :=
  pfAdPowerLinear (Complex.I • FilteredEvolution.PauliChain.full n h J) 1

private theorem adLinear_apply (n : ℕ) (h J : ℕ → ℝ)
    (B : Matrix (Reg n) (Reg n) ℂ) :
    adLinear n h J B =
      Complex.I • pfComm (FilteredEvolution.PauliChain.full n h J) B := by
  change pfAdPower (Complex.I • FilteredEvolution.PauliChain.full n h J) B 1 = _
  rw [pfAdPower_succ, pfAdPower_zero]
  simp only [pfComm, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

/-- Actual physical closure on every real coefficient column. The transpose
is obtained by commuting the two finite sums, not chosen as an ODE premise. -/
theorem observable_commutator (n : ℕ) (h J : ℕ → ℝ)
    (v : MajoranaIndex n → ℝ) :
    Complex.I • pfComm (FilteredEvolution.PauliChain.full n h J) (observable v) =
      observable (coefficientGenerator n h J *ᵥ v) := by
  calc
    _ = adLinear n h J (∑ u : MajoranaIndex n, v u • gamma u) := by
      rw [adLinear_apply, observable_real]
    _ = ∑ u : MajoranaIndex n, ∑ w : MajoranaIndex n,
        (v u*BoundaryMajoranaGenerator.K n h J u w) • gamma w := by
      simp only [map_sum, map_smul, adLinear_apply,
        BoundaryMajoranaGenerator.full_commutator, Finset.smul_sum, smul_smul]
    _ = ∑ w : MajoranaIndex n, ∑ u : MajoranaIndex n,
        (v u*BoundaryMajoranaGenerator.K n h J u w) • gamma w := Finset.sum_comm
    _ = _ := by
      rw [observable_real]
      simp only [coefficientGenerator, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Finset.sum_smul, mul_comm]

/-- Matrix-to-observable linear transport for one fixed real input vector.
Its continuity is finite-dimensional and is used only for an exact chain rule. -/
private def imageLinear (n : ℕ) (v : MajoranaIndex n → ℝ) :
    Matrix (MajoranaIndex n) (MajoranaIndex n) ℝ →ₗ[ℝ]
      Matrix (Reg n) (Reg n) ℂ where
  toFun A := observable (A *ᵥ v)
  map_add' A B := by
    rw [Matrix.add_mulVec, observable_add]
  map_smul' r A := by
    rw [Matrix.smul_mulVec, observable_smul]
    simp only [RingHom.id_apply]

/-- The real matrix exponential gives the physical commutator derivative
after the exact observable map, without any real-to-complex exp substitution. -/
theorem observable_coefficients_hasDerivAt (n : ℕ) (h J : ℕ → ℝ)
    (v : MajoranaIndex n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => observable (coefficients n h J v s))
      (Complex.I • pfComm (FilteredEvolution.PauliChain.full n h J)
        (observable (coefficients n h J v t))) t := by
  let T := imageLinear n v
  have hd := T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (coefficientGenerator n h J) t)
  have hc : HasDerivAt (fun s : ℝ => observable (coefficients n h J v s))
      (observable (coefficientGenerator n h J *ᵥ coefficients n h J v t)) t := by
    simp only [coefficients, Matrix.mulVec_mulVec]
    exact hd
  rwa [← observable_commutator n h J (coefficients n h J v t)] at hc

/-- The actual full-chain Heisenberg flow is the observable of the real
coefficient solution exp(t K-transpose) v, for all real t and all n. -/
theorem actualfullflow_observable (n : ℕ) (h J : ℕ → ℝ)
    (v : MajoranaIndex n → ℝ) (t : ℝ) :
    (FilteredEvolution.hamiltonianDynamics
      (FilteredEvolution.PauliChain.full n h J)
      (FilteredEvolution.PauliChain.full_hermitian n h J)).flow t (observable v) =
      observable (NormedSpace.exp (t •
        Matrix.transpose (BoundaryMajoranaGenerator.K n h J)) *ᵥ v) := by
  by_cases hn : n=0
  · subst n
    simp only [observable_zero_qubits, map_zero]
  · let H := FilteredEvolution.PauliChain.full n h J
    let X := Complex.I • H
    let B : ℝ → Matrix (Reg n) (Reg n) ℂ :=
      fun s => observable (coefficients n h J v s)
    let P : ℝ → Matrix (Reg n) (Reg n) ℂ :=
      fun s => NormedSpace.exp (s • X)
    let Q : ℝ → Matrix (Reg n) (Reg n) ℂ :=
      fun s => NormedSpace.exp ((-s) • X)
    let C : ℝ → Matrix (Reg n) (Reg n) ℂ := fun s => Q s*B s*P s
    have hB (s : ℝ) : HasDerivAt B (X*B s-B s*X) s := by
      have hd := observable_coefficients_hasDerivAt n h J v s
      change HasDerivAt B (Complex.I • pfComm H (B s)) s at hd
      have he : Complex.I • pfComm H (B s)=X*B s-B s*X := by
        simp only [X, pfComm, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      rwa [he] at hd
    have hP (s : ℝ) : HasDerivAt P (X*P s) s :=
      hasDerivAt_exp_smul_const' (𝕂 := ℝ) X s
    have hQ (s : ℝ) : HasDerivAt Q (-(Q s*X)) s := by
      have hd := (hasDerivAt_exp_smul_const (𝕂 := ℝ) X (-s)).scomp s
        (hasDerivAt_id s).neg
      change HasDerivAt Q ((-1 : ℝ) • (Q s*X)) s at hd
      simpa only [neg_one_smul] using hd
    have hC (s : ℝ) : HasDerivAt C 0 s := by
      have hd := ((hQ s).mul (hB s)).mul (hP s)
      simp only [Pi.mul_apply] at hd
      convert hd using 1
      noncomm_ring
    have hconst := is_const_of_deriv_eq_zero
      (fun s => (hC s).differentiableAt) (fun s => (hC s).deriv) t 0
    have hzero : C 0=observable v := by
      simp [C, P, Q, B, coefficients]
    rw [hzero] at hconst
    change Q t*B t*P t=observable v at hconst
    have hinv : P t*Q t=1 := by
      change NormedSpace.exp (t • X)*NormedSpace.exp ((-t) • X)=1
      rw [← Matrix.exp_add_of_commute _ _
        (((Commute.refl X).smul_left t).smul_right (-t)),
        ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
    have htransport := congrArg (fun A : Matrix (Reg n) (Reg n) ℂ => P t*A*Q t) hconst
    change P t*(Q t*B t*P t)*Q t=P t*observable v*Q t at htransport
    have hcancel : P t*(Q t*B t*P t)*Q t=B t := by
      calc
        _ = (P t*Q t)*B t*(P t*Q t) := by simp only [Matrix.mul_assoc]
        _ = B t := by rw [hinv, Matrix.one_mul, Matrix.mul_one]
    rw [hcancel] at htransport
    rw [FilteredEvolution.hamiltonianDynamics_apply]
    change P t*observable v*Q t=B t
    exact htransport.symm

end

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaFlow
