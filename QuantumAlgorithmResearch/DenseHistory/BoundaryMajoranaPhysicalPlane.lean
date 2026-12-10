import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaPlaneAction
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaGivensWord
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-!
The actual five-tag RX and nine-tag adjacent ZZ words are precisely the
neighboring rotations of the public X-prefix Majoranas. Algebra.onsite_pair
and Algebra.adjacent_pair both give gamma_a gamma_b = -i times the original
Pauli operator, fixing the sign of the finite GaussianRat payload.

Two directions are kept distinct. U A(v) U-adjoint has the coefficient
plane [[C,S],[-S,C]], where C=c^2-s^2 and S=2cs. The pullback of the
observable after actual forward execution, U-adjoint A(v) U, has s replaced
by -s. Both are exact complete physical-register matrix identities. The
Run version below executes the literal inverse word after the observable
and actual forward word, on an arbitrary full input vector. Multiplication
by A(v) in that identity is a proof-side observable, not an emitted gate.

The circle is derived in real coordinates from the supplied rational
circle equation. It is needed for legality/unitarity and literal-inverse
identification, not for the finite-word/plane matrix equality. No caller
action, CAR, or success law is supplied. Fin n and Fin(n-1) retain the
actual original register: n=1 has onsite RX but no adjacent bond; n=0 has
neither endpoint. At n=0 the empty Majorana linear observable is zero,
and is not the original empty-tensor boundary observable I.

No ODE, global schedule, fixed alphabet, or general G5 claim is added.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaPhysicalPlane

open Matrix TaylorFiniteInstructions FiniteKnownControlWord
open BoundaryMajoranaAlgebra BoundaryMajoranaLinear BoundaryMajoranaPlaneAction
open scoped Classical BigOperators Matrix.Norms.L2Operator

private theorem onsite_ne {n : ℕ} (j : Fin n) :
    ((j,false) : MajoranaIndex n) ≠ (j,true) := by simp

private theorem adjacent_ne {n : ℕ} (j : Fin (n-1)) :
    ((bondLeft j,true) : MajoranaIndex n) ≠ (bondRight j,false) := by simp

theorem real_circle (z : GaussianRat) (hz : z.1^2+z.2^2=1) :
    (z.1:ℝ)^2+(z.2:ℝ)^2=1 := by exact_mod_cast hz

/-- gamma_(2j) gamma_(2j+1)=-i X_j, with the actual word's phase. -/
theorem rxWord_eq_rotation {n : ℕ} (j : Fin n) (z : GaussianRat) :
    matrix (BoundaryMajoranaGivensWord.rxWord j z)=
      BoundaryMajoranaPlaneAction.rotation (j,false) (j,true) (z.1:ℝ) (z.2:ℝ) := by
  rw [BoundaryMajoranaGivensWord.rxWord_matrix]
  simp only [BoundaryMajoranaPlaneAction.rotation,bivector,onsite_pair,
    Complex.ofReal_ratCast,smul_smul,mul_comm]

/-- gamma_(2j+1) gamma_(2j+2)=-i Z_j Z_(j+1), on the same n wires. -/
theorem rzzWord_eq_rotation {n : ℕ} (j : Fin (n-1)) (z : GaussianRat) :
    matrix (BoundaryMajoranaGivensWord.rzzWord j z)=
      BoundaryMajoranaPlaneAction.rotation (bondLeft j,true) (bondRight j,false) (z.1:ℝ) (z.2:ℝ) := by
  rw [BoundaryMajoranaGivensWord.rzzWord_matrix]
  unfold BoundaryMajoranaPlaneAction.rotation bivector
  rw [adjacent_pair (bondLeft j) (bondRight j) rfl]
  simp only [Complex.ofReal_ratCast,smul_smul,mul_comm]
  rfl

theorem rxWord_inverse_eq_rotation {n : ℕ} (j : Fin n) (z : GaussianRat)
    (hz : z.1^2+z.2^2=1) :
    matrix (wordAdjoint (BoundaryMajoranaGivensWord.rxWord j z))=
      BoundaryMajoranaPlaneAction.rotation (j,false) (j,true) (z.1:ℝ) (-(z.2:ℝ)) := by
  rw [BoundaryMajoranaGivensWord.rxWord_inverse_matrix j z hz,rxWord_eq_rotation,
    rotation_adjoint_eq _ _ _ _ (onsite_ne j)]

theorem rzzWord_inverse_eq_rotation {n : ℕ} (j : Fin (n-1)) (z : GaussianRat)
    (hz : z.1^2+z.2^2=1) :
    matrix (wordAdjoint (BoundaryMajoranaGivensWord.rzzWord j z))=
      BoundaryMajoranaPlaneAction.rotation (bondLeft j,true) (bondRight j,false) (z.1:ℝ) (-(z.2:ℝ)) := by
  rw [BoundaryMajoranaGivensWord.rzzWord_inverse_matrix j z hz,rzzWord_eq_rotation,
    rotation_adjoint_eq _ _ _ _ (adjacent_ne j)]

/-- An exact full-state Run identity, before requiring the word to be unitary. -/
theorem rx_run {n : ℕ} (j : Fin n) (z : GaussianRat) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    Run 1 (reflectionCompile ((BoundaryMajoranaGivensWord.rxWord j z).map interpret)) ψ=
      BoundaryMajoranaPlaneAction.rotation (j,false) (j,true) (z.1:ℝ) (z.2:ℝ)*ᵥψ := by
  simpa only [matrix,run_reflectionCompile,ApplyGate] using
    congrArg (fun M : Matrix (Reg n) (Reg n) ℂ => M*ᵥψ) (rxWord_eq_rotation j z)

theorem rzz_run {n : ℕ} (j : Fin (n-1)) (z : GaussianRat) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    Run 1 (reflectionCompile ((BoundaryMajoranaGivensWord.rzzWord j z).map interpret)) ψ=
      BoundaryMajoranaPlaneAction.rotation (bondLeft j,true) (bondRight j,false) (z.1:ℝ) (z.2:ℝ)*ᵥψ := by
  simpa only [matrix,run_reflectionCompile,ApplyGate] using
    congrArg (fun M : Matrix (Reg n) (Reg n) ℂ => M*ᵥψ) (rzzWord_eq_rotation j z)

/-- Active observable conjugation U A U-adjoint. This is the direction
used to push a linear combination toward a single Majorana. -/
theorem rx_conjugate_observable {n : ℕ} (j : Fin n) (z : GaussianRat)
    (hz : z.1^2+z.2^2=1) (v : MajoranaIndex n → ℝ) :
    matrix (BoundaryMajoranaGivensWord.rxWord j z)*observable v*
      (matrix (BoundaryMajoranaGivensWord.rxWord j z))ᴴ=
        observable (updateCoefficients (j,false) (j,true) (z.1:ℝ) (z.2:ℝ) v) := by
  rw [rxWord_eq_rotation]
  exact conjugate_observable _ _ _ _ v (onsite_ne j) (real_circle z hz)

theorem rzz_conjugate_observable {n : ℕ} (j : Fin (n-1)) (z : GaussianRat)
    (hz : z.1^2+z.2^2=1) (v : MajoranaIndex n → ℝ) :
    matrix (BoundaryMajoranaGivensWord.rzzWord j z)*observable v*
      (matrix (BoundaryMajoranaGivensWord.rzzWord j z))ᴴ=
        observable (updateCoefficients (bondLeft j,true) (bondRight j,false)
          (z.1:ℝ) (z.2:ℝ) v) := by
  rw [rzzWord_eq_rotation]
  exact conjugate_observable _ _ _ _ v (adjacent_ne j) (real_circle z hz)

/-- Physical Heisenberg pullback, with the actual literal inverse. The
coefficient-plane sine changes sign, rather than reusing the active update. -/
theorem rx_pullback_observable {n : ℕ} (j : Fin n) (z : GaussianRat)
    (hz : z.1^2+z.2^2=1) (v : MajoranaIndex n → ℝ) :
    matrix (wordAdjoint (BoundaryMajoranaGivensWord.rxWord j z))*observable v*
      matrix (BoundaryMajoranaGivensWord.rxWord j z)=
        observable (updateCoefficients (j,false) (j,true) (z.1:ℝ) (-(z.2:ℝ)) v) := by
  rw [rxWord_inverse_eq_rotation j z hz,rxWord_eq_rotation]
  have hc : (z.1:ℝ)^2+(-(z.2:ℝ))^2=1 := by
    simpa only [neg_sq] using real_circle z hz
  simpa only [rotation_adjoint_eq _ _ _ _ (onsite_ne j),neg_neg] using
    conjugate_observable (j,false) (j,true) (z.1:ℝ) (-(z.2:ℝ)) v (onsite_ne j) hc

theorem rzz_pullback_observable {n : ℕ} (j : Fin (n-1)) (z : GaussianRat)
    (hz : z.1^2+z.2^2=1) (v : MajoranaIndex n → ℝ) :
    matrix (wordAdjoint (BoundaryMajoranaGivensWord.rzzWord j z))*observable v*
      matrix (BoundaryMajoranaGivensWord.rzzWord j z)=
        observable (updateCoefficients (bondLeft j,true) (bondRight j,false)
          (z.1:ℝ) (-(z.2:ℝ)) v) := by
  rw [rzzWord_inverse_eq_rotation j z hz,rzzWord_eq_rotation]
  have hc : (z.1:ℝ)^2+(-(z.2:ℝ))^2=1 := by
    simpa only [neg_sq] using real_circle z hz
  simpa only [rotation_adjoint_eq _ _ _ _ (adjacent_ne j),neg_neg] using
    conjugate_observable (bondLeft j,true) (bondRight j,false)
      (z.1:ℝ) (-(z.2:ℝ)) v (adjacent_ne j) hc

/-- The complete actual forward/inverse Run sandwich on every full vector,
including dirty spectators and unnormalized or entangled inputs. -/
theorem rx_run_pullback {n : ℕ} (j : Fin n) (z : GaussianRat)
    (hz : z.1^2+z.2^2=1) (v : MajoranaIndex n → ℝ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    Run 1 (reflectionCompile ((wordAdjoint (BoundaryMajoranaGivensWord.rxWord j z)).map interpret))
      (observable v*ᵥRun 1
        (reflectionCompile ((BoundaryMajoranaGivensWord.rxWord j z).map interpret)) ψ)=
      observable (updateCoefficients (j,false) (j,true) (z.1:ℝ) (-(z.2:ℝ)) v)*ᵥψ := by
  have hh := congrArg (fun M : Matrix (Reg n) (Reg n) ℂ => M*ᵥψ)
    (rx_pullback_observable j z hz v)
  simpa only [matrix,run_reflectionCompile,ApplyGate,← Matrix.mulVec_mulVec] using hh

theorem rzz_run_pullback {n : ℕ} (j : Fin (n-1)) (z : GaussianRat)
    (hz : z.1^2+z.2^2=1) (v : MajoranaIndex n → ℝ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    Run 1 (reflectionCompile ((wordAdjoint (BoundaryMajoranaGivensWord.rzzWord j z)).map interpret))
      (observable v*ᵥRun 1
        (reflectionCompile ((BoundaryMajoranaGivensWord.rzzWord j z).map interpret)) ψ)=
      observable (updateCoefficients (bondLeft j,true) (bondRight j,false)
        (z.1:ℝ) (-(z.2:ℝ)) v)*ᵥψ := by
  have hh := congrArg (fun M : Matrix (Reg n) (Reg n) ℂ => M*ᵥψ)
    (rzz_pullback_observable j z hz v)
  simpa only [matrix,run_reflectionCompile,ApplyGate,← Matrix.mulVec_mulVec] using hh

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaPhysicalPlane
