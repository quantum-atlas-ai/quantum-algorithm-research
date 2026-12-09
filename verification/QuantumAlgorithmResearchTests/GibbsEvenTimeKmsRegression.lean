import QuantumAlgorithmResearch.GibbsParentHamiltonian.EvenTimeKmsAlgebra

/-! Literal consumers of the same-weight even-time algebra, before physical instantiation. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {D : ℕ}

example (ρ U A B : Operator D) (hU : Uᴴ * U = 1)
    (hUr : Commute U (fourthRoot ρ)) :
    kmsInner ρ (U * A) (U * B) = kmsInner ρ A B :=
  kmsInner_unitary_mul_even ρ U A B hU hUr

example (ρ U A B : Operator D) (hU : Uᴴ * U = 1)
    (hUr : Commute U (fourthRoot ρ)) :
    kmsInner ρ (A * U) (B * U) = kmsInner ρ A B :=
  kmsInner_mul_unitary_even ρ U A B hU hUr

example (ρ U A B : Operator D) (hU : Uᴴ * U = 1)
    (hUr : Commute U (fourthRoot ρ)) :
    kmsInner ρ (Uᴴ * A * Uᴴ) (U * B * U) =
      kmsInner ρ ((Uᴴ * Uᴴ) * A * (Uᴴ * Uᴴ)) B :=
  kmsInner_halfTime_cross_even ρ U A B hU hUr

example (ρ Q U Y : Operator D) (hU : Uᴴ * U = 1)
    (hUr : Commute U (fourthRoot ρ)) (hQU : Q * U = Uᴴ * Q) :
    kmsNorm ρ (Q * U * Y - Y * (Q * U)) =
      kmsNorm ρ (Uᴴ * (Q * Y) * Uᴴ - Y * Q) :=
  kmsNorm_commutator_reversed_unitary_even ρ Q U Y hU hUr hQU

-- No positivity of rho or Hermiticity of Q is hidden in this exact identity.
example (ρ Q W Y : Operator D) (hW : Wᴴ * W = 1)
    (hWr : Commute W (fourthRoot ρ)) (hQW : Q * W = Wᴴ * Q) :
    (kmsNorm ρ (Q * (W * W) * Y - Y * (Q * (W * W))) ^ 2 +
        kmsNorm ρ (Q * (Wᴴ * Wᴴ) * Y - Y * (Q * (Wᴴ * Wᴴ))) ^ 2) / 2 -
      kmsNorm ρ (Q * Y - Y * Q) ^ 2 =
        -(kmsInner ρ (Q * (W * Y * Wᴴ - Wᴴ * Y * W))
          ((W * Y * Wᴴ - Wᴴ * Y * W) * Q)).re :=
  kmsNorm_commutator_even_identity ρ Q W Y hW hWr hQW

example {ρ : Operator D} (hρ : ρ.PosDef) (Q W Y : Operator D)
    (hW : Wᴴ * W = 1) (hWr : Commute W (fourthRoot ρ))
    (hQW : Q * W = Wᴴ * Q) :
    (kmsNorm ρ (Q * (W * W) * Y - Y * (Q * (W * W))) ^ 2 +
        kmsNorm ρ (Q * (Wᴴ * Wᴴ) * Y - Y * (Q * (Wᴴ * Wᴴ))) ^ 2) / 2 ≤
      kmsNorm ρ (Q * Y - Y * Q) ^ 2 +
        ((‖sharp ρ Q‖ ^ 2 + ‖flat ρ Q‖ ^ 2) / 2) *
          kmsNorm ρ (W * Y * Wᴴ - Wᴴ * Y * W) ^ 2 :=
  kmsNorm_commutator_even_le hρ Q W Y hW hWr hQW

-- The half-step reverses in both directions, including singular proposals Q.
example (Q W : Operator D) (hW : Wᴴ * W = 1)
    (hQW : Q * W = Wᴴ * Q) : Q * Wᴴ = W * Q :=
  reverse_unitary_star_even Q W hW hQW

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.kmsInner_halfTime_cross_even
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.kmsNorm_commutator_even_identity
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.kmsNorm_commutator_even_le
