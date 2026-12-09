import QuantumAlgorithmResearch.GibbsParentHamiltonian.CommutingIncidentSum
import QuantumAlgorithmResearch.GibbsParentHamiltonian.WordCommutatorBounds
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily


open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder
open scoped Matrix.Norms.L2Operator

set_option autoImplicit false

-- The right-hand norm is the actual induced Euclidean operator norm.
example {D : ℕ} (ρ A Y : Operator D) (hρ : ρ.PosDef) :
    kmsNorm ρ (A * Y) ≤
      ‖fourthRoot ρ * A * (fourthRoot ρ)⁻¹‖ * kmsNorm ρ Y :=
  kmsNorm_mul_left_le_sharp hρ A Y

example {D : ℕ} (ρ A Y : Operator D) (hρ : ρ.PosDef) :
    kmsNorm ρ (Y * A) ≤
      ‖(fourthRoot ρ)⁻¹ * A * fourthRoot ρ‖ * kmsNorm ρ Y :=
  kmsNorm_mul_right_le_flat hρ A Y

-- Both modular costs survive the noncommutative product rule.
example {D : ℕ} {ρ : Operator D} (hρ : ρ.PosDef) (A B Y : Operator D) :
    kmsNorm ρ (A * B * Y - Y * (A * B)) ≤
      ‖fourthRoot ρ * A * (fourthRoot ρ)⁻¹‖ * kmsNorm ρ (B * Y - Y * B) +
      ‖(fourthRoot ρ)⁻¹ * B * fourthRoot ρ‖ * kmsNorm ρ (A * Y - Y * A) := by
  simpa only [sharp, flat] using kmsNorm_product_commutator_le hρ A B Y

example {D : ℕ} {ρ : Operator D} (hρ : ρ.PosDef) (L A R Y : Operator D) :
    kmsNorm ρ (L * (A * Y - Y * A) * R) ≤
      (‖fourthRoot ρ * L * (fourthRoot ρ)⁻¹‖ *
        ‖(fourthRoot ρ)⁻¹ * R * fourthRoot ρ‖) * kmsNorm ρ (A * Y - Y * A) := by
  simpa only [sharp, flat] using kmsNorm_sandwiched_commutator_le hρ L A R Y

-- The actual Gibbs root and actual matrix exponentials, with opposite signs.
example {D : ℕ} (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    fourthRoot (hermGibbs H hH β) * A * (fourthRoot (hermGibbs H hH β))⁻¹ =
      NormedSpace.exp (((-β / 4 : ℝ) : ℂ) • H) * A *
        NormedSpace.exp (((β / 4 : ℝ) : ℂ) • H) :=
  sharp_hermGibbs_eq_matrixExp_conj H hH β A

example {D : ℕ} (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    (fourthRoot (hermGibbs H hH β))⁻¹ * A * fourthRoot (hermGibbs H hH β) =
      NormedSpace.exp (((β / 4 : ℝ) : ℂ) • H) * A *
        NormedSpace.exp (((-β / 4 : ℝ) : ℂ) • H) :=
  flat_hermGibbs_eq_matrixExp_conj H hH β A

example {D : ℕ} (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A Y : Operator D) (hA : A.IsHermitian) :
    kmsNorm (hermGibbs H hH β) (A * Y - Y * A) ≤
      2 * ‖NormedSpace.exp (((-β / 4 : ℝ) : ℂ) • H) * A *
        NormedSpace.exp (((β / 4 : ℝ) : ℂ) • H)‖ * kmsNorm (hermGibbs H hH β) Y :=
  kmsNorm_hermGibbs_commutator_le_matrixExp H hH β A Y hA

-- Words are ordered and need not commute with each other or with the Gibbs state.
example {D : ℕ} (L : List (Operator D)) (Y : Operator D) :
    L.prod * Y - Y * L.prod =
      ∑ i ∈ Finset.range L.length,
        (L.take i).prod * (L[i]! * Y - Y * L[i]!) * (L.drop (i + 1)).prod :=
  list_prod_commutator_eq_sum L Y

example {D : ℕ} (ρ : Operator D) (hρ : ρ.PosDef)
    (L : List (Operator D)) (Y : Operator D) :
    kmsNorm ρ (L.prod * Y - Y * L.prod) ≤
      ∑ i ∈ Finset.range L.length,
        (‖fourthRoot ρ * (L.take i).prod * (fourthRoot ρ)⁻¹‖ *
          ‖(fourthRoot ρ)⁻¹ * (L.drop (i + 1)).prod * fourthRoot ρ‖) *
          kmsNorm ρ (L[i]! * Y - Y * L[i]!) :=
  kmsNorm_list_prod_commutator_le hρ L Y

example {D : ℕ} (ρ : Operator D) (hρ : ρ.PosDef)
    (L : List (Operator D)) (Y : Operator D) (M : ℝ) (hM : 0 ≤ M)
    (hleft : ∀ i < L.length, ‖sharp ρ (L.take i).prod‖ ≤ M)
    (hright : ∀ i < L.length, ‖flat ρ (L.drop (i + 1)).prod‖ ≤ M) :
    kmsNorm ρ (L.prod * Y - Y * L.prod) ≤
      M ^ 2 * ∑ i ∈ Finset.range L.length, kmsNorm ρ (L[i]! * Y - Y * L[i]!) :=
  kmsNorm_list_prod_commutator_le_of_prefix_suffix_bound hρ L Y M hM hleft hright

-- In the commuting sector, the unaffected part of H cancels before taking a norm.
example {D : ℕ} (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hPP : P * P = 1) (hcomm : Commute H (P * H * P)) :
    sharp (hermGibbs H hH β) P = P *
      NormedSpace.exp (((β / 2 : ℝ) : ℂ) • ((1 / 2 : ℂ) • (H - P * H * P))) :=
  sharp_hermGibbs_eq_incidentExp H hH β P hPP hcomm

example {D : ℕ} [NeZero D] (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1)
    (hcomm : Commute H (P * H * P)) :
    ‖fourthRoot (hermGibbs H hH β) * P * (fourthRoot (hermGibbs H hH β))⁻¹‖ ≤
      Real.exp (|β| * ‖(1 / 2 : ℂ) • (H - P * H * P)‖ / 2) :=
  norm_sharp_hermGibbs_le_incidentExp H hH β P hP hPP hcomm

-- The complete physical input, finite interaction sum, and literal coefficient strength.
example {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ) (p : Fin n × Fin 3) (R : ι → Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (J : ι → ℝ) (hHsum : H = ∑ i, (J i : ℂ) • R i) (S : Finset ι)
    (hHerm : ∀ i, (R i).IsHermitian) (hInv : ∀ i, R i * R i = 1)
    (hpair : ∀ i j, Commute (R i) (R j))
    (hflip : ∀ i, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * R i * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p =
      if i ∈ S then -(R i) else R i)
    (K : ℝ) (hK : (∑ i ∈ S, |J i|) ≤ K)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    kmsNorm (hermGibbs H hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ≤
      2 * Real.exp (|β| * K / 2) * kmsNorm (hermGibbs H hH β) Y :=
  kmsNorm_localPauli_commutator_le_commuting_weighted_sum
    n H hH β p R J hHsum S hHerm hInv hpair hflip K hK Y

#print axioms kmsNorm_mul_left_le_sharp
#print axioms sharp_hermGibbs_eq_matrixExp_conj
#print axioms kmsNorm_list_prod_commutator_le_of_prefix_suffix_bound
#print axioms kmsNorm_localPauli_commutator_le_commuting_weighted_sum
