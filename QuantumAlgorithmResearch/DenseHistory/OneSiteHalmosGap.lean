import QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosOracle
import QuantumAlgorithmResearch.DenseHistory.BohrGapFilter
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-!
The canonical observable-gap promise for the actual one-site Halmos family.
The Hamiltonian is exactly OneSiteHalmosOracle.hamiltonian a (omega/2).
The physical Hadamard diagonalization determines its spectrum; it does not
identify the chosen canonical eigenvector unitary, its phases, or its labels.
Every canonical eigenvalue is a or a-omega. Thus every nonzero energy
difference is |omega|, and every observable satisfies the promised gap.

The final consumer derives Hermiticity from the real public PSD theorem on
0<omega<=a. It receives no spectral-support, canonical-basis, or gap-success
law. No integral, frequency choice, two-point oracle estimate, or query lower
bound is asserted in this bounded bridge.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosGap

open Matrix
open scoped ComplexOrder

theorem hamiltonian_hermitian (a ω : ℝ) (hω : 0 < ω) (hωa : ω ≤ a) :
    (OneSiteHalmosOracle.hamiltonian a (ω/2)).IsHermitian := by
  exact (OneSiteHalmosOracle.hamiltonian_posSemidef a (ω/2)
    (by linarith) (by linarith) (by linarith)).1

/-- The actual complete spectrum, without prescribing canonical eigenvectors. -/
theorem spectrum_eq_range_energy (a ω : ℝ) :
    spectrum ℂ (OneSiteHalmosOracle.hamiltonian a (ω/2)) =
      Set.range (fun d : Bool => (OneSiteHalmosOracle.energy a (ω/2) d : ℂ)) := by
  let U : Matrix.unitaryGroup Bool ℂ := ⟨Hadamard, hadamard_unitary⟩
  have hc : OneSiteHalmosOracle.hamiltonian a (ω/2) =
      Unitary.conjStarAlgAut ℂ (Matrix Bool Bool ℂ) U
        (OneSiteHalmosOracle.energyDiagonal a (ω/2)) := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      OneSiteHalmosOracle.hamiltonian_diagonalization a (ω/2)
  rw [hc, AlgEquiv.spectrum_eq]
  change spectrum ℂ (Matrix.diagonal
    (fun d : Bool => (OneSiteHalmosOracle.energy a (ω/2) d : ℂ))) = _
  exact spectrum_diagonal _

/-- Valid for every Hermiticity proof of the same actual matrix. In particular,
canonical enumeration and phase choices cannot change this support. -/
theorem eigenvalue_support (a ω : ℝ)
    (hH : (OneSiteHalmosOracle.hamiltonian a (ω/2)).IsHermitian) (j : Bool) :
    hH.eigenvalues j = a ∨ hH.eigenvalues j = a-ω := by
  have hj : (hH.eigenvalues j : ℂ) ∈
      spectrum ℂ (OneSiteHalmosOracle.hamiltonian a (ω/2)) := by
    rw [hH.spectrum_eq_image_range]
    refine ⟨hH.eigenvalues j, ⟨j, rfl⟩, ?_⟩
    simp only [RCLike.ofReal_eq_complex_ofReal]
  rw [spectrum_eq_range_energy a ω] at hj
  obtain ⟨d, hd⟩ := hj
  have hr : OneSiteHalmosOracle.energy a (ω/2) d = hH.eigenvalues j := by
    simpa only [Complex.ofReal_re] using congrArg Complex.re hd
  cases d with
  | false =>
    left
    simpa only [OneSiteHalmosOracle.energy, Bool.false_eq_true, if_false] using hr.symm
  | true =>
    right
    have he : a-2*(ω/2) = hH.eigenvalues j := by
      simpa only [OneSiteHalmosOracle.energy, if_true] using hr
    linarith

theorem eigenvalue_distance (a ω : ℝ)
    (hH : (OneSiteHalmosOracle.hamiltonian a (ω/2)).IsHermitian) (j k : Bool) :
    |hH.eigenvalues j-hH.eigenvalues k| = 0 ∨
      |hH.eigenvalues j-hH.eigenvalues k| = |ω| := by
  rcases eigenvalue_support a ω hH j with hj | hj <;>
    rcases eigenvalue_support a ω hH k with hk | hk
  · left
    rw [hj, hk, sub_self, abs_zero]
  · right
    rw [hj, hk, show a-(a-ω) = ω by ring]
  · right
    rw [hj, hk, show (a-ω)-a = -ω by ring, abs_neg]
  · left
    rw [hj, hk, sub_self, abs_zero]

/-- The original canonical projector promise, for every actual observable.
No canonical eigenvector is assumed to equal a column of Hadamard. -/
theorem observableBohrGap_of_hermitian (a ω Δ : ℝ)
    (hH : (OneSiteHalmosOracle.hamiltonian a (ω/2)).IsHermitian)
    (hΔ : 0 < Δ) (hΔω : Δ ≤ ω) (O : Matrix Bool Bool ℂ) :
    FilteredEvolution.ObservableBohrGap
      (OneSiteHalmosOracle.hamiltonian a (ω/2)) hH O Δ := by
  apply (FilteredEvolution.observableBohrGap_iff _ hH O Δ).mpr
  intro j k hpos hsmall
  rcases eigenvalue_distance a ω hH j k with hz | hw
  · rw [hz] at hpos
    exact False.elim ((lt_irrefl 0) hpos)
  · have hω : 0 < ω := lt_of_lt_of_le hΔ hΔω
    rw [hw, abs_of_pos hω] at hsmall
    exact False.elim ((not_lt_of_ge hΔω) hsmall)

/-- A complete actual-family consumer: the Hermiticity proof is generated
from public PSD on 0<omega<=a, not supplied by a semantic success premise. -/
theorem actual_observableBohrGap (a ω Δ : ℝ) (hω : 0 < ω) (hωa : ω ≤ a)
    (hΔ : 0 < Δ) (hΔω : Δ ≤ ω) (O : Matrix Bool Bool ℂ) :
    FilteredEvolution.ObservableBohrGap
      (OneSiteHalmosOracle.hamiltonian a (ω/2))
      (hamiltonian_hermitian a ω hω hωa) O Δ :=
  observableBohrGap_of_hermitian a ω Δ (hamiltonian_hermitian a ω hω hωa) hΔ hΔω O

end QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosGap
