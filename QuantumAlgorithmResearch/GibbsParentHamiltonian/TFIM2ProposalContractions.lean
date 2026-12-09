module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2ProposalTable

@[expose] public section

/-! # Complete proposal contractions used by the actual Theta matrix

The middle state index is retained. Equal Bohr frequencies do not merge
these indexed path contributions. The factor two in the contraction is
exactly what cancels the existing physical half in `fullPlainTheta`.
-/

open Qatlib.Foundations.PureStateMath

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators

/-- Half of the six-proposal contraction at a fixed intermediate level,
before using the actual normalization of `p,q`. -/
noncomputable def tfim2RawCovarianceTable (p q u t : ℝ) : Fin 4 → Operator 4 :=
  ![!![((u ^ 2 : ℝ) : ℂ), 0, 0, -((u * t : ℝ) : ℂ);
        0, ((p ^ 2 + q ^ 2 : ℝ) : ℂ), 0, 0;
        0, 0, ((p ^ 2 + q ^ 2 : ℝ) : ℂ), 0;
        -((u * t : ℝ) : ℂ), 0, 0, ((t ^ 2 : ℝ) : ℂ)],
    !![((p ^ 2 + q ^ 2 : ℝ) : ℂ), 0, 0, 0; 0, 0, 0, 0;
        0, 0, 1, 0; 0, 0, 0, ((p ^ 2 + q ^ 2 : ℝ) : ℂ)],
    !![((p ^ 2 + q ^ 2 : ℝ) : ℂ), 0, 0, 0; 0, 1, 0, 0;
        0, 0, 0, 0; 0, 0, 0, ((p ^ 2 + q ^ 2 : ℝ) : ℂ)],
    !![((t ^ 2 : ℝ) : ℂ), 0, 0, ((u * t : ℝ) : ℂ);
        0, ((p ^ 2 + q ^ 2 : ℝ) : ℂ), 0, 0;
        0, 0, ((p ^ 2 + q ^ 2 : ℝ) : ℂ), 0;
        ((u * t : ℝ) : ℂ), 0, 0, ((u ^ 2 : ℝ) : ℂ)]]

/-- The normalized contraction table, still indexed by all four original levels. -/
noncomputable def tfim2CovarianceTable (u t : ℝ) : Fin 4 → Operator 4 :=
  ![!![((u ^ 2 : ℝ) : ℂ), 0, 0, -((u * t : ℝ) : ℂ);
        0, 1, 0, 0; 0, 0, 1, 0; -((u * t : ℝ) : ℂ), 0, 0, ((t ^ 2 : ℝ) : ℂ)],
    !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1],
    !![((t ^ 2 : ℝ) : ℂ), 0, 0, ((u * t : ℝ) : ℂ);
        0, 1, 0, 0; 0, 0, 1, 0; ((u * t : ℝ) : ℂ), 0, 0, ((u ^ 2 : ℝ) : ℂ)]]

set_option maxHeartbeats 4000000 in
theorem tfim2ProposalTable_middle_contraction (p q u t : ℝ) (r i k : Fin 4) :
    (∑ P : Fin 6, tfim2ProposalTable p q u t P i r * tfim2ProposalTable p q u t P r k) =
      2 * tfim2RawCovarianceTable p q u t r i k := by
  fin_cases r <;> fin_cases i <;> fin_cases k <;>
    simp [tfim2ProposalTable, tfim2RawCovarianceTable, Fin.sum_univ_succ] <;>
    ring_nf <;> norm_num [Complex.I_sq]

theorem tfim2RawCovarianceTable_normalized (p q u t : ℝ) (hpq : p ^ 2 + q ^ 2 = 1) :
    tfim2RawCovarianceTable p q u t = tfim2CovarianceTable u t := by
  unfold tfim2RawCovarianceTable tfim2CovarianceTable
  rw [hpq]
  norm_num

/-- A contraction of the actual six rotated proposals. No free covariance
matrix or assumed parent entry appears in this statement. -/
theorem tfim2FullProposal_middle_contraction (J h : ℝ) (hJ : 0 < J) (hh : 0 < h)
    (r i k : Fin 4) :
    (∑ P : Fin 6, tfim2FullProposal J h P i r * tfim2FullProposal J h P r k) =
      2 * tfim2CovarianceTable (tfim2FullU J h) (tfim2FullT J h) r i k := by
  simp only [tfim2FullProposal_eq_table J h hJ hh]
  rw [tfim2ProposalTable_middle_contraction,
    tfim2RawCovarianceTable_normalized _ _ _ _ (tfim2BasisP_sq_add_Q_sq J h hJ)]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
