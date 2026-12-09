module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2ProposalTable
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2CoherenceModel

@[expose] public section

/-! # The actual cross-proposal contractions on both coherence sectors

All six proposals are summed before the physical identities for `p,q`
are substituted. No two-level truncation or frequency selection occurs.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators

noncomputable def tfim2CohMinusCross (u t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 2 * (t : ℂ), 2 * (u : ℂ), 0;
    2 * (t : ℂ), 0, 0, 2 * (u : ℂ);
    2 * (u : ℂ), 0, 0, -2 * (t : ℂ);
    0, 2 * (u : ℂ), -2 * (t : ℂ), 0]

noncomputable def tfim2CohPlusCross (u t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  -tfim2CohMinusCross u t

set_option maxHeartbeats 1400000 in
theorem tfim2CohMinusCross_table (p q u t : ℝ) (i j : Fin 4) :
    (∑ P : Fin 6,
      tfim2ProposalTable p q u t P (tfim2CohMinusCoord i).1 (tfim2CohMinusCoord j).1 *
      tfim2ProposalTable p q u t P (tfim2CohMinusCoord j).2 (tfim2CohMinusCoord i).2) =
        tfim2CohMinusCross (2 * p * q) (p ^ 2 - q ^ 2) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [tfim2ProposalTable, tfim2CohMinusCoord, tfim2CohMinusCross,
      Fin.sum_univ_succ] <;>
    ring_nf <;> norm_num [Complex.I_sq] <;> ring

set_option maxHeartbeats 1400000 in
theorem tfim2CohPlusCross_table (p q u t : ℝ) (i j : Fin 4) :
    (∑ P : Fin 6,
      tfim2ProposalTable p q u t P (tfim2CohPlusCoord i).1 (tfim2CohPlusCoord j).1 *
      tfim2ProposalTable p q u t P (tfim2CohPlusCoord j).2 (tfim2CohPlusCoord i).2) =
        tfim2CohPlusCross (2 * p * q) (p ^ 2 - q ^ 2) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [tfim2ProposalTable, tfim2CohPlusCoord, tfim2CohMinusCross,
      tfim2CohPlusCross, Fin.sum_univ_succ] <;>
    ring_nf <;> norm_num [Complex.I_sq] <;> ring

theorem tfim2CohMinusCross_actual (J h : ℝ) (hJ : 0 < J) (hh : 0 < h) (i j : Fin 4) :
    (∑ P : Fin 6,
      tfim2FullProposal J h P (tfim2CohMinusCoord i).1 (tfim2CohMinusCoord j).1 *
      tfim2FullProposal J h P (tfim2CohMinusCoord j).2 (tfim2CohMinusCoord i).2) =
        tfim2CohMinusCross (tfim2FullU J h) (tfim2FullT J h) i j := by
  simp only [tfim2FullProposal_eq_table J h hJ hh]
  rw [tfim2CohMinusCross_table, tfim2Basis_two_mul_P_Q J h hJ,
    tfim2BasisP_sq_sub_Q_sq J h hJ]

theorem tfim2CohPlusCross_actual (J h : ℝ) (hJ : 0 < J) (hh : 0 < h) (i j : Fin 4) :
    (∑ P : Fin 6,
      tfim2FullProposal J h P (tfim2CohPlusCoord i).1 (tfim2CohPlusCoord j).1 *
      tfim2FullProposal J h P (tfim2CohPlusCoord j).2 (tfim2CohPlusCoord i).2) =
        tfim2CohPlusCross (tfim2FullU J h) (tfim2FullT J h) i j := by
  simp only [tfim2FullProposal_eq_table J h hJ hh]
  rw [tfim2CohPlusCross_table, tfim2Basis_two_mul_P_Q J h hJ,
    tfim2BasisP_sq_sub_Q_sq J h hJ]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
