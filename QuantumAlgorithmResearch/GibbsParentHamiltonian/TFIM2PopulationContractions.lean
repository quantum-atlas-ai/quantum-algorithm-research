module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2PopulationModel
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2ProposalTable
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight

@[expose] public section

/-! # Actual proposal contractions on the six population coordinates

The contraction below retains all six separate local Pauli proposals. It
is the cross term in the complete physical entry formula, restricted only
after that formula is evaluated. The actual normalized proposal table is
used to discharge its normalization hypothesis.
-/


namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

/-- The exact cross-proposal contraction, including both coherence directions. -/
noncomputable def tfim2PopulationCross (u t : ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  !![2 * (u : ℂ) ^ 2, 2, 2, 2 * (t : ℂ) ^ 2,
        -2 * (u : ℂ) * (t : ℂ), -2 * (u : ℂ) * (t : ℂ);
    2, 0, 2, 2, 0, 0;
    2, 2, 0, 2, 0, 0;
    2 * (t : ℂ) ^ 2, 2, 2, 2 * (u : ℂ) ^ 2,
        2 * (u : ℂ) * (t : ℂ), 2 * (u : ℂ) * (t : ℂ);
    -2 * (u : ℂ) * (t : ℂ), 0, 0, 2 * (u : ℂ) * (t : ℂ),
        -2 * (u : ℂ) ^ 2, 2 * (t : ℂ) ^ 2;
    -2 * (u : ℂ) * (t : ℂ), 0, 0, 2 * (u : ℂ) * (t : ℂ),
        2 * (t : ℂ) ^ 2, -2 * (u : ℂ) ^ 2]

set_option maxHeartbeats 2000000 in
theorem tfim2PopulationCross_table (p q u t : ℝ) (hpq : p ^ 2 + q ^ 2 = 1)
    (i j : Fin 6) :
    (∑ P : Fin 6,
      tfim2ProposalTable p q u t P (tfim2PopulationCoord i).1 (tfim2PopulationCoord j).1 *
      tfim2ProposalTable p q u t P (tfim2PopulationCoord j).2 (tfim2PopulationCoord i).2) =
        tfim2PopulationCross u t i j := by
  have hpqc : (p : ℂ) ^ 2 + (q : ℂ) ^ 2 = 1 := by exact_mod_cast hpq
  fin_cases i <;> fin_cases j <;>
    simp [tfim2ProposalTable, tfim2PopulationCoord, tfim2PopulationCross,
      Fin.sum_univ_succ] <;>
    ring_nf <;> norm_num [Complex.I_sq] <;> linear_combination 2 * hpqc

/-- The contraction is proved for the actual complete physical proposal family. -/
theorem tfim2PopulationCross_actual (J h : ℝ) (hJ : 0 < J) (hh : 0 < h)
    (i j : Fin 6) :
    (∑ P : Fin 6,
      tfim2FullProposal J h P (tfim2PopulationCoord i).1 (tfim2PopulationCoord j).1 *
      tfim2FullProposal J h P (tfim2PopulationCoord j).2 (tfim2PopulationCoord i).2) =
        tfim2PopulationCross (tfim2FullU J h) (tfim2FullT J h) i j := by
  simp only [tfim2FullProposal_eq_table J h hJ hh]
  exact tfim2PopulationCross_table _ _ _ _ (tfim2BasisP_sq_add_Q_sq J h hJ) i j

/-- Dimensionless source frequencies preserve the physical CKG normalization. -/
theorem tfim2Population_sourceWeight_scale (β ν μ : ℝ) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β ν μ = Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight 1 (β * ν) (β * μ) := by
  unfold Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight
  congr 2
  ring

theorem tfim2Population_scaled_energy (J h β : ℝ) (i : Fin 4) :
    β * tfim2FullLam J h i =
      tfim2PopulationEnergy (tfim2FullX J h β) (tfim2FullY J β) i := by
  fin_cases i <;>
    simp [tfim2FullLam, tfim2PopulationEnergy, tfim2FullX, tfim2FullY,
      tfim2FullRadius]

theorem tfim2Population_scaled_gap (J h β : ℝ) (i j : Fin 4) :
    β * (tfim2FullLam J h i - tfim2FullLam J h j) =
      tfim2PopulationEnergy (tfim2FullX J h β) (tfim2FullY J β) i -
      tfim2PopulationEnergy (tfim2FullX J h β) (tfim2FullY J β) j := by
  rw [mul_sub, tfim2Population_scaled_energy, tfim2Population_scaled_energy]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
