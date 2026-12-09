module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2PopulationContractions
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2ThetaModel
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight

@[expose] public section

/-! # Exact scalar entries of the population Gram model

These finite identities relate the edge Gram representation to the shared
thermal coefficients. They keep the original six coordinates and are used
by the actual physical entry bridge.
-/


namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

theorem tfim2Population_exp_mul (a b : ℝ) :
    (Real.exp a : ℂ) * (Real.exp b : ℂ) = (Real.exp (a + b) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.exp_add]

theorem tfim2Population_exp_quarter_neg_self (d : ℝ) :
    (Real.exp (-d / 4) : ℂ) * (Real.exp (-d / 4) : ℂ) =
      (Real.exp (-d / 2) : ℂ) := by
  rw [tfim2Population_exp_mul]
  congr 2
  ring

theorem tfim2Population_exp_quarter_self (d : ℝ) :
    (Real.exp (d / 4) : ℂ) * (Real.exp (d / 4) : ℂ) =
      (Real.exp (d / 2) : ℂ) := by
  rw [tfim2Population_exp_mul]
  congr 2
  ring

theorem tfim2Population_exp_quarter_cancel (d : ℝ) :
    (Real.exp (-d / 4) : ℂ) * (Real.exp (d / 4) : ℂ) = 1 := by
  rw [tfim2Population_exp_mul]
  simp [neg_div]

theorem tfim2Population_exp_quarter_cancel_reverse (d : ℝ) :
    (Real.exp (d / 4) : ℂ) * (Real.exp (-d / 4) : ℂ) = 1 := by
  rw [mul_comm, tfim2Population_exp_quarter_cancel]

theorem tfim2Population_exp_half_neg_self (d : ℝ) :
    (Real.exp (-d / 2) : ℂ) * (Real.exp (-d / 2) : ℂ) =
      (Real.exp (-d) : ℂ) := by
  rw [tfim2Population_exp_mul]
  congr 2
  ring

theorem tfim2Population_exp_half_self (d : ℝ) :
    (Real.exp (d / 2) : ℂ) * (Real.exp (d / 2) : ℂ) =
      (Real.exp d : ℂ) := by
  rw [tfim2Population_exp_mul]
  congr 2
  ring

theorem tfim2Population_exp_half_cancel (d : ℝ) :
    (Real.exp (-d / 2) : ℂ) * (Real.exp (d / 2) : ℂ) = 1 := by
  rw [tfim2Population_exp_mul]
  simp [neg_div]

theorem tfim2Population_exp_half_cancel_reverse (d : ℝ) :
    (Real.exp (d / 2) : ℂ) * (Real.exp (-d / 2) : ℂ) = 1 := by
  rw [mul_comm, tfim2Population_exp_half_cancel]

theorem tfim2PopulationEdgeWeight_eq (x y : ℝ) (e : Fin 5) :
    tfim2PopulationEdgeWeight x y e =
      ![Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * tfim2CohQa x y, Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * tfim2CohQb x y,
        Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-(y ^ 2)), Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * tfim2CohQb x y,
        Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * tfim2CohQa x y] e := by
  fin_cases e <;>
    dsimp [tfim2PopulationEdgeWeight, tfim2PopulationEdgeGap,
      tfim2PopulationRestEdge, tfim2PopulationEnergy, tfim2CohQa, tfim2CohQb,
      tfim2CohHalfA, tfim2CohHalfB] <;> congr 2 <;> ring

theorem tfim2PopulationEdge_neg_thermal (x y : ℝ) (e : Fin 5) :
    Real.exp (-tfim2PopulationEdgeGap x y e / 2) =
      ![Real.exp (-tfim2CohHalfA x y), Real.exp (-tfim2CohHalfB x y),
        Real.exp (-y), Real.exp (-tfim2CohHalfB x y),
        Real.exp (-tfim2CohHalfA x y)] e := by
  fin_cases e <;>
    dsimp [tfim2PopulationEdgeGap, tfim2PopulationRestEdge,
      tfim2PopulationEnergy, tfim2CohHalfA, tfim2CohHalfB] <;> congr 1 <;> ring

theorem tfim2PopulationEdge_pos_thermal (x y : ℝ) (e : Fin 5) :
    Real.exp (tfim2PopulationEdgeGap x y e / 2) =
      ![Real.exp (tfim2CohHalfA x y), Real.exp (tfim2CohHalfB x y),
        Real.exp y, Real.exp (tfim2CohHalfB x y),
        Real.exp (tfim2CohHalfA x y)] e := by
  fin_cases e <;>
    dsimp [tfim2PopulationEdgeGap, tfim2PopulationRestEdge,
      tfim2PopulationEnergy, tfim2CohHalfA, tfim2CohHalfB] <;> congr 1 <;> ring

/-- The population edge matrix in thermal scalar coordinates. -/
noncomputable def tfim2PopulationHalfKClosed (x y t : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let qa := tfim2CohQa x y
  let qb := tfim2CohQb x y
  let qx := Real.exp (-(x ^ 2))
  let qy := Real.exp (-(y ^ 2))
  let a := tfim2CohHalfA x y
  let b := tfim2CohHalfB x y
  (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) •
    !![((qa * Real.exp (-a) + qb * Real.exp (-b) + t ^ 2 * qx * Real.exp (-x) : ℝ) : ℂ),
        -(qa : ℂ), -(qb : ℂ), -((t ^ 2 * qx : ℝ) : ℂ);
      -(qa : ℂ),
        ((qa * Real.exp a + qb * Real.exp (-b) + qy * Real.exp (-y) : ℝ) : ℂ),
        -(qy : ℂ), -(qb : ℂ);
      -(qb : ℂ), -(qy : ℂ),
        ((qb * Real.exp b + qa * Real.exp (-a) + qy * Real.exp y : ℝ) : ℂ),
        -(qa : ℂ);
      -((t ^ 2 * qx : ℝ) : ℂ), -(qb : ℂ), -(qa : ℂ),
        ((qa * Real.exp a + qb * Real.exp b + t ^ 2 * qx * Real.exp x : ℝ) : ℂ)]

set_option maxHeartbeats 2000000 in
theorem tfim2PopulationHalfK_eq_closed (x y t : ℝ) :
    tfim2PopulationHalfK x y t = tfim2PopulationHalfKClosed x y t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tfim2PopulationHalfK, tfim2PopulationHalfKClosed,
      tfim2PopulationEdgeVector, tfim2PopulationRestEdge, tfim2PopulationW,
      Matrix.vecMulVec, Matrix.add_apply,
      smul_eq_mul, Fin.sum_univ_succ,
      tfim2Population_exp_quarter_self,
      tfim2Population_exp_quarter_cancel, tfim2Population_exp_quarter_cancel_reverse,
      tfim2Population_exp_half_self,
      tfim2Population_exp_half_cancel, tfim2Population_exp_half_cancel_reverse,
      tfim2PopulationEdgeWeight_eq, tfim2PopulationEdge_neg_thermal,
      tfim2PopulationEdge_pos_thermal, -Complex.ofReal_exp] <;> ring

noncomputable def tfim2PopulationS (x y : ℝ) : ℝ :=
  tfim2CohA x y + tfim2CohB x y

theorem tfim2PopulationS_actual (J h β : ℝ) :
    tfim2PopulationS (tfim2FullX J h β) (tfim2FullY J β) = tfim2OddS J h β := by
  have ha : (tfim2FullX J h β - tfim2FullY J β) / 2 =
      β * (Real.sqrt (J ^ 2 + 4 * h ^ 2) - J) / 2 := by
    unfold tfim2FullX tfim2FullY tfim2FullRadius
    ring
  have hb : (tfim2FullX J h β + tfim2FullY J β) / 2 =
      β * (Real.sqrt (J ^ 2 + 4 * h ^ 2) + J) / 2 := by
    unfold tfim2FullX tfim2FullY tfim2FullRadius
    ring
  simp only [tfim2PopulationS, tfim2CohA, tfim2CohB, tfim2CohQa, tfim2CohQb,
    tfim2CohHalfA, tfim2CohHalfB, ha, hb, tfim2OddS]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
