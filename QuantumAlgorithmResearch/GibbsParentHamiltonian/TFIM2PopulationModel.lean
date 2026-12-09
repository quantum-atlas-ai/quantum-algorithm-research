module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2OddSectorPositivity
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly

@[expose] public section

/-! # Positive population--coherence model with all cross terms retained

This module supplies the explicit six-dimensional model used by the physical
population-sector entry calculation. Its positive decomposition is written
directly on the original six coordinates, avoiding a division by an edge
weight and avoiding a singular Schur complement. The later actual-entry
consumer must identify the physical submatrix with this model.

The two coherence coordinates are `E03,E30`. The five other edges of the
four-level population graph remain present after reserving the `03` edge
for the population--coherence cross term.
-/


namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

/-- The actual six full-space coordinates, in the manuscript's fixed order. -/
def tfim2PopulationCoord : Fin 6 → Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4 :=
  ![(0, 0), (1, 1), (2, 2), (3, 3), (0, 3), (3, 0)]

/-- The actual complete comparison matrix restricted to the population sector. -/
noncomputable def tfim2PopulationDifferenceBlock (J h β : ℝ) :
    Matrix (Fin 6) (Fin 6) ℂ :=
  (tfim2FullDifferenceMatrix J h β).submatrix tfim2PopulationCoord tfim2PopulationCoord

/-- Dimensionless four-level energies. -/
def tfim2PopulationEnergy (x y : ℝ) : Fin 4 → ℝ := ![-x, -y, y, x]

/-- All edges except `03`; in particular the path `01,12,23` remains. -/
def tfim2PopulationRestEdge : Fin 5 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)]

noncomputable def tfim2PopulationEdgeGap (x y : ℝ) (e : Fin 5) : ℝ :=
  tfim2PopulationEnergy x y (tfim2PopulationRestEdge e).2 -
    tfim2PopulationEnergy x y (tfim2PopulationRestEdge e).1

/-- The two thermal entries of an indexed population edge. -/
noncomputable def tfim2PopulationEdgeVector (x y : ℝ) (e : Fin 5) : Fin 4 → ℂ :=
  fun i =>
    (if i = (tfim2PopulationRestEdge e).1 then
      (Real.exp (-(tfim2PopulationEdgeGap x y e) / 4) : ℂ) else 0) -
    (if i = (tfim2PopulationRestEdge e).2 then
      (Real.exp (tfim2PopulationEdgeGap x y e / 4) : ℂ) else 0)

noncomputable def tfim2PopulationEdgeWeight (x y : ℝ) (e : Fin 5) : ℝ :=
  Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-(tfim2PopulationEdgeGap x y e) ^ 2 / 4)

/-- Embed population coefficients in the six original sector coordinates. -/
def tfim2PopulationEmbed (v : Fin 4 → ℂ) : Fin 6 → ℂ :=
  ![v 0, v 1, v 2, v 3, 0, 0]

noncomputable def tfim2PopulationW (x : ℝ) : Fin 4 → ℂ :=
  ![(Real.exp (-x / 2) : ℂ), 0, 0, -(Real.exp (x / 2) : ℂ)]

def tfim2PopulationPlus : Fin 6 → ℂ := ![0, 0, 0, 0, 1, 1]
def tfim2PopulationMinus : Fin 6 → ℂ := ![0, 0, 0, 0, 1, -1]

/-- The half population matrix, including the reserved `03` edge. -/
noncomputable def tfim2PopulationHalfK (x y t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (∑ e : Fin 5, (tfim2PopulationEdgeWeight x y e : ℂ) •
      Matrix.vecMulVec (tfim2PopulationEdgeVector x y e)
        (star (tfim2PopulationEdgeVector x y e))) +
    ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * t ^ 2 * Real.exp (-(x ^ 2)) : ℝ) : ℂ) •
      Matrix.vecMulVec (tfim2PopulationW x) (star (tfim2PopulationW x))

noncomputable def tfim2PopulationRest (x y : ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  ∑ e : Fin 5, (tfim2PopulationEdgeWeight x y e : ℂ) •
    Matrix.vecMulVec (tfim2PopulationEmbed (tfim2PopulationEdgeVector x y e))
      (star (tfim2PopulationEmbed (tfim2PopulationEdgeVector x y e)))

noncomputable def tfim2PopulationThermal (x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2)) * Real.cosh x

noncomputable def tfim2PopulationPlusWeight (x t S : ℝ) : ℝ :=
  Qatlib.Concepts.GibbsSource.CkgBounds.ckgC / 2 * (S + t ^ 2 * tfim2PopulationThermal x * (1 - tfim2OddEta x))

noncomputable def tfim2PopulationMinusWeight (x u t S : ℝ) : ℝ :=
  Qatlib.Concepts.GibbsSource.CkgBounds.ckgC / 2 * (2 * u ^ 2 + S + t ^ 2 * tfim2PopulationThermal x * (1 + tfim2OddEta x))

noncomputable def tfim2PopulationA (x t : ℝ) : Fin 6 → ℂ :=
  ((t * Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ) •
    tfim2PopulationEmbed (tfim2PopulationW x)

noncomputable def tfim2PopulationB (u : ℝ) : Fin 6 → ℂ :=
  (u : ℂ) • tfim2PopulationPlus

/-- The reserved edge and its coherence coupling are a positive correlation
of two actual six-coordinate vectors. -/
noncomputable def tfim2PopulationCorrelation (x u t : ℝ) :
    Matrix (Fin 6) (Fin 6) ℂ :=
  ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (1 - tfim2OddEta (x / 2)) : ℝ) : ℂ) •
    (Matrix.vecMulVec (tfim2PopulationA x t) (star (tfim2PopulationA x t)) +
      Matrix.vecMulVec (tfim2PopulationB u) (star (tfim2PopulationB u))) +
    ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * tfim2OddEta (x / 2) : ℝ) : ℂ) •
      Matrix.vecMulVec (tfim2PopulationA x t + tfim2PopulationB u)
        (star (tfim2PopulationA x t + tfim2PopulationB u))

/-- Six-dimensional positive model. Its actual physical identity is supplied
by the separate entry bridge, rather than assumed in a positivity theorem. -/
noncomputable def tfim2PopulationModel (x y u t S : ℝ) :
    Matrix (Fin 6) (Fin 6) ℂ :=
  tfim2PopulationRest x y +
    (tfim2PopulationPlusWeight x t S : ℂ) •
      Matrix.vecMulVec tfim2PopulationPlus (star tfim2PopulationPlus) +
    (tfim2PopulationMinusWeight x u t S : ℂ) •
      Matrix.vecMulVec tfim2PopulationMinus (star tfim2PopulationMinus) +
    tfim2PopulationCorrelation x u t

theorem tfim2PopulationEdgeWeight_pos (x y : ℝ) (e : Fin 5) :
    0 < tfim2PopulationEdgeWeight x y e :=
  mul_pos Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos (Real.exp_pos _)

theorem tfim2PopulationThermal_pos (x : ℝ) : 0 < tfim2PopulationThermal x :=
  mul_pos (Real.exp_pos _) (Real.cosh_pos _)

theorem tfim2PopulationPlusWeight_pos (x t S : ℝ) (hS : 0 < S) :
    0 < tfim2PopulationPlusWeight x t S := by
  unfold tfim2PopulationPlusWeight
  apply mul_pos (div_pos Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos (by norm_num))
  exact add_pos_of_pos_of_nonneg hS
    (mul_nonneg (mul_nonneg (sq_nonneg _) (tfim2PopulationThermal_pos x).le)
      (sub_nonneg.mpr (tfim2OddEta_le_one x)))

theorem tfim2PopulationMinusWeight_pos (x u t S : ℝ) (hS : 0 < S) :
    0 < tfim2PopulationMinusWeight x u t S := by
  unfold tfim2PopulationMinusWeight
  apply mul_pos (div_pos Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos (by norm_num))
  apply add_pos_of_pos_of_nonneg
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (sq_nonneg _)) hS
  · exact mul_nonneg
      (mul_nonneg (sq_nonneg _) (tfim2PopulationThermal_pos x).le)
      (add_nonneg (by norm_num) (tfim2OddEta_pos x).le)

theorem tfim2PopulationRest_posSemidef (x y : ℝ) :
    (tfim2PopulationRest x y).PosSemidef := by
  classical
  unfold tfim2PopulationRest
  exact Matrix.posSemidef_sum Finset.univ fun e _ =>
    (Matrix.posSemidef_vecMulVec_self_star _).smul
      (Complex.zero_le_real.mpr (tfim2PopulationEdgeWeight_pos x y e).le)

theorem tfim2PopulationCorrelation_posSemidef (x u t : ℝ) :
    (tfim2PopulationCorrelation x u t).PosSemidef := by
  unfold tfim2PopulationCorrelation
  apply Matrix.PosSemidef.add
  · exact ((Matrix.posSemidef_vecMulVec_self_star _).add
      (Matrix.posSemidef_vecMulVec_self_star _)).smul
        (Complex.zero_le_real.mpr
          (mul_nonneg Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le (sub_nonneg.mpr (tfim2OddEta_le_one (x / 2)))))
  · exact (Matrix.posSemidef_vecMulVec_self_star _).smul
      (Complex.zero_le_real.mpr (mul_nonneg Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le (tfim2OddEta_pos (x / 2)).le))

/-- All cross terms of the explicit six-dimensional model are controlled.
No restriction on real x,y,u,t is required for this positive decomposition. -/
theorem tfim2PopulationModel_posSemidef (x y u t S : ℝ) (hS : 0 < S) :
    (tfim2PopulationModel x y u t S).PosSemidef := by
  exact (((tfim2PopulationRest_posSemidef x y).add
    ((Matrix.posSemidef_vecMulVec_self_star _).smul
      (Complex.zero_le_real.mpr (tfim2PopulationPlusWeight_pos x t S hS).le))).add
    ((Matrix.posSemidef_vecMulVec_self_star _).smul
      (Complex.zero_le_real.mpr (tfim2PopulationMinusWeight_pos x u t S hS).le))).add
    (tfim2PopulationCorrelation_posSemidef x u t)

/-- The coefficient of each population--coherence entry. -/
noncomputable def tfim2PopulationCoupling (x u t : ℝ) : ℝ :=
  Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * u * t * Real.exp (-(x ^ 2) / 2) * tfim2OddEta (x / 2)

noncomputable def tfim2PopulationDiag (x u t S : ℝ) : ℝ :=
  Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (2 * u ^ 2 + S + t ^ 2 * tfim2PopulationThermal x)

noncomputable def tfim2PopulationOffdiag (x t : ℝ) : ℝ :=
  -(Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * t ^ 2 * tfim2PopulationThermal x * tfim2OddEta x)

/-- Source-shaped closed matrix, with half the complete population Laplacian. -/
noncomputable def tfim2PopulationClosed (x y u t S : ℝ) :
    Matrix (Fin 6) (Fin 6) ℂ :=
  let K := tfim2PopulationHalfK x y t
  let r : Fin 4 → ℂ := fun i => (tfim2PopulationCoupling x u t : ℂ) * tfim2PopulationW x i
  let a := (tfim2PopulationDiag x u t S : ℂ)
  let b := (tfim2PopulationOffdiag x t : ℂ)
  !![K 0 0, K 0 1, K 0 2, K 0 3, r 0, r 0;
    K 1 0, K 1 1, K 1 2, K 1 3, r 1, r 1;
    K 2 0, K 2 1, K 2 2, K 2 3, r 2, r 2;
    K 3 0, K 3 1, K 3 2, K 3 3, r 3, r 3;
    r 0, r 1, r 2, r 3, a, b;
    r 0, r 1, r 2, r 3, b, a]

theorem tfim2PopulationCoupling_eq_source (x u t : ℝ) :
    tfim2PopulationCoupling x u t =
      2 * u * t * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (3 / 2 - 1 / Real.cosh (x / 2)) *
        Real.exp (-3 * x ^ 2 / 4) := by
  have he : Real.exp (-(x ^ 2) / 2) * Real.exp (-((x / 2) ^ 2)) =
      Real.exp (-3 * x ^ 2 / 4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold tfim2PopulationCoupling tfim2OddEta
  calc
    _ = Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * u * t *
        (Real.exp (-(x ^ 2) / 2) * Real.exp (-((x / 2) ^ 2))) *
          (3 - 2 / Real.cosh (x / 2)) := by ring
    _ = _ := by rw [he]; ring

set_option maxHeartbeats 2000000 in
/-- The positive Gram decomposition has exactly the manuscript's six-dimensional
closed entries. In particular the coupling is retained rather than discarded. -/
theorem tfim2PopulationModel_eq_closed (x y u t S : ℝ) :
    tfim2PopulationModel x y u t S = tfim2PopulationClosed x y u t S := by
  have he : (Real.exp (-(x ^ 2) / 2) : ℂ) ^ 2 = (Real.exp (-(x ^ 2)) : ℂ) := by
    rw [← Complex.ofReal_pow]
    congr 1
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  ring_nf at he
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tfim2PopulationModel, tfim2PopulationRest, tfim2PopulationCorrelation,
      tfim2PopulationClosed, tfim2PopulationHalfK, tfim2PopulationEmbed,
      tfim2PopulationA, tfim2PopulationB, tfim2PopulationW, tfim2PopulationPlus,
      tfim2PopulationMinus, tfim2PopulationPlusWeight, tfim2PopulationMinusWeight,
      tfim2PopulationCoupling, tfim2PopulationDiag, tfim2PopulationOffdiag,
      Matrix.vecMulVec, Matrix.add_apply,
      Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ, -Complex.ofReal_exp] <;>
    ring_nf <;> (try simp only [he]) <;> ring

theorem tfim2PopulationClosed_posSemidef (x y u t S : ℝ) (hS : 0 < S) :
    (tfim2PopulationClosed x y u t S).PosSemidef := by
  rw [← tfim2PopulationModel_eq_closed]
  exact tfim2PopulationModel_posSemidef x y u t S hS

end QuantumAlgorithmResearch.GibbsParentHamiltonian
