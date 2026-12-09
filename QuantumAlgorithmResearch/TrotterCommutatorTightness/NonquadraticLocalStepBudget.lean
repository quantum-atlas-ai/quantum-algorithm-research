import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticSpatialSupport
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

noncomputable section
namespace TrotterNonquadraticResearch
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem labelJoint_mass_le {N : ℕ} (s : SourceLabel N) :
    jointMass (labelJoint s) ≤ 3/2 := by
  rcases s with ⟨j, b⟩ | e
  · cases b
    · exact jointA_mass j
    · exact jointB_mass j
  · exact (jointC_mass e).trans (by norm_num)

theorem tagged_commutator_mass_le {N : ℕ} (z : TaggedStage N)
    (p : Joint (RegisterMatrix N)) :
    jointMass (taggedValue z*p-p*taggedValue z) ≤ 3*|z.1| *jointMass p := by
  have hz : jointMass (taggedValue z) ≤ |z.1| *(3/2) := by
    rw [taggedValue, jointMass_smul]
    exact mul_le_mul_of_nonneg_left (labelJoint_mass_le z.2) (abs_nonneg _)
  calc
    _ ≤ 2*jointMass (taggedValue z)*jointMass p := jointMass_comm _ _
    _ ≤ 2*(|z.1| *(3/2))*jointMass p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by norm_num))
        (jointMass_nonneg p)
    _ = _ := by ring

/-- Every repeated signed stage is retained in the sum. Exact vanishing outside
the interval permits reindexing the surviving absolute mass by original labels. -/
theorem spatialSupport_stage_mass_sum (N k lo hi : ℕ)
    (p : Joint (RegisterMatrix N)) (hp : SpatialSupport lo hi p) :
    ((taggedStages N k).map (fun z =>
      jointMass (taggedValue z*p-p*taggedValue z))).sum ≤
      3*rho k*((touchingLabels N lo hi).card : ℝ)*jointMass p := by
  have hpoint (z : TaggedStage N) :
      jointMass (taggedValue z*p-p*taggedValue z) ≤
        |z.1| *(if labelTouches lo hi z.2 then 3*jointMass p else 0) := by
    by_cases hz : labelTouches lo hi z.2
    · rw [if_pos hz]
      exact (tagged_commutator_mass_le z p).trans_eq (by ring)
    · rw [if_neg hz, tagged_commutator_eq_zero_of_not_touches lo hi p hp z hz,
        jointMass_zero, mul_zero]
  calc
    _ ≤ ((taggedStages N k).map (fun z =>
        |z.1| *(if labelTouches lo hi z.2 then 3*jointMass p else 0))).sum :=
      List.sum_le_sum (fun z _ => hpoint z)
    _ = ∑ l : SourceLabel N, originMass (taggedStages N k) l *
        (if labelTouches lo hi l then 3*jointMass p else 0) :=
      tagged_weighted_sum (taggedStages N k)
        (fun l : SourceLabel N => if labelTouches lo hi l then 3*jointMass p else 0)
    _ = 3*rho k*((touchingLabels N lo hi).card : ℝ)*jointMass p := by
      simp_rw [originMass_taggedStages]
      rw [← Finset.mul_sum, ← Finset.sum_filter]
      change rho k*(∑ _l ∈ touchingLabels N lo hi, 3*jointMass p) = _
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

/-- The support interval and its width come from the actual nested residue;
no support or width premise is supplied to this mass estimate. -/
theorem nestedResidue_stage_mass_sum {N : ℕ} (k : ℕ) (a b : TaggedStage N)
    (zs : List (TaggedStage N)) :
    ((taggedStages N k).map (fun z =>
      jointMass (taggedValue z*nestedResidue a b zs-
        nestedResidue a b zs*taggedValue z))).sum ≤
      3*rho k*(7+3*(zs.length : ℝ))*jointMass (nestedResidue a b zs) := by
  by_cases hq : nestedResidue a b zs = 0
  · have he : (0 : Joint (RegisterMatrix N))-0=0 := by abel
    simp [hq, he]
  · obtain ⟨lo,hi,_horder,_hwidth,hsp,hcard⟩ := nestedResidue_locality a b zs hq
    calc
      _ ≤ 3*rho k*((touchingLabels N lo hi).card : ℝ)*
          jointMass (nestedResidue a b zs) :=
        spatialSupport_stage_mass_sum N k lo hi _ hsp
      _ ≤ 3*rho k*((7+3*zs.length : ℕ) : ℝ)*jointMass (nestedResidue a b zs) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard)
            (mul_nonneg (by norm_num) (rho_nonneg k))) (jointMass_nonneg _)
      _ = _ := by push_cast; ring

#print axioms labelJoint_mass_le
#print axioms tagged_commutator_mass_le
#print axioms spatialSupport_stage_mass_sum
#print axioms nestedResidue_stage_mass_sum
end TrotterNonquadraticResearch
