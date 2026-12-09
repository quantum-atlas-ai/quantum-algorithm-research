import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingSharpModular
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingPauliGradient
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliIteratedLocalControl
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliProductSupportCount
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates


/-!
# Collective second-source bound for the noncommuting product Hamiltonian

The original endpoint's second commutator source `[H, [H, P_p]]` of an actual
interaction Hamiltonian `H = pauliProductHamiltonian w J` is expanded exactly
into the two concatenated words of every affected-and-overlapping interaction
pair, keeping the original coefficients, all axes, and arbitrary complex input.
Nested weighted Cauchy, the existing support-card word bound at locality `2k`
with the single-site multiplier, the affected-axis reversal, and a symmetric
pair-mass reversal give the collective estimate at the analytic sufficient
coefficient `2 * (2 * √2 * k * K * M)^4 = 128 * k^4 * K^4 * M^4`, with
`M = noncommutingPauliLocalModularConstant β K k`. No pairwise commutation,
`‖H‖`, `H`/proposal commutation, or pointwise-to-relative conversion premise
occurs; the constant involves neither the site number `n` nor `‖H‖`.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {n : ℕ} {ι : Type*} [Fintype ι]


/-- The second commutator source `[H, [H, P_p]]` in the original coordinates. -/
noncomputable def secondSourceOperator (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (p : Fin n × Fin 3) : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
  pauliProductHamiltonian w J *
      (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) -
    (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) * pauliProductHamiltonian w J

theorem secondSourceOperator_eq (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (p : Fin n × Fin 3) :
    secondSourceOperator w J p =
      pauliProductHamiltonian w J *
        (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) -
      (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) * pauliProductHamiltonian w J := rfl

theorem secondSourceCommutator_pauliProductHamiltonian
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ) (p : Fin n × Fin 3) :
    pauliProductHamiltonian w J *
        (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) -
      (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) * pauliProductHamiltonian w J =
      ∑ j ∈ pauliProductAffectedTerms w p,
        ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
          ((2 * J j * J l : ℝ) : ℂ) •
            (pauliProduct (p :: (w j ++ w l)) - pauliProduct (w l ++ p :: w j)) := by
  classical
  have hfirst := localPauliMatrix_commutator_pauliProductHamiltonian w J p
  have hneg : pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J =
      -∑ j ∈ pauliProductAffectedTerms w p,
        ((2 * J j : ℝ) : ℂ) • pauliProduct (p :: w j) := by
    rw [show pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J =
        -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
          pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) from
        (neg_sub _ _).symm, hfirst]
  have hgen : ∀ (H C : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)),
      H * (-C) - (-C) * H = -(H * C - C * H) := by
    intro H C
    rw [mul_neg, neg_mul]
    abel
  have hstep2 : pauliProductHamiltonian w J *
        (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) -
      (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) * pauliProductHamiltonian w J =
      -∑ j ∈ pauliProductAffectedTerms w p,
        ((2 * J j : ℝ) : ℂ) • (pauliProductHamiltonian w J * pauliProduct (p :: w j) -
          pauliProduct (p :: w j) * pauliProductHamiltonian w J) := by
    rw [hneg, hgen, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
  have hstep3 : ∀ j ∈ pauliProductAffectedTerms w p,
      (pauliProductHamiltonian w J * pauliProduct (p :: w j) -
          pauliProduct (p :: w j) * pauliProductHamiltonian w J) =
      ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
        ((J l : ℝ) : ℂ) • (pauliProduct (w l ++ p :: w j) -
          pauliProduct (p :: w j ++ w l)) := by
    intro j hj
    have haff : pauliProductAffected p (w j) := by
      simpa only [pauliProductAffectedTerms, Finset.mem_filter, Finset.mem_univ, true_and]
        using hj
    have hsite : p.1 ∈ pauliProductSupport (w j) := pauliProductAffected_support p (w j) haff
    have h := pauliProductHamiltonian_commutator_eq_overlap_sum w J (p :: w j)
    rw [pauliProductSupport_cons_of_mem p (w j) hsite] at h
    exact h
  have key : ∀ j ∈ pauliProductAffectedTerms w p,
      ((2 * J j : ℝ) : ℂ) • (pauliProductHamiltonian w J * pauliProduct (p :: w j) -
          pauliProduct (p :: w j) * pauliProductHamiltonian w J) =
      -∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
        ((2 * J j * J l : ℝ) : ℂ) • (pauliProduct (p :: w j ++ w l) -
          pauliProduct (w l ++ p :: w j)) := by
    intro j hj
    rw [hstep3 j hj, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hcoe : ((2 * J j : ℝ) : ℂ) * ((J l : ℝ) : ℂ) = ((2 * J j * J l : ℝ) : ℂ) := by
      push_cast; ring
    rw [smul_smul, smul_sub, hcoe]
    rw [smul_sub, neg_sub]
  calc pauliProductHamiltonian w J *
        (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) -
      (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) * pauliProductHamiltonian w J =
      -∑ j ∈ pauliProductAffectedTerms w p,
        ((2 * J j : ℝ) : ℂ) • (pauliProductHamiltonian w J * pauliProduct (p :: w j) -
          pauliProduct (p :: w j) * pauliProductHamiltonian w J) := hstep2
    _ = -(∑ j ∈ pauliProductAffectedTerms w p,
        -∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
          ((2 * J j * J l : ℝ) : ℂ) • (pauliProduct (p :: w j ++ w l) -
            pauliProduct (w l ++ p :: w j))) :=
        congrArg Neg.neg (Finset.sum_congr rfl fun j hj => key j hj)
    _ = ∑ j ∈ pauliProductAffectedTerms w p,
        ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
          ((2 * J j * J l : ℝ) : ℂ) • (pauliProduct (p :: (w j ++ w l)) -
            pauliProduct (w l ++ p :: w j)) := by
        rw [Finset.sum_neg_distrib, neg_neg]
        simp only [List.cons_append]

/-! ## Part 2: Y-gradient expansion and per-p weighted Cauchy -/

theorem secondSourceGradient_pauliProductHamiltonian_eq
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (p : Fin n × Fin 3) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    secondSourceOperator w J p * Y - Y * secondSourceOperator w J p =
    ∑ j ∈ pauliProductAffectedTerms w p,
      ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
        ((2 * J j * J l : ℝ) : ℂ) •
          ((pauliProduct (p :: (w j ++ w l)) * Y - Y * pauliProduct (p :: (w j ++ w l))) -
            (pauliProduct (w l ++ p :: w j) * Y - Y * pauliProduct (w l ++ p :: w j))) := by
  rw [show secondSourceOperator w J p =
      pauliProductHamiltonian w J *
        (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) -
      (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) * pauliProductHamiltonian w J from rfl,
    secondSourceCommutator_pauliProductHamiltonian w J p]
  simp only [Finset.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    ← smul_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_sub, sub_mul]
  module

omit [Fintype ι] in
/-- Pure-arithmetic Cauchy skeleton: nested weighted Cauchy over affected and
overlapping pairs, with the coefficient mass supplied as a hypothesis. -/
private theorem secondSourceCauchyCore (S : Finset ι) (ovl : ι → Finset ι)
    (dm dp : ι → ι → ℝ) (J : ι → ℝ) (k : ℕ) (K : ℝ) (hK0 : 0 ≤ K)
    (hdm : ∀ j l, 0 ≤ dm j l) (hdp : ∀ j l, 0 ≤ dp j l)
    (hmass : (∑ j ∈ S, ∑ l ∈ ovl j, 2 * |J j| * |J l|) ≤ 2 * (k : ℝ) * K * K)
    (X : ℝ) (hX0 : 0 ≤ X)
    (hX : X ≤ ∑ j ∈ S, ∑ l ∈ ovl j, 2 * |J j| * |J l| * (dm j l + dp j l)) :
    X ^ 2 ≤ (4 * (k : ℝ) * K ^ 2) * ∑ j ∈ S, ∑ l ∈ ovl j,
      2 * |J j| * |J l| * (dm j l ^ 2 + dp j l ^ 2) := by
  classical
  have hcoef : ∀ j l, 0 ≤ 2 * |J j| * |J l| := by
    intro j l
    exact mul_nonneg (by norm_num) (abs_nonneg _)
  have hinner : ∀ j ∈ S,
      (∑ l ∈ ovl j, 2 * |J j| * |J l| * (dm j l + dp j l)) ^ 2 ≤
      (∑ l ∈ ovl j, 2 * |J j| * |J l|) *
        (∑ l ∈ ovl j, 2 * |J j| * |J l| * (dm j l + dp j l) ^ 2) :=
    fun j _ => Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (r := fun l => 2 * |J j| * |J l| * (dm j l + dp j l))
      (f := fun l => 2 * |J j| * |J l|)
      (g := fun l => 2 * |J j| * |J l| * (dm j l + dp j l) ^ 2)
      (fun l _ => hcoef j l)
      (fun l _ => mul_nonneg (hcoef j l) (sq_nonneg _))
      (fun l _ => le_of_eq (by ring))
  have houter : (∑ j ∈ S, ∑ l ∈ ovl j, 2 * |J j| * |J l| * (dm j l + dp j l)) ^ 2 ≤
      (∑ j ∈ S, ∑ l ∈ ovl j, 2 * |J j| * |J l|) *
        (∑ j ∈ S, ∑ l ∈ ovl j, 2 * |J j| * |J l| * (dm j l + dp j l) ^ 2) :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (r := fun j => ∑ l ∈ ovl j, 2 * |J j| * |J l| * (dm j l + dp j l))
      (f := fun j => ∑ l ∈ ovl j, 2 * |J j| * |J l|)
      (g := fun j => ∑ l ∈ ovl j, 2 * |J j| * |J l| * (dm j l + dp j l) ^ 2)
      (fun j _ => Finset.sum_nonneg fun l _ => hcoef j l)
      (fun j _ => Finset.sum_nonneg fun l _ => mul_nonneg (hcoef j l) (sq_nonneg _))
      (fun j hj => hinner j hj)
  have h2 : (∑ j ∈ S, ∑ l ∈ ovl j, 2 * |J j| * |J l| * (dm j l + dp j l) ^ 2) ≤
      2 * ∑ j ∈ S, ∑ l ∈ ovl j,
        2 * |J j| * |J l| * (dm j l ^ 2 + dp j l ^ 2) := by
    have hesq : ∀ j l, (dm j l + dp j l) ^ 2 ≤ 2 * dm j l ^ 2 + 2 * dp j l ^ 2 := by
      intro j l
      have he : (dm j l + dp j l) ^ 2 =
          dm j l ^ 2 + 2 * (dm j l * dp j l) + dp j l ^ 2 := by ring
      have hb : 2 * (dm j l * dp j l) ≤ dm j l ^ 2 + dp j l ^ 2 := by
        have h1 : 0 ≤ (dm j l - dp j l) ^ 2 := sq_nonneg _
        nlinarith only [h1]
      rw [he]
      linarith [hb]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have h2a : 2 * |J j| * |J l| * (dm j l + dp j l) ^ 2 ≤
        2 * |J j| * |J l| * (2 * dm j l ^ 2 + 2 * dp j l ^ 2) :=
      mul_le_mul_of_nonneg_left (hesq j l) (hcoef j l)
    calc 2 * |J j| * |J l| * (dm j l + dp j l) ^ 2 ≤
          2 * |J j| * |J l| * (2 * dm j l ^ 2 + 2 * dp j l ^ 2) := h2a
      _ = 2 * (2 * |J j| * |J l| * (dm j l ^ 2 + dp j l ^ 2)) := by ring
  have hsum0 : 0 ≤ ∑ j ∈ S, ∑ l ∈ ovl j, 2 * |J j| * |J l| * (dm j l + dp j l) :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (hcoef j l) (add_nonneg (hdm j l) (hdp j l))
  have hsquare : X ^ 2 ≤
      (∑ j ∈ S, ∑ l ∈ ovl j, 2 * |J j| * |J l| * (dm j l + dp j l)) ^ 2 := by
    calc X ^ 2 = X * X := sq X
      _ ≤ (∑ j ∈ S, ∑ l ∈ ovl j, 2 * |J j| * |J l| * (dm j l + dp j l)) *
            (∑ j ∈ S, ∑ l ∈ ovl j, 2 * |J j| * |J l| * (dm j l + dp j l)) :=
          mul_le_mul hX hX hX0 hsum0
      _ = (∑ j ∈ S, ∑ l ∈ ovl j, 2 * |J j| * |J l| * (dm j l + dp j l)) ^ 2 :=
          (sq _).symm
  have hsumSq : 0 ≤ ∑ j ∈ S, ∑ l ∈ ovl j, 2 * |J j| * |J l| * (dm j l + dp j l) ^ 2 :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (hcoef j l) (sq_nonneg _)
  have hbK : 0 ≤ 2 * (k : ℝ) * K * K :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hK0) hK0
  calc X ^ 2
      ≤ (∑ j ∈ S, ∑ l ∈ ovl j, 2 * |J j| * |J l| * (dm j l + dp j l)) ^ 2 := hsquare
    _ ≤ (∑ j ∈ S, ∑ l ∈ ovl j, 2 * |J j| * |J l|) *
        (∑ j ∈ S, ∑ l ∈ ovl j, 2 * |J j| * |J l| * (dm j l + dp j l) ^ 2) := houter
    _ ≤ (2 * (k : ℝ) * K * K) *
        (2 * ∑ j ∈ S, ∑ l ∈ ovl j,
          2 * |J j| * |J l| * (dm j l ^ 2 + dp j l ^ 2)) :=
        mul_le_mul hmass h2 hsumSq hbK
    _ = (4 * (k : ℝ) * K ^ 2) *
        (∑ j ∈ S, ∑ l ∈ ovl j,
          2 * |J j| * |J l| * (dm j l ^ 2 + dp j l ^ 2)) := by ring

/-- Per-axis weighted Cauchy bound for the actual second source. -/
theorem kmsNorm_secondSourceGradient_sq_le
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (ρ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) (k : ℕ)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (p : Fin n × Fin 3) :
    kmsNorm ρ (secondSourceOperator w J p * Y - Y * secondSourceOperator w J p) ^ 2 ≤
      (4 * (k : ℝ) * K ^ 2) *
        ∑ j ∈ pauliProductAffectedTerms w p,
          ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
            2 * |J j| * |J l| *
              (kmsNorm ρ (pauliProduct (p :: (w j ++ w l)) * Y -
                  Y * pauliProduct (p :: (w j ++ w l))) ^ 2 +
                kmsNorm ρ (pauliProduct (w l ++ p :: w j) * Y -
                  Y * pauliProduct (w l ++ p :: w j)) ^ 2) := by
  classical
  have hcoe : ∀ j l, ‖((2 * J j * J l : ℝ) : ℂ)‖ = 2 * |J j| * |J l| := by
    intro j l
    norm_num [Complex.norm_real, abs_mul, abs_two]
  have hnorm : kmsNorm ρ (secondSourceOperator w J p * Y - Y * secondSourceOperator w J p) ≤
      ∑ j ∈ pauliProductAffectedTerms w p,
        ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
          2 * |J j| * |J l| *
            (kmsNorm ρ (pauliProduct (p :: (w j ++ w l)) * Y -
                Y * pauliProduct (p :: (w j ++ w l))) +
              kmsNorm ρ (pauliProduct (w l ++ p :: w j) * Y -
                Y * pauliProduct (w l ++ p :: w j))) := by
    rw [secondSourceGradient_pauliProductHamiltonian_eq w J p Y]
    refine (kmsNorm_sum_le_source ρ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (kmsNorm_sum_le_source ρ _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [kmsNorm_smul_source, hcoe j l]
    exact mul_le_mul_of_nonneg_left (kmsNorm_sub_le_source ρ _ _) (by positivity)
  have hmass : (∑ j ∈ pauliProductAffectedTerms w p,
        ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)), 2 * |J j| * |J l|) ≤
      2 * (k : ℝ) * K * K := by
    have hsplit : ∀ j ∈ pauliProductAffectedTerms w p,
        (∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)), 2 * |J j| * |J l|) =
        2 * |J j| *
          (∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)), |J l|) := by
      intro j _
      rw [← Finset.mul_sum]
    calc (∑ j ∈ pauliProductAffectedTerms w p,
            ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)), 2 * |J j| * |J l|)
        = ∑ j ∈ pauliProductAffectedTerms w p, 2 * |J j| *
            (∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)), |J l|) :=
          Finset.sum_congr rfl fun j hj => hsplit j hj
      _ ≤ ∑ j ∈ pauliProductAffectedTerms w p, 2 * |J j| * ((k : ℝ) * K) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (pauliProductOverlapTerms_strength_le w J K hK (pauliProductSupport (w j))).trans
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hk j)) hK0)
      _ = 2 * ((k : ℝ) * K) *
          (∑ j ∈ pauliProductAffectedTerms w p, |J j|) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 2 * ((k : ℝ) * K) * K :=
          mul_le_mul_of_nonneg_left
            ((pauliProductAffectedTerms_strength_le w J p).trans (hK p.1)) (by positivity)
      _ = 2 * (k : ℝ) * K * K := by ring
  exact secondSourceCauchyCore (pauliProductAffectedTerms w p)
    (fun j => pauliProductOverlapTerms w (pauliProductSupport (w j)))
    (fun j l => kmsNorm ρ (pauliProduct (p :: (w j ++ w l)) * Y -
      Y * pauliProduct (p :: (w j ++ w l))))
    (fun j l => kmsNorm ρ (pauliProduct (w l ++ p :: w j) * Y -
      Y * pauliProduct (w l ++ p :: w j)))
    J k K hK0 (fun j l => Real.sqrt_nonneg _) (fun j l => Real.sqrt_nonneg _) hmass
    _ (Real.sqrt_nonneg _) hnorm


/-! ## Part 3: support helpers, pair mass, generic collective theorem -/

private theorem secondSourceSupport_append (A B : List (Fin n × Fin 3)) :
    pauliProductSupport (A ++ B) = pauliProductSupport A ∪ pauliProductSupport B := by
  simp [pauliProductSupport, List.map_append, List.toFinset_append]

/-- Pair-mass reversal at fixed site: overlapping interaction pairs with both
supports' gradient mass, split into the two symmetric contributions. -/
private theorem secondSourcePairMass_le (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) (k : ℕ)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k) :
    (∑ j, ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
      |J j| * |J l| * ∑ i ∈ (pauliProductSupport (w j) ∪ pauliProductSupport (w l)), g i) ≤
      2 * (k : ℝ) * K * K * ∑ i, g i := by
  classical
  have hkK : 0 ≤ (k : ℝ) * K := mul_nonneg (Nat.cast_nonneg _) hK0
  have hunion : ∀ (A B : Finset (Fin n)),
      (∑ i ∈ A ∪ B, g i) ≤ (∑ i ∈ A, g i) + ∑ i ∈ B, g i := by
    intro A B
    have hdisj : Disjoint A (B \ A) := Finset.disjoint_sdiff
    have hset : A ∪ B = A ∪ (B \ A) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    have hsplit : (∑ i ∈ A ∪ B, g i) = (∑ i ∈ A, g i) + ∑ i ∈ B \ A, g i := by
      rw [hset, Finset.sum_union hdisj]
    rw [hsplit]
    exact add_le_add (le_refl _)
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun i _ _ => hg i))
  have hgA : ∀ A : Finset (Fin n), 0 ≤ ∑ i ∈ A, g i := fun A =>
    Finset.sum_nonneg fun i _ => hg i
  have hmassS : ∀ j : ι, (∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
      |J l|) ≤ (k : ℝ) * K := fun j =>
    (pauliProductOverlapTerms_strength_le w J K hK (pauliProductSupport (w j))).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hk j)) hK0)
  have hsplitL : (∑ j, ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
      |J j| * |J l| * ∑ i ∈ (pauliProductSupport (w j) ∪ pauliProductSupport (w l)), g i) ≤
      (∑ j, ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
        |J j| * |J l| * ∑ i ∈ pauliProductSupport (w j), g i) +
      (∑ j, ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
        |J j| * |J l| * ∑ i ∈ pauliProductSupport (w l), g i) := by
    calc (∑ j, ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
          |J j| * |J l| * ∑ i ∈ (pauliProductSupport (w j) ∪ pauliProductSupport (w l)), g i)
        ≤ ∑ j, ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
            (|J j| * |J l| * ∑ i ∈ pauliProductSupport (w j), g i +
              |J j| * |J l| * ∑ i ∈ pauliProductSupport (w l), g i) := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine Finset.sum_le_sum fun l _ => ?_
          have hu := hunion (pauliProductSupport (w j)) (pauliProductSupport (w l))
          have hmul := mul_le_mul_of_nonneg_left hu
            (mul_nonneg (abs_nonneg (J j)) (abs_nonneg (J l)))
          rw [mul_add] at hmul
          exact hmul
      _ = (∑ j, ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
            |J j| * |J l| * ∑ i ∈ pauliProductSupport (w j), g i) +
          (∑ j, ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
            |J j| * |J l| * ∑ i ∈ pauliProductSupport (w l), g i) := by
          simp only [Finset.sum_add_distrib]
  have hpart1 : (∑ j, ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
      |J j| * |J l| * ∑ i ∈ pauliProductSupport (w j), g i) ≤
      (k : ℝ) * K * K * ∑ i, g i := by
    calc (∑ j, ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
          |J j| * |J l| * ∑ i ∈ pauliProductSupport (w j), g i)
        = ∑ j, |J j| * (∑ i ∈ pauliProductSupport (w j), g i) *
            (∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)), |J l|) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ ≤ ∑ j, |J j| * (∑ i ∈ pauliProductSupport (w j), g i) * ((k : ℝ) * K) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left (hmassS j)
            (mul_nonneg (abs_nonneg _) (hgA (pauliProductSupport (w j))))
      _ = ((k : ℝ) * K) * (∑ j, |J j| * ∑ i ∈ pauliProductSupport (w j), g i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = ((k : ℝ) * K) * (∑ i, pauliProductLocalStrength w J i * g i) := by
          rw [sum_pauliProductSupport_weights w J g]
      _ ≤ ((k : ℝ) * K) * (∑ i, K * g i) := by
          refine mul_le_mul_of_nonneg_left ?_ hkK
          exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hK i) (hg i)
      _ = (k : ℝ) * K * K * ∑ i, g i := by
          rw [← Finset.mul_sum]
          ring
  have hswap : (∑ j, ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
      |J j| * |J l| * ∑ i ∈ pauliProductSupport (w l), g i) =
      ∑ l, ∑ j ∈ pauliProductOverlapTerms w (pauliProductSupport (w l)),
      |J j| * |J l| * ∑ i ∈ pauliProductSupport (w l), g i := by
    simp only [pauliProductOverlapTerms, Finset.sum_filter]
    conv_lhs => rw [Finset.sum_comm]
    simp only [disjoint_comm]
  have hpart2 : (∑ l, ∑ j ∈ pauliProductOverlapTerms w (pauliProductSupport (w l)),
      |J j| * |J l| * ∑ i ∈ pauliProductSupport (w l), g i) ≤
      (k : ℝ) * K * K * ∑ i, g i := by
    calc (∑ l, ∑ j ∈ pauliProductOverlapTerms w (pauliProductSupport (w l)),
          |J j| * |J l| * ∑ i ∈ pauliProductSupport (w l), g i)
        = ∑ l, |J l| * (∑ i ∈ pauliProductSupport (w l), g i) *
            (∑ j ∈ pauliProductOverlapTerms w (pauliProductSupport (w l)), |J j|) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ l, |J l| * (∑ i ∈ pauliProductSupport (w l), g i) * ((k : ℝ) * K) := by
          refine Finset.sum_le_sum fun l _ => ?_
          exact mul_le_mul_of_nonneg_left (hmassS l)
            (mul_nonneg (abs_nonneg _) (hgA (pauliProductSupport (w l))))
      _ = ((k : ℝ) * K) * (∑ l, |J l| * ∑ i ∈ pauliProductSupport (w l), g i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = ((k : ℝ) * K) * (∑ i, pauliProductLocalStrength w J i * g i) := by
          rw [sum_pauliProductSupport_weights w J g]
      _ ≤ ((k : ℝ) * K) * (∑ i, K * g i) := by
          refine mul_le_mul_of_nonneg_left ?_ hkK
          exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hK i) (hg i)
      _ = (k : ℝ) * K * K * ∑ i, g i := by
          rw [← Finset.mul_sum]
          ring
  calc (∑ j, ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
        |J j| * |J l| * ∑ i ∈ (pauliProductSupport (w j) ∪ pauliProductSupport (w l)), g i)
      ≤ (∑ j, ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
          |J j| * |J l| * ∑ i ∈ pauliProductSupport (w j), g i) +
        (∑ l, ∑ j ∈ pauliProductOverlapTerms w (pauliProductSupport (w l)),
          |J j| * |J l| * ∑ i ∈ pauliProductSupport (w l), g i) := by
        rw [← hswap]
        exact hsplitL
    _ ≤ ((k : ℝ) * K * K * ∑ i, g i) + ((k : ℝ) * K * K * ∑ i, g i) :=
        add_le_add hpart1 hpart2
    _ = 2 * (k : ℝ) * K * K * ∑ i, g i := by ring

/-- The genuinely noncommuting collective second-source estimate for an actual
product Hamiltonian, with an arbitrary single-site multiplier. No pairwise
commutation or `H`/conjugate commutation premise; the constant involves
neither the site number `n` nor `‖H‖`. -/
theorem noncommutingPauliProduct_secondSourceGradient_le
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    {ρ : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hρ : ρ.PosDef)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (K M : ℝ) (hK0 : 0 ≤ K) (hM : 1 ≤ M)
    (k : ℕ) (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsharp : ∀ p : Fin n × Fin 3, ‖sharp ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M)
    (hflat : ∀ p : Fin n × Fin 3, ‖flat ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M) :
    (∑ p : Fin n × Fin 3,
      kmsNorm ρ (secondSourceOperator w J p * Y - Y * secondSourceOperator w J p) ^ 2) ≤
      (128 * (k : ℝ) ^ 4 * K ^ 4 * (M ^ (2 * k - 1)) ^ 2) *
        ∑ p : Fin n × Fin 3, kmsNorm ρ
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 := by
  classical
  have hg : ∀ i, 0 ≤ pauliSiteGradient ρ Y i := fun i => pauliSiteGradient_nonneg ρ Y i
  have hword1 : ∀ (p : Fin n × Fin 3) (j : ι), j ∈ pauliProductAffectedTerms w p →
      ∀ l : ι, kmsNorm ρ (pauliProduct (p :: (w j ++ w l)) * Y -
          Y * pauliProduct (p :: (w j ++ w l))) ^ 2 ≤
        (2 * (k : ℝ)) * (M ^ (2 * k - 1)) ^ 2 *
          ∑ i ∈ (pauliProductSupport (w j) ∪ pauliProductSupport (w l)),
            pauliSiteGradient ρ Y i := by
    intro p j hj l
    have haff : pauliProductAffected p (w j) := by
      simpa only [pauliProductAffectedTerms, Finset.mem_filter, Finset.mem_univ, true_and]
        using hj
    have hsite : p.1 ∈ pauliProductSupport (w j) := pauliProductAffected_support p (w j) haff
    have hsupp : pauliProductSupport (p :: (w j ++ w l)) =
        pauliProductSupport (w j) ∪ pauliProductSupport (w l) := by
      rw [pauliProductSupport_cons_of_mem p (w j ++ w l) ?_,
        secondSourceSupport_append]
      rw [secondSourceSupport_append]
      exact Finset.mem_union_left _ hsite
    have hcard : (pauliProductSupport (p :: (w j ++ w l))).card ≤ 2 * k := by
      rw [hsupp]
      have hu := Finset.card_union_le (pauliProductSupport (w j))
        (pauliProductSupport (w l))
      have hj := hk j
      have hl := hk l
      omega
    have h := kmsNorm_pauliProduct_commutator_sq_le_support_of_card hρ
      (p :: (w j ++ w l)) Y M hM (2 * k) hcard hsharp hflat
    rw [hsupp] at h
    calc kmsNorm ρ (pauliProduct (p :: (w j ++ w l)) * Y -
          Y * pauliProduct (p :: (w j ++ w l))) ^ 2
        ≤ ((2 * k : ℕ) : ℝ) * (M ^ (2 * k - 1)) ^ 2 *
            ∑ i ∈ (pauliProductSupport (w j) ∪ pauliProductSupport (w l)),
              pauliSiteGradient ρ Y i := h
      _ = (2 * (k : ℝ)) * (M ^ (2 * k - 1)) ^ 2 *
          ∑ i ∈ (pauliProductSupport (w j) ∪ pauliProductSupport (w l)),
            pauliSiteGradient ρ Y i := by
          push_cast
          ring
  have hword2 : ∀ (p : Fin n × Fin 3) (j : ι), j ∈ pauliProductAffectedTerms w p →
      ∀ l : ι, kmsNorm ρ (pauliProduct (w l ++ p :: w j) * Y -
          Y * pauliProduct (w l ++ p :: w j)) ^ 2 ≤
        (2 * (k : ℝ)) * (M ^ (2 * k - 1)) ^ 2 *
          ∑ i ∈ (pauliProductSupport (w j) ∪ pauliProductSupport (w l)),
            pauliSiteGradient ρ Y i := by
    intro p j hj l
    have haff : pauliProductAffected p (w j) := by
      simpa only [pauliProductAffectedTerms, Finset.mem_filter, Finset.mem_univ, true_and]
        using hj
    have hsite : p.1 ∈ pauliProductSupport (w j) := pauliProductAffected_support p (w j) haff
    have hsupp : pauliProductSupport (w l ++ p :: w j) =
        pauliProductSupport (w j) ∪ pauliProductSupport (w l) := by
      rw [secondSourceSupport_append, pauliProductSupport_cons_of_mem p (w j) hsite,
        Finset.union_comm]
    have hcard : (pauliProductSupport (w l ++ p :: w j)).card ≤ 2 * k := by
      rw [hsupp]
      have hu := Finset.card_union_le (pauliProductSupport (w j))
        (pauliProductSupport (w l))
      have hj := hk j
      have hl := hk l
      omega
    have h := kmsNorm_pauliProduct_commutator_sq_le_support_of_card hρ
      (w l ++ p :: w j) Y M hM (2 * k) hcard hsharp hflat
    rw [hsupp] at h
    calc kmsNorm ρ (pauliProduct (w l ++ p :: w j) * Y -
          Y * pauliProduct (w l ++ p :: w j)) ^ 2
        ≤ ((2 * k : ℕ) : ℝ) * (M ^ (2 * k - 1)) ^ 2 *
            ∑ i ∈ (pauliProductSupport (w j) ∪ pauliProductSupport (w l)),
              pauliSiteGradient ρ Y i := h
      _ = (2 * (k : ℝ)) * (M ^ (2 * k - 1)) ^ 2 *
          ∑ i ∈ (pauliProductSupport (w j) ∪ pauliProductSupport (w l)),
            pauliSiteGradient ρ Y i := by
          push_cast
          ring
  have hBpl : ∀ (p : Fin n × Fin 3) (j : ι), j ∈ pauliProductAffectedTerms w p →
      ∀ l : ι, l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)) →
      (2 * |J j| * |J l| *
        (kmsNorm ρ (pauliProduct (p :: (w j ++ w l)) * Y -
            Y * pauliProduct (p :: (w j ++ w l))) ^ 2 +
          kmsNorm ρ (pauliProduct (w l ++ p :: w j) * Y -
            Y * pauliProduct (w l ++ p :: w j)) ^ 2)) ≤
      (4 * (2 * (k : ℝ)) * (M ^ (2 * k - 1)) ^ 2) *
      (|J j| * |J l| *
        ∑ i ∈ (pauliProductSupport (w j) ∪ pauliProductSupport (w l)),
          pauliSiteGradient ρ Y i) := by
    intro p j hj l _
    have h1 := hword1 p j hj l
    have h2 := hword2 p j hj l
    have hsum : (kmsNorm ρ (pauliProduct (p :: (w j ++ w l)) * Y -
          Y * pauliProduct (p :: (w j ++ w l))) ^ 2 +
        kmsNorm ρ (pauliProduct (w l ++ p :: w j) * Y -
          Y * pauliProduct (w l ++ p :: w j)) ^ 2) ≤ 2 *
        ((2 * (k : ℝ)) * (M ^ (2 * k - 1)) ^ 2) *
      (∑ i ∈ (pauliProductSupport (w j) ∪ pauliProductSupport (w l)),
        pauliSiteGradient ρ Y i) := by
      have h12 := add_le_add h1 h2
      have hgnn : 0 ≤ ∑ i ∈ (pauliProductSupport (w j) ∪ pauliProductSupport (w l)),
          pauliSiteGradient ρ Y i :=
        Finset.sum_nonneg fun i _ => hg i
      linarith [h12, hgnn]
    have hnn2 : 0 ≤ 2 * |J j| * |J l| := by positivity
    calc 2 * |J j| * |J l| *
          (kmsNorm ρ (pauliProduct (p :: (w j ++ w l)) * Y -
              Y * pauliProduct (p :: (w j ++ w l))) ^ 2 +
            kmsNorm ρ (pauliProduct (w l ++ p :: w j) * Y -
              Y * pauliProduct (w l ++ p :: w j)) ^ 2)
        ≤ 2 * |J j| * |J l| * (2 * ((2 * (k : ℝ)) * (M ^ (2 * k - 1)) ^ 2) *
            (∑ i ∈ (pauliProductSupport (w j) ∪ pauliProductSupport (w l)),
              pauliSiteGradient ρ Y i)) :=
          mul_le_mul_of_nonneg_left hsum hnn2
      _ = (4 * (2 * (k : ℝ)) * (M ^ (2 * k - 1)) ^ 2) * (|J j| * |J l| *
          (∑ i ∈ (pauliProductSupport (w j) ∪ pauliProductSupport (w l)),
            pauliSiteGradient ρ Y i)) := by
          ring
  have hB : (∑ p : Fin n × Fin 3, ∑ j ∈ pauliProductAffectedTerms w p,
      ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
      2 * |J j| * |J l| *
        (kmsNorm ρ (pauliProduct (p :: (w j ++ w l)) * Y -
            Y * pauliProduct (p :: (w j ++ w l))) ^ 2 +
          kmsNorm ρ (pauliProduct (w l ++ p :: w j) * Y -
            Y * pauliProduct (w l ++ p :: w j)) ^ 2)) ≤
      ∑ p : Fin n × Fin 3, ∑ j ∈ pauliProductAffectedTerms w p,
      ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
      (4 * (2 * (k : ℝ)) * (M ^ (2 * k - 1)) ^ 2) *
      (|J j| * |J l| *
        ∑ i ∈ (pauliProductSupport (w j) ∪ pauliProductSupport (w l)),
          pauliSiteGradient ρ Y i) :=
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n × Fin 3))) fun p _ =>
      Finset.sum_le_sum fun j hj =>
      Finset.sum_le_sum fun l hl => hBpl p j hj l hl
  have hC : (∑ p : Fin n × Fin 3, ∑ j ∈ pauliProductAffectedTerms w p,
      ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
      (4 * (2 * (k : ℝ)) * (M ^ (2 * k - 1)) ^ 2) * (|J j| * |J l| *
        ∑ i ∈ (pauliProductSupport (w j) ∪ pauliProductSupport (w l)),
          pauliSiteGradient ρ Y i)) =
      (4 * (2 * (k : ℝ)) * (M ^ (2 * k - 1)) ^ 2) * ∑ p : Fin n × Fin 3,
      ∑ j ∈ pauliProductAffectedTerms w p,
      ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
      |J j| * |J l| *
        ∑ i ∈ (pauliProductSupport (w j) ∪ pauliProductSupport (w l)),
          pauliSiteGradient ρ Y i := by
    simp only [Finset.mul_sum]
  have hpair := secondSourcePairMass_le w J _ hg K hK0 hK k hk
  have hrev := sum_pauliProductAffectedTerms_weights_le_support_card w
    (fun j => ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
      |J j| * |J l| *
        ∑ i ∈ (pauliProductSupport (w j) ∪ pauliProductSupport (w l)),
          pauliSiteGradient ρ Y i)
    (fun j => Finset.sum_nonneg fun l _ => mul_nonneg (mul_nonneg (abs_nonneg _)
      (abs_nonneg _)) (Finset.sum_nonneg fun i _ => hg i)) k hk
  calc (∑ p : Fin n × Fin 3,
        kmsNorm ρ (secondSourceOperator w J p * Y - Y * secondSourceOperator w J p) ^ 2)
      ≤ (4 * (k : ℝ) * K ^ 2) * ∑ p : Fin n × Fin 3,
          ∑ j ∈ pauliProductAffectedTerms w p,
          ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
          2 * |J j| * |J l| *
            (kmsNorm ρ (pauliProduct (p :: (w j ++ w l)) * Y -
                Y * pauliProduct (p :: (w j ++ w l))) ^ 2 +
              kmsNorm ρ (pauliProduct (w l ++ p :: w j) * Y -
                Y * pauliProduct (w l ++ p :: w j)) ^ 2) := by
        calc (∑ p : Fin n × Fin 3,
              kmsNorm ρ (secondSourceOperator w J p * Y - Y * secondSourceOperator w J p) ^ 2)
            ≤ ∑ p : Fin n × Fin 3, (4 * (k : ℝ) * K ^ 2) *
                ∑ j ∈ pauliProductAffectedTerms w p,
                ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
                2 * |J j| * |J l| *
                  (kmsNorm ρ (pauliProduct (p :: (w j ++ w l)) * Y -
                      Y * pauliProduct (p :: (w j ++ w l))) ^ 2 +
                    kmsNorm ρ (pauliProduct (w l ++ p :: w j) * Y -
                      Y * pauliProduct (w l ++ p :: w j)) ^ 2) :=
              Finset.sum_le_sum fun p _ =>
                kmsNorm_secondSourceGradient_sq_le w J ρ Y K hK0 hK k hk p
          _ = (4 * (k : ℝ) * K ^ 2) * ∑ p : Fin n × Fin 3,
                ∑ j ∈ pauliProductAffectedTerms w p,
                ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
                2 * |J j| * |J l| *
                  (kmsNorm ρ (pauliProduct (p :: (w j ++ w l)) * Y -
                      Y * pauliProduct (p :: (w j ++ w l))) ^ 2 +
                    kmsNorm ρ (pauliProduct (w l ++ p :: w j) * Y -
                      Y * pauliProduct (w l ++ p :: w j)) ^ 2) :=
              by rw [Finset.mul_sum]
    _ ≤ (4 * (k : ℝ) * K ^ 2) * ∑ p : Fin n × Fin 3,
          ∑ j ∈ pauliProductAffectedTerms w p,
          ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
          (4 * (2 * (k : ℝ)) * (M ^ (2 * k - 1)) ^ 2) *
          (|J j| * |J l| *
            ∑ i ∈ (pauliProductSupport (w j) ∪ pauliProductSupport (w l)),
              pauliSiteGradient ρ Y i) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ = (4 * (k : ℝ) * K ^ 2 * (4 * (2 * (k : ℝ)) * (M ^ (2 * k - 1)) ^ 2)) *
          ∑ p : Fin n × Fin 3,
          ∑ j ∈ pauliProductAffectedTerms w p,
          ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
          |J j| * |J l| *
            ∑ i ∈ (pauliProductSupport (w j) ∪ pauliProductSupport (w l)),
              pauliSiteGradient ρ Y i := by
        rw [hC]
        ring
    _ ≤ (4 * (k : ℝ) * K ^ 2 * (4 * (2 * (k : ℝ)) * (M ^ (2 * k - 1)) ^ 2)) *
          (2 * (k : ℝ) * ∑ j,
            ∑ l ∈ pauliProductOverlapTerms w (pauliProductSupport (w j)),
            |J j| * |J l| *
              ∑ i ∈ (pauliProductSupport (w j) ∪ pauliProductSupport (w l)),
                pauliSiteGradient ρ Y i) :=
        mul_le_mul_of_nonneg_left hrev (by positivity)
    _ ≤ (4 * (k : ℝ) * K ^ 2 * (4 * (2 * (k : ℝ)) * (M ^ (2 * k - 1)) ^ 2)) *
          (2 * (k : ℝ) * (2 * (k : ℝ) * K * K * ∑ i, pauliSiteGradient ρ Y i)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpair (by positivity))
          (by positivity)
    _ = (128 * (k : ℝ) ^ 4 * K ^ 4 * (M ^ (2 * k - 1)) ^ 2) *
        ∑ i, pauliSiteGradient ρ Y i := by
        ring
    _ = (128 * (k : ℝ) ^ 4 * K ^ 4 * (M ^ (2 * k - 1)) ^ 2) *
        ∑ p : Fin n × Fin 3, kmsNorm ρ
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 := by
        rw [Fintype.sum_prod_type]
        simp only [pauliSiteGradient]


/-! ## Part 4: sharp modular consumer at the analytic sufficient coefficient -/

/-- The single-site multiplier raised to word locality `2 * k - 1` is at most
the fourth power of the full local modular constant. -/
theorem noncommutingSingleSiteModular_wordCost_le_two_k (β K : ℝ) (hK0 : 0 ≤ K)
    (k : ℕ) (hk1 : 0 < k) (hsmall : |β| * (k : ℝ) * K < 2) :
    (noncommutingPauliSingleSiteModularConstant β K k ^ (2 * k - 1)) ^ 2 ≤
      noncommutingPauliLocalModularConstant β K k ^ 4 := by
  have hM : 1 ≤ noncommutingPauliLocalModularConstant β K k :=
    one_le_noncommutingPauliLocalModularConstant β K hK0 k hsmall
  have hM0 : 0 ≤ noncommutingPauliLocalModularConstant β K k :=
    le_trans zero_le_one hM
  have hkp : 0 < (k : ℝ) := by exact_mod_cast hk1
  have h2k : 1 ≤ 2 * k := by omega
  have heq : noncommutingPauliSingleSiteModularConstant β K k ^ (2 * k - 1) =
      noncommutingPauliLocalModularConstant β K k ^ (((2 * k - 1 : ℕ) : ℝ) / k) := by
    unfold noncommutingPauliSingleSiteModularConstant
    rw [← Real.rpow_natCast _ (2 * k - 1), ← Real.rpow_mul hM0]
    congr 1
    ring
  have hfrac : (((2 * k - 1 : ℕ) : ℝ) / k) ≤ 2 := by
    rw [div_le_iff₀ hkp]
    have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub h2k]
      push_cast
      ring
    rw [hcast]
    linarith
  have hpow : noncommutingPauliLocalModularConstant β K k ^ (((2 * k - 1 : ℕ) : ℝ) / k) ≤
      noncommutingPauliLocalModularConstant β K k ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hM hfrac
  rw [heq]
  have hconv : noncommutingPauliLocalModularConstant β K k ^ (2 : ℝ) =
      noncommutingPauliLocalModularConstant β K k ^ 2 := Real.rpow_natCast _ 2
  have hpow2 : noncommutingPauliLocalModularConstant β K k ^ (((2 * k - 1 : ℕ) : ℝ) / k) ≤
      noncommutingPauliLocalModularConstant β K k ^ 2 := by
    rw [← hconv]
    exact hpow
  have hM4 : (noncommutingPauliLocalModularConstant β K k ^ 2) ^ 2 =
      noncommutingPauliLocalModularConstant β K k ^ 4 := by
    rw [← pow_mul]
  exact (pow_le_pow_left₀ (Real.rpow_nonneg hM0 _) hpow2 2).trans_eq hM4

/-- Collective second-source bound at the analytic sufficient coefficient
`2 * (2 * √2 * k * K * M)^4 = 128 * k^4 * K^4 * M^4`, from original local
strength alone, with the original Gibbs state, all axes, and arbitrary complex
input. No pairwise commutation, `‖H‖`, or `H`/proposal commutation premise. -/
theorem physicalPauliSecondSourceGradient_le_of_sharp_local_strength
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
      (secondSourceOperator w J p * Y - Y * secondSourceOperator w J p) ^ 2) ≤
      (128 * (k : ℝ) ^ 4 * K ^ 4 *
        noncommutingPauliLocalModularConstant β K k ^ 4) *
        ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 := by
  have hgen := noncommutingPauliProduct_secondSourceGradient_le w J
    (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef _ hH β) Y K
    (noncommutingPauliSingleSiteModularConstant β K k) hK0
    (one_le_noncommutingPauliSingleSiteModularConstant β K hK0 k hsmall)
    k hk hK
    (norm_sharp_localPauli_le_noncommuting_singleSiteRpow w J hH β K hK0 k hk1 hk hK hsmall)
    (norm_flat_localPauli_le_noncommuting_singleSiteRpow w J hH β K hK0 k hk1 hk hK hsmall)
  refine hgen.trans (mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  exact mul_le_mul_of_nonneg_left
    (noncommutingSingleSiteModular_wordCost_le_two_k β K hK0 k hk1 hsmall) (by positivity)

/-- The collective coefficient equals twice the fourth power of the analytic
sufficient bare rate `2 * √2 * k * K * M`. -/
theorem noncommutingSecondSourceSharpCoefficient_eq (β K : ℝ) (hK0 : 0 ≤ K)
    (k : ℕ) (hsmall : |β| * (k : ℝ) * K < 2) :
    128 * (k : ℝ) ^ 4 * K ^ 4 * noncommutingPauliLocalModularConstant β K k ^ 4 =
      2 * (2 * Real.sqrt 2 * (k : ℝ) * K *
        noncommutingPauliLocalModularConstant β K k) ^ 4 := by
  symm
  have hM : 0 ≤ noncommutingPauliLocalModularConstant β K k :=
    le_trans zero_le_one (one_le_noncommutingPauliLocalModularConstant β K hK0 k hsmall)
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx : (2 * Real.sqrt 2 * (k : ℝ) * K *
      noncommutingPauliLocalModularConstant β K k) ^ 2 =
      8 * (k : ℝ) ^ 2 * K ^ 2 * noncommutingPauliLocalModularConstant β K k ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, hsq2]
    ring
  calc 2 * (2 * Real.sqrt 2 * (k : ℝ) * K *
        noncommutingPauliLocalModularConstant β K k) ^ 4
      = 2 * ((2 * Real.sqrt 2 * (k : ℝ) * K *
            noncommutingPauliLocalModularConstant β K k) ^ 2) ^ 2 := by
          rw [← pow_mul]
    _ = 2 * (8 * (k : ℝ) ^ 2 * K ^ 2 *
          noncommutingPauliLocalModularConstant β K k ^ 2) ^ 2 := by rw [hx]
    _ = 128 * (k : ℝ) ^ 4 * K ^ 4 *
          noncommutingPauliLocalModularConstant β K k ^ 4 := by ring


/-- The endpoint restated with the second commutator written out in the
original coordinates, identical to `secondSourceOperator` by `rfl`. -/
theorem physicalPauliSecondSourceGradient_le_of_sharp_local_strength'
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
      ((pauliProductHamiltonian w J *
          (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
            Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) -
        (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
            Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) *
          pauliProductHamiltonian w J) * Y -
        Y * (pauliProductHamiltonian w J *
          (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
            Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) -
        (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
            Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) *
          pauliProductHamiltonian w J)) ^ 2) ≤
      (128 * (k : ℝ) ^ 4 * K ^ 4 *
        noncommutingPauliLocalModularConstant β K k ^ 4) *
        ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 := by
  simp only [← secondSourceOperator_eq w J]
  exact physicalPauliSecondSourceGradient_le_of_sharp_local_strength w J hH β K hK0 k hk1
    hk hK hsmall Y

end QuantumAlgorithmResearch.GibbsParentHamiltonian
