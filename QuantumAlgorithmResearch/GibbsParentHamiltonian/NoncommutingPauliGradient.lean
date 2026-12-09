import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliProductSupportIncidence
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates


/-!
# A genuinely noncommuting all-axis interaction-gradient estimate

For an actual interaction Hamiltonian `H = pauliProductHamiltonian w J` with no
pairwise-commutation or `H`/proposal-conjugate commutation assumption, the
double commutator `([P_p, H]) Y - Y ([P_p, H])` of every original local Pauli
axis is controlled by the single-axis gradients. On affected interaction terms
the exact relation `[P, W] = 2 • (P * W)` holds with `P * W` again a Pauli
word on the very same site support, so the unit-phase normalization word bound
applies; unaffected terms cancel exactly. Weighted Cauchy together with the
support reversal and the actual affected-axis count supplies the two `k`
factors; the constant involves neither the site number `n` nor `‖H‖`.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {n : ℕ}

/-! ## Exact single-word commutator identities -/

/-- An unaffected word commutes exactly with the local Pauli axis. -/
theorem localPauliMatrix_commute_pauliProduct_of_not_affected (p : Fin n × Fin 3)
    (L : List (Fin n × Fin 3)) (h : ¬ pauliProductAffected p L) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct L = pauliProduct L * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p := by
  have hc := localPauliMatrix_conjugate_pauliProduct p L
  rw [if_neg h] at hc
  calc Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct L
      = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct L * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p *
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p := by
        rw [Matrix.mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul n p, Matrix.mul_one]
    _ = pauliProduct L * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p := by rw [hc]

/-- On an affected word, the commutator is exactly twice the prefixed word. -/
theorem localPauliMatrix_commutator_pauliProduct_of_affected (p : Fin n × Fin 3)
    (L : List (Fin n × Fin 3)) (h : pauliProductAffected p L) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct L - pauliProduct L * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p =
      (2 : ℂ) • (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct L) := by
  have hc := localPauliMatrix_conjugate_pauliProduct p L
  rw [if_pos h] at hc
  have hanti : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct L =
      -(pauliProduct L * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) := by
    calc Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct L
        = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct L * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p *
            Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p := by
          rw [Matrix.mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul n p, Matrix.mul_one]
      _ = -(pauliProduct L * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) := by rw [hc, neg_mul]
  rw [hanti]
  module

/-- The prefixed list product is the left-multiplied word, by definition. -/
theorem pauliProduct_cons (p : Fin n × Fin 3) (L : List (Fin n × Fin 3)) :
    pauliProduct (p :: L) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct L := rfl

/-- Prefixed words have the same site support whenever the site already occurs. -/
theorem pauliProductSupport_cons_of_mem (p : Fin n × Fin 3)
    (L : List (Fin n × Fin 3)) (h : p.1 ∈ pauliProductSupport L) :
    pauliProductSupport (p :: L) = pauliProductSupport L := by
  simp only [pauliProductSupport, List.map_cons, List.toFinset_cons]
  exact Finset.insert_eq_self.mpr h

/-! ## Exact interaction commutator identities, no commutation assumption -/

/-- For any involutory left factor, the plain commutator is twice the product
with the incident Hamiltonian. -/
theorem commutator_eq_two_smul_mul_incidentHamiltonian {D : ℕ} (P H : Operator D)
    (hPP : P * P = 1) :
    P * H - H * P = (2 : ℂ) • (P * incidentHamiltonian H P) := by
  have h1 : (2 : ℂ) • (P * ((1 / 2 : ℂ) • (H - P * H * P)))
      = P * (H - P * H * P) := by
    rw [Matrix.mul_smul, smul_smul,
      show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_smul]
  have hleft : P * (P * H * P) = H * P := by
    calc P * (P * H * P) = P * (P * H) * P := (Matrix.mul_assoc P (P * H) P).symm
      _ = P * P * (H * P) := by
          rw [← Matrix.mul_assoc P P H, Matrix.mul_assoc (P * P) H P]
      _ = H * P := by rw [hPP, Matrix.one_mul]
  unfold incidentHamiltonian
  rw [h1, Matrix.mul_sub, hleft]

/-- The actual all-axis interaction commutator is the affected-term sum of
prefixed words with doubled real coefficients; unaffected terms vanish. -/
theorem localPauliMatrix_commutator_pauliProductHamiltonian
    {ι : Type*} [Fintype ι] (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (p : Fin n × Fin 3) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
        pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p =
      ∑ j ∈ pauliProductAffectedTerms w p,
        ((2 * J j : ℝ) : ℂ) • pauliProduct (p :: w j) := by
  classical
  simp only [pauliProductHamiltonian, Finset.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
    Matrix.mul_smul, ← Finset.sum_sub_distrib, ← smul_sub, pauliProductAffectedTerms,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : pauliProductAffected p (w j)
  · rw [if_pos hj, localPauliMatrix_commutator_pauliProduct_of_affected p (w j) hj,
      pauliProduct_cons, smul_smul]
    congr 1
    push_cast
    ring
  · rw [if_neg hj, sub_eq_zero.mpr
      (localPauliMatrix_commute_pauliProduct_of_not_affected p (w j) hj), smul_zero]

/-- Exact double-commutator decomposition into affected single-word gradients. -/
theorem doubleCommutator_pauliProductHamiltonian_eq
    {ι : Type*} [Fintype ι] (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (p : Fin n × Fin 3) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
        pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
      Y * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
        pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) =
      ∑ j ∈ pauliProductAffectedTerms w p,
        ((2 * J j : ℝ) : ℂ) • (pauliProduct (p :: w j) * Y - Y * pauliProduct (p :: w j)) := by
  rw [localPauliMatrix_commutator_pauliProductHamiltonian w J p]
  simp only [Finset.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    ← smul_sub, ← Finset.sum_sub_distrib]

/-! ## Weighted Cauchy step for the double commutator -/

/-- Weighted Cauchy for the actual double commutator, with the incident local
strength as the only coefficient cost. -/
theorem kmsNorm_doubleCommutator_pauliProduct_sq_le
    {ι : Type*} [Fintype ι] (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (ρ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (K : ℝ)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) (p : Fin n × Fin 3) :
    kmsNorm ρ ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
        pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
      Y * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
        pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2 ≤
      2 * K * ∑ j ∈ pauliProductAffectedTerms w p,
        2 * |J j| * kmsNorm ρ
          (pauliProduct (p :: w j) * Y - Y * pauliProduct (p :: w j)) ^ 2 := by
  classical
  let S := pauliProductAffectedTerms w p
  let d (j : ι) := kmsNorm ρ (pauliProduct (p :: w j) * Y - Y * pauliProduct (p :: w j))
  have hd (j : ι) : 0 ≤ d j := Real.sqrt_nonneg _
  have hnorm : kmsNorm ρ
      ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
        pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
      Y * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
        pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ≤
      ∑ j ∈ S, 2 * |J j| * d j := by
    rw [doubleCommutator_pauliProductHamiltonian_eq w J p Y]
    refine (kmsNorm_sum_le_source ρ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [kmsNorm_smul_source]
    dsimp only [d]
    rw [show ‖((2 * J j : ℝ) : ℂ)‖ = 2 * |J j| from by
      norm_num [Complex.norm_real]]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (r := fun j => 2 * |J j| * d j) (f := fun j => 2 * |J j|)
    (g := fun j => 2 * |J j| * d j ^ 2)
    (fun j _ => mul_nonneg (by norm_num) (abs_nonneg _))
    (fun j _ => mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (sq_nonneg _))
    (fun j _ => le_of_eq (by ring))
  have hkS : (∑ j ∈ S, 2 * |J j|) ≤ 2 * K := by
    have hsplit : (∑ j ∈ S, 2 * |J j|) = 2 * ∑ j ∈ S, |J j| := by
      rw [Finset.mul_sum]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left
      ((pauliProductAffectedTerms_strength_le w J p).trans (hK p.1)) (by norm_num)
  have hs : 0 ≤ ∑ j ∈ S, 2 * |J j| * d j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (hd j)
  have hv : 0 ≤ ∑ j ∈ S, 2 * |J j| * d j ^ 2 :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (sq_nonneg _)
  have hz0 : 0 ≤ kmsNorm ρ
      ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
        pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
      Y * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
        pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :=
    Real.sqrt_nonneg _
  have hprod := mul_nonneg (sub_nonneg.mpr hnorm) (add_nonneg hs hz0)
  have hsquare : kmsNorm ρ
      ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
        pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
      Y * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
        pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2 ≤
        (∑ j ∈ S, 2 * |J j| * d j) ^ 2 := by
    nlinarith only [hprod]
  refine hsquare.trans ?_
  calc
    _ ≤ (∑ j ∈ S, 2 * |J j|) * ∑ j ∈ S, 2 * |J j| * d j ^ 2 := hcs
    _ ≤ 2 * K * ∑ j ∈ S, 2 * |J j| * d j ^ 2 :=
        mul_le_mul_of_nonneg_right hkS hv

/-! ## The main noncommuting all-axis estimate -/

/-- The genuinely noncommuting all-axis interaction-gradient estimate for an
actual product Hamiltonian. No pairwise-commutation or `H`/conjugate
commutation premise occurs; the constant depends on neither `n` nor `‖H‖`. -/
theorem noncommutingPauliProduct_doubleCommutatorGradient_le
    {ι : Type*} [Fintype ι] (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    {ρ : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hρ : ρ.PosDef)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (K M : ℝ) (hK0 : 0 ≤ K) (hM : 1 ≤ M)
    (k : ℕ) (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsharp : ∀ p : Fin n × Fin 3, ‖sharp ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M)
    (hflat : ∀ p : Fin n × Fin 3, ‖flat ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M) :
    (∑ p : Fin n × Fin 3,
      kmsNorm ρ ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
        pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
        Y * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
          pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      (8 * (k : ℝ) ^ 2 * K ^ 2 * (M ^ (k - 1)) ^ 2) *
        ∑ p : Fin n × Fin 3, kmsNorm ρ
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 := by
  classical
  set B : ℝ := (k : ℝ) * (M ^ (k - 1)) ^ 2 with hBdef
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hword : ∀ (p : Fin n × Fin 3) (j : ι),
      j ∈ pauliProductAffectedTerms w p →
      kmsNorm ρ (pauliProduct (p :: w j) * Y - Y * pauliProduct (p :: w j)) ^ 2 ≤
        B * ∑ i ∈ pauliProductSupport (w j), pauliSiteGradient ρ Y i := by
    intro p j hj
    have haff : pauliProductAffected p (w j) := by
      simpa only [pauliProductAffectedTerms, Finset.mem_filter, Finset.mem_univ, true_and]
        using hj
    have hsite : p.1 ∈ pauliProductSupport (w j) := pauliProductAffected_support p (w j) haff
    have hcard : (pauliProductSupport (p :: w j)).card ≤ k := by
      rw [pauliProductSupport_cons_of_mem p (w j) hsite]
      exact hk j
    have h := kmsNorm_pauliProduct_commutator_sq_le_support_of_card hρ (p :: w j) Y M hM k
      hcard hsharp hflat
    rwa [pauliProductSupport_cons_of_mem p (w j) hsite] at h
  have hstart : (∑ p : Fin n × Fin 3,
      kmsNorm ρ ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
        pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
        Y * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
          pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      2 * K * ∑ p : Fin n × Fin 3, ∑ j ∈ pauliProductAffectedTerms w p,
        2 * |J j| * (B * ∑ i ∈ pauliProductSupport (w j), pauliSiteGradient ρ Y i) := by
    calc
      _ ≤ ∑ p : Fin n × Fin 3, 2 * K * ∑ j ∈ pauliProductAffectedTerms w p,
          2 * |J j| * kmsNorm ρ
            (pauliProduct (p :: w j) * Y - Y * pauliProduct (p :: w j)) ^ 2 :=
        Finset.sum_le_sum fun p _ =>
          kmsNorm_doubleCommutator_pauliProduct_sq_le w J ρ Y K hK p
      _ ≤ 2 * K * ∑ p : Fin n × Fin 3, ∑ j ∈ pauliProductAffectedTerms w p,
          2 * |J j| * (B * ∑ i ∈ pauliProductSupport (w j), pauliSiteGradient ρ Y i) := by
        rw [← Finset.mul_sum ((Finset.univ : Finset (Fin n × Fin 3)))
          (fun p : Fin n × Fin 3 => ∑ j ∈ pauliProductAffectedTerms w p,
            2 * |J j| * kmsNorm ρ
              (pauliProduct (p :: w j) * Y - Y * pauliProduct (p :: w j)) ^ 2)
          (2 * K)]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun p _ =>
            Finset.sum_le_sum fun j (hj : j ∈ pauliProductAffectedTerms w p) =>
              mul_le_mul_of_nonneg_left (hword p j hj)
                (mul_nonneg (by norm_num) (abs_nonneg (J j))))
          (mul_nonneg (by norm_num) hK0)
  have hpull : (∑ p : Fin n × Fin 3, ∑ j ∈ pauliProductAffectedTerms w p,
        2 * |J j| * (B * ∑ i ∈ pauliProductSupport (w j), pauliSiteGradient ρ Y i)) =
      B * ∑ p : Fin n × Fin 3, ∑ j ∈ pauliProductAffectedTerms w p,
        2 * |J j| * ∑ i ∈ pauliProductSupport (w j), pauliSiteGradient ρ Y i := by
    rw [show B * ∑ p : Fin n × Fin 3, ∑ j ∈ pauliProductAffectedTerms w p,
        2 * |J j| * ∑ i ∈ pauliProductSupport (w j), pauliSiteGradient ρ Y i =
      ∑ p : Fin n × Fin 3, B * ∑ j ∈ pauliProductAffectedTerms w p,
        2 * |J j| * ∑ i ∈ pauliProductSupport (w j), pauliSiteGradient ρ Y i from
      Finset.mul_sum _ _ B]
    exact Fintype.sum_congr _ _ fun p =>
      (Finset.sum_congr rfl fun j _ => by ring).trans
        ((Finset.mul_sum (pauliProductAffectedTerms w p)
          (fun j : ι => 2 * |J j| *
            ∑ i ∈ pauliProductSupport (w j), pauliSiteGradient ρ Y i) B).symm)
  have hrev : (∑ p : Fin n × Fin 3, ∑ j ∈ pauliProductAffectedTerms w p,
        2 * |J j| * ∑ i ∈ pauliProductSupport (w j), pauliSiteGradient ρ Y i) ≤
      2 * (k : ℝ) * ∑ j, 2 * |J j| *
        ∑ i ∈ pauliProductSupport (w j), pauliSiteGradient ρ Y i :=
    sum_pauliProductAffectedTerms_weights_le_support_card w _
      (fun j => mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
        (Finset.sum_nonneg fun i _ => pauliSiteGradient_nonneg ρ Y i))
      k hk
  have hstrength : (∑ j, 2 * |J j| *
        ∑ i ∈ pauliProductSupport (w j), pauliSiteGradient ρ Y i) ≤
      2 * (K * ∑ i, pauliSiteGradient ρ Y i) := by
    have hsplit : (∑ j, 2 * |J j| *
        ∑ i ∈ pauliProductSupport (w j), pauliSiteGradient ρ Y i) =
        2 * ∑ j, |J j| * ∑ i ∈ pauliProductSupport (w j), pauliSiteGradient ρ Y i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [sum_pauliProductSupport_weights, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hK i) (pauliSiteGradient_nonneg ρ Y i)
  calc
    _ ≤ 2 * K * ∑ p : Fin n × Fin 3, ∑ j ∈ pauliProductAffectedTerms w p,
        2 * |J j| * (B * ∑ i ∈ pauliProductSupport (w j), pauliSiteGradient ρ Y i) :=
      hstart
    _ = 2 * K * (B * ∑ p : Fin n × Fin 3, ∑ j ∈ pauliProductAffectedTerms w p,
        2 * |J j| * ∑ i ∈ pauliProductSupport (w j), pauliSiteGradient ρ Y i) := by
      rw [hpull]
    _ ≤ 2 * K * (B * (2 * (k : ℝ) * ∑ j, 2 * |J j| *
        ∑ i ∈ pauliProductSupport (w j), pauliSiteGradient ρ Y i)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hrev hB) (mul_nonneg (by norm_num) hK0)
    _ ≤ 2 * K * (B * (2 * (k : ℝ) * (2 * (K * ∑ i, pauliSiteGradient ρ Y i)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hstrength
            (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) hB)
        (mul_nonneg (by norm_num) hK0)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [pauliSiteGradient]
      rw [hBdef]
      ring

/-- A physical Gibbs specialization with explicit local modular multiplier
premises. For a genuinely noncommuting interaction Hamiltonian these sharp and
flat bounds are additional hypotheses; their automatic locality is not claimed
here. -/
theorem physicalGibbs_noncommutingDoubleCommutatorGradient_le
    {ι : Type*} [Fintype ι] (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian) (β K M : ℝ) (hK0 : 0 ≤ K)
    (hM : 1 ≤ M)
    (k : ℕ) (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsharp : ∀ p : Fin n × Fin 3,
      ‖sharp (hermGibbs (pauliProductHamiltonian w J) hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M)
    (hflat : ∀ p : Fin n × Fin 3,
      ‖flat (hermGibbs (pauliProductHamiltonian w J) hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (∑ p : Fin n × Fin 3,
      kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
        ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
          pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
          Y * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J -
            pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      (8 * (k : ℝ) ^ 2 * K ^ 2 * (M ^ (k - 1)) ^ 2) *
        ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 :=
  noncommutingPauliProduct_doubleCommutatorGradient_le w J
    (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef _ hH β) Y K M hK0 hM k hk hK hsharp hflat

end QuantumAlgorithmResearch.GibbsParentHamiltonian
