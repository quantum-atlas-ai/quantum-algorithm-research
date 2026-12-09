import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliProductPhaseNormalization
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization


/-!
# Local operator-norm commutator bounds for a genuine noncommuting Pauli product Hamiltonian

The Hamiltonian is the original `pauliProductHamiltonian w J` with real
coefficients and no pairwise commutation assumption on the interaction words.
All bounds are in the actual induced L2 operator norm; no Frobenius or
dimension-dependent norm is used, and no total norm of the full Hamiltonian
appears.

Main results:

* `pauliProduct_commute_pauliProduct_of_disjoint_support`: words acting on
  disjoint sets of original sites commute as actual matrices.
* `norm_commutator_pauliProductHamiltonian_pauliProduct_le`: for an arbitrary
  ordered word `L`, `‖H * pauliProduct L - pauliProduct L * H‖ ≤ 2 * K * card`.
  The proof phase-normalizes the word to a site-distinct representative and
  telescopes over its letters, so repeated sites inside the word are never
  counted twice.
* `norm_nested_commutator_pauliProductHamiltonian_localPauliMatrix_le`: for a
  local Pauli `P_p`, the nested commutator
  `H * (H * P - P * H) - (H * P - P * H) * H` has norm at most
  `4 * k * K ^ 2` when every interaction word has support of size at most `k`.
  The factor four is necessary: `H = Z`, `P = X`, `k = K = 1` attains it.

Degenerate cases `n = 0`, `K = 0` and `k = 0` are handled by the types and by
the order inequalities, not by extra side conditions.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {n : ℕ}

private theorem pauliProduct_nil : pauliProduct ([] : List (Fin n × Fin 3)) = 1 := by
  simp [pauliProduct]

private theorem pauliProduct_cons (q : Fin n × Fin 3)
    (L : List (Fin n × Fin 3)) :
    pauliProduct (q :: L) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n q * pauliProduct L := by
  simp [pauliProduct]

private theorem pauliProduct_take (L : List (Fin n × Fin 3)) (i : ℕ) :
    pauliProduct (L.take i) = ((L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).take i).prod := by
  simp [pauliProduct, List.map_take]

private theorem pauliProduct_drop (L : List (Fin n × Fin 3)) (i : ℕ) :
    pauliProduct (L.drop i) = ((L.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).drop i).prod := by
  simp [pauliProduct, List.map_drop]

/-- A local Pauli matrix commutes with every actual Pauli word avoiding its site. -/
theorem localPauliMatrix_commute_pauliProduct_of_not_mem_support
    (p : Fin n × Fin 3) (L : List (Fin n × Fin 3))
    (h : p.1 ∉ pauliProductSupport L) :
    Commute (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) (pauliProduct L) := by
  induction L with
  | nil => simp [pauliProduct_nil]
  | cons q L ih =>
      have hpq : p.1 ≠ q.1 := by
        intro he
        exact h (by simp [pauliProductSupport, he])
      have hL : p.1 ∉ pauliProductSupport L := by
        intro hmem
        refine h ?_
        simp only [pauliProductSupport, List.map_cons, List.toFinset_cons,
          Finset.mem_insert]
        exact Or.inr hmem
      have h1 := localPauliMatrix_commute_of_ne_site p q hpq
      have h2 := ih hL
      rw [pauliProduct_cons]
      show Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n q * pauliProduct L) =
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n q * pauliProduct L) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p
      calc
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n q * pauliProduct L) =
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n q) * pauliProduct L := by
              rw [Matrix.mul_assoc]
        _ = (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n q * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * pauliProduct L := by
              rw [h1.eq]
        _ = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n q * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct L) := by
              rw [Matrix.mul_assoc]
        _ = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n q * (pauliProduct L * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) := by
              rw [h2.eq]
        _ = (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n q * pauliProduct L) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p := by
              rw [Matrix.mul_assoc]

/-- Actual Pauli word matrices on disjoint original site supports commute. -/
theorem pauliProduct_commute_pauliProduct_of_disjoint_support
    (L₁ L₂ : List (Fin n × Fin 3))
    (h : Disjoint (pauliProductSupport L₁) (pauliProductSupport L₂)) :
    Commute (pauliProduct L₁) (pauliProduct L₂) := by
  induction L₁ with
  | nil => simp [pauliProduct_nil]
  | cons p L₁ ih =>
      have hins : pauliProductSupport (p :: L₁) = insert p.1 (pauliProductSupport L₁) := by
        simp [pauliProductSupport]
      rw [hins] at h
      have hdisj : Disjoint (pauliProductSupport L₁) (pauliProductSupport L₂) :=
        h.mono (Finset.subset_insert _ _) (le_refl _)
      have hp : p.1 ∉ pauliProductSupport L₂ := by
        intro hmem
        exact absurd rfl
          (Finset.disjoint_iff_ne.mp h p.1 (Finset.mem_insert_self _ _) p.1 hmem)
      have h1 := localPauliMatrix_commute_pauliProduct_of_not_mem_support p L₂ hp
      have h2 := ih hdisj
      rw [pauliProduct_cons]
      show (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct L₁) * pauliProduct L₂ =
        pauliProduct L₂ * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct L₁)
      calc
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct L₁) * pauliProduct L₂ =
            Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * (pauliProduct L₁ * pauliProduct L₂) := by
              rw [Matrix.mul_assoc]
        _ = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * (pauliProduct L₂ * pauliProduct L₁) := by
              rw [h2.eq]
        _ = (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct L₂) * pauliProduct L₁ := by
              rw [Matrix.mul_assoc]
        _ = (pauliProduct L₂ * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * pauliProduct L₁ := by
              rw [h1.eq]
        _ = pauliProduct L₂ * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct L₁) := by
              rw [Matrix.mul_assoc]

/-- Conjugating the incident part of `H` by a Hermitian involution recovers
twice the commutator of the involution with `H`, exactly. -/
theorem localPauliMatrix_mul_sub_eq_two_smul_mul_incidentHamiltonian {D : ℕ}
    (H P : Operator D) (hPP : P * P = 1) :
    P * H - H * P = (2 : ℂ) • (P * incidentHamiltonian H P) := by
  rw [incidentHamiltonian, Matrix.mul_smul, smul_smul, one_div,
    mul_inv_cancel₀ two_ne_zero, one_smul, Matrix.mul_sub]
  have hkey : P * (P * H * P) = H * P := by
    have hassoc : P * (P * H * P) = (P * P) * H * P := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [hassoc, hPP, one_mul]
  rw [hkey]

/-- Sandwich bound: unit-norm flanks leave the middle commutator cost unchanged. -/
private theorem norm_sandwich_le (A B C : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (b : ℝ)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ b) (hC : ‖C‖ ≤ 1) : ‖A * B * C‖ ≤ b := by
  have hb0 : 0 ≤ b := (norm_nonneg B).trans hB
  calc ‖A * B * C‖ ≤ ‖A‖ * ‖B * C‖ := by
        rw [show A * B * C = A * (B * C) from Matrix.mul_assoc A B C]
        exact norm_mul_le A (B * C)
    _ ≤ ‖A‖ * (‖B‖ * ‖C‖) := mul_le_mul_of_nonneg_left (norm_mul_le B C) (norm_nonneg _)
    _ ≤ b := by
        have hBC : ‖B‖ * ‖C‖ ≤ b * 1 :=
          mul_le_mul hB hC (norm_nonneg C) hb0
        have hABC : ‖A‖ * (‖B‖ * ‖C‖) ≤ 1 * (b * 1) :=
          mul_le_mul hA hBC (mul_nonneg (norm_nonneg B) (norm_nonneg C)) (by norm_num)
        linarith

variable {ι : Type*} [Fintype ι]

/-- The commutator of a single local Pauli matrix with the original Hamiltonian
is bounded by twice the local strength bound, via the exact incident
Hamiltonian identity. -/
private theorem norm_localPauliMatrix_commutator_pauliProductHamiltonian_le
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ) (K : ℝ)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) (r : Fin n × Fin 3) :
    ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n r * pauliProductHamiltonian w J -
      pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n r‖ ≤ 2 * K := by
  have hPP : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n r * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n r = 1 :=
    Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul n r
  have hnormP : ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n r‖ = 1 :=
    opNorm_eq_one_of_hermitian_involution _
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n r) hPP
  have hinc := norm_incidentHamiltonian_pauliProductHamiltonian_le w J K hK r
  have hbound : ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n r *
      incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n r)‖ ≤ K := by
    calc ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n r *
          incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n r)‖ ≤
          ‖Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n r‖ *
            ‖incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n r)‖ :=
            norm_mul_le _ _
      _ ≤ 1 * K := by rw [hnormP]; exact mul_le_mul_of_nonneg_left hinc zero_le_one
      _ = K := by ring
  rw [localPauliMatrix_mul_sub_eq_two_smul_mul_incidentHamiltonian
    (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n r) hPP, norm_smul]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  exact mul_le_mul_of_nonneg_left hbound (by norm_num)

/-- First-order bound for an arbitrary ordered word: the commutator of the
original full Hamiltonian with the actual word matrix is at most
`2 * K * card` in the induced L2 operator norm, with no total norm of `H`. -/
theorem norm_commutator_pauliProductHamiltonian_pauliProduct_le
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ) (K : ℝ)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) (hK0 : 0 ≤ K)
    (L : List (Fin n × Fin 3)) :
    ‖pauliProductHamiltonian w J * pauliProduct L -
      pauliProduct L * pauliProductHamiltonian w J‖ ≤
      2 * K * ((pauliProductSupport L).card : ℝ) := by
  classical
  obtain ⟨z, R, hz, hR, _, hsupp, hprod⟩ := pauliProduct_exists_phase_normalization L
  -- pull out the unit phase
  rw [hprod, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, norm_smul, hz, one_mul]
  -- negate to match the telescoping identity
  have hswap :
      pauliProductHamiltonian w J * pauliProduct R -
        pauliProduct R * pauliProductHamiltonian w J =
      -(pauliProduct R * pauliProductHamiltonian w J -
        pauliProductHamiltonian w J * pauliProduct R) := by rw [neg_sub]
  rw [hswap, norm_neg]
  -- telescope over the site-distinct representative
  have htelescope := list_prod_commutator_eq_sum (R.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))
    (pauliProductHamiltonian w J)
  rw [List.length_map] at htelescope
  have hprodR : pauliProduct R = (R.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).prod := rfl
  rw [hprodR, htelescope]
  have hsum : ∑ i ∈ Finset.range R.length, (2 * K : ℝ) =
      2 * K * ((pauliProductSupport R).card : ℝ) := by
    have hcard : (pauliProductSupport R).card = R.length := by
      unfold pauliProductSupport
      simpa using List.toFinset_card_of_nodup hR
    rw [hcard]
    simp [mul_comm]
  refine le_trans (norm_sum_le _ _)
    (le_trans (Finset.sum_le_sum fun i hi => ?_)
      (le_trans (le_of_eq hsum)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hsupp)
          (by positivity : 0 ≤ 2 * K))))
  have h2 : i < R.length := Finset.mem_range.mp hi
  have h1 := norm_pauliProduct_le_one (R.take i)
  have h3 := norm_pauliProduct_le_one (R.drop (i + 1))
  rw [pauliProduct_take] at h1
  rw [pauliProduct_drop] at h3
  have hlen : (R.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).length = R.length := by simp
  have hidx : (R.map (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))[i]! = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n (R[i]) := by
    rw [getElem!_pos _ i (hlen ▸ h2), List.getElem_map]
  rw [hidx]
  exact norm_sandwich_le _ _ _ (2 * K) h1
    (norm_localPauliMatrix_commutator_pauliProductHamiltonian_le w J K hK _) h3

/-- Nested commutator bound for a local Pauli probe: with every interaction
word supported on at most `k` original sites and every local strength at most
`K`, the second commutator with the original full Hamiltonian is at most
`4 * k * K ^ 2` in the induced L2 operator norm. The proof actually yields the
sharper `2 * k * K ^ 2`. -/
theorem norm_nested_commutator_pauliProductHamiltonian_localPauliMatrix_le
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ) (K : ℝ)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (k : ℕ) (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (p : Fin n × Fin 3) :
    ‖pauliProductHamiltonian w J *
        (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
          Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) -
      (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) *
        pauliProductHamiltonian w J‖ ≤ 4 * (k : ℝ) * K ^ 2 := by
  classical
  have hPP : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p = 1 :=
    Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul n p
  have hs0 : 0 ≤ K := by
    have hs : 0 ≤ pauliProductLocalStrength w J p.1 := by
      unfold pauliProductLocalStrength
      exact Finset.sum_nonneg fun j _ => abs_nonneg (J j)
    exact hs.trans (hK p.1)
  have hc : pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J =
      -((2 : ℂ) • (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p *
        incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))) := by
    rw [← localPauliMatrix_mul_sub_eq_two_smul_mul_incidentHamiltonian _ _ hPP, neg_sub]
  have hinc : incidentHamiltonian (pauliProductHamiltonian w J)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) =
      ∑ j ∈ pauliProductAffectedTerms w p, (J j : ℂ) • pauliProduct (w j) :=
    incidentHamiltonian_pauliProductHamiltonian w J p
  have hPmul : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p *
      (∑ j ∈ pauliProductAffectedTerms w p, (J j : ℂ) • pauliProduct (w j)) =
      ∑ j ∈ pauliProductAffectedTerms w p,
        (J j : ℂ) • (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct (w j)) := by
    rw [Matrix.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Matrix.mul_smul _ _ _
  have hexp : pauliProductHamiltonian w J *
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p *
        incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) -
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p *
          incidentHamiltonian (pauliProductHamiltonian w J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) *
        pauliProductHamiltonian w J =
      ∑ j ∈ pauliProductAffectedTerms w p, (J j : ℂ) •
        (pauliProductHamiltonian w J * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct (w j)) -
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct (w j)) * pauliProductHamiltonian w J) := by
    rw [hinc, hPmul, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
  have hgoal :
      pauliProductHamiltonian w J *
          (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
            Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) -
        (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
            Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) *
          pauliProductHamiltonian w J =
        -((2 : ℂ) • (∑ j ∈ pauliProductAffectedTerms w p, (J j : ℂ) •
          (pauliProductHamiltonian w J * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct (w j)) -
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct (w j)) *
              pauliProductHamiltonian w J))) := by
    rw [hc, ← neg_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, ← hexp,
      neg_smul]
  have hsumbound : ∑ j ∈ pauliProductAffectedTerms w p, |J j| ≤ K :=
    (pauliProductAffectedTerms_strength_le w J p).trans (hK p.1)
  have hb : ‖∑ j ∈ pauliProductAffectedTerms w p, (J j : ℂ) •
        (pauliProductHamiltonian w J * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct (w j)) -
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct (w j)) *
            pauliProductHamiltonian w J)‖ ≤
      (2 * K * (k : ℝ)) * ∑ j ∈ pauliProductAffectedTerms w p, |J j| := by
    calc ‖∑ j ∈ pauliProductAffectedTerms w p, (J j : ℂ) •
          (pauliProductHamiltonian w J * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct (w j)) -
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct (w j)) *
              pauliProductHamiltonian w J)‖ ≤
          ∑ j ∈ pauliProductAffectedTerms w p, ‖(J j : ℂ) •
            (pauliProductHamiltonian w J * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct (w j)) -
              (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct (w j)) *
                pauliProductHamiltonian w J)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ j ∈ pauliProductAffectedTerms w p, |J j| * (2 * K * (k : ℝ)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have haff : pauliProductAffected p (w j) := by
              simpa [pauliProductAffectedTerms] using hj
            have hsite : p.1 ∈ pauliProductSupport (w j) :=
              pauliProductAffected_support p (w j) haff
            obtain ⟨z, R, hz, _, _, hsupp, hpr⟩ :=
              pauliProduct_exists_phase_normalization (p :: w j)
            have hinner :
                pauliProductHamiltonian w J * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct (w j)) -
                  (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct (w j)) *
                    pauliProductHamiltonian w J =
                  z • (pauliProductHamiltonian w J * pauliProduct R -
                    pauliProduct R * pauliProductHamiltonian w J) := by
              rw [(pauliProduct_cons p (w j)).symm, hpr, Matrix.mul_smul,
                Matrix.smul_mul, ← smul_sub]
            have hcardR : (pauliProductSupport R).card ≤ k := by
              have hins : pauliProductSupport (p :: w j) =
                  insert p.1 (pauliProductSupport (w j)) := by
                simp [pauliProductSupport]
              calc (pauliProductSupport R).card ≤
                    (pauliProductSupport (p :: w j)).card := Finset.card_le_card hsupp
                _ = (pauliProductSupport (w j)).card := by
                    rw [hins, Finset.card_insert_of_mem hsite]
                _ ≤ k := hk j
            rw [hinner, norm_smul, norm_smul, hz, one_mul, Complex.norm_real,
              Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (J j))
            refine (norm_commutator_pauliProductHamiltonian_pauliProduct_le w J K hK
              hs0 R).trans ?_
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcardR)
              (by positivity : 0 ≤ 2 * K)
      _ = (2 * K * (k : ℝ)) * ∑ j ∈ pauliProductAffectedTerms w p, |J j| := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
  have h2c : ‖(-2 : ℂ)‖ = 2 := by simp
  rw [hgoal, ← neg_smul, norm_smul, h2c]
  calc (2 : ℝ) * ‖∑ j ∈ pauliProductAffectedTerms w p, (J j : ℂ) •
        (pauliProductHamiltonian w J * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct (w j)) -
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProduct (w j)) *
            pauliProductHamiltonian w J)‖ ≤
        (2 : ℝ) * ((2 * K * (k : ℝ)) *
          ∑ j ∈ pauliProductAffectedTerms w p, |J j|) :=
        mul_le_mul_of_nonneg_left hb (by norm_num)
    _ ≤ (2 : ℝ) * ((2 * K * (k : ℝ)) * K) := by
        have hpos : (0 : ℝ) ≤ 2 * K * (k : ℝ) :=
          mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs0)
            (Nat.cast_nonneg k)
        have hpos2 : (0 : ℝ) ≤ (2 : ℝ) := by norm_num
        exact mul_le_mul_of_nonneg_left (a := (2 : ℝ))
          (mul_le_mul_of_nonneg_left (a := 2 * K * (k : ℝ)) hsumbound hpos) hpos2
    _ ≤ 4 * (k : ℝ) * K ^ 2 := by
        rw [pow_two]
        exact le_of_eq (by ring)

end QuantumAlgorithmResearch.GibbsParentHamiltonian
