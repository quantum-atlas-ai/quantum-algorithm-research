import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.RealMatrixCoordinates
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingMajorana
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! Quadratic Majorana operators on the same explicit finite spin register.
The real antisymmetric single-particle action is derived from the proved CAR.
No finite-time spin/SO spectral identification is assumed here. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator


def rho {n : ℕ} (K : SingleParticle n) : Register n :=
  (1/4 : ℝ) • ∑ p, ∑ q, K p q • (majorana p * majorana q)


theorem rho_add {n : ℕ} (K L : SingleParticle n) : rho (K+L) = rho K + rho L := by
  simp [rho, Matrix.add_apply, add_smul, Finset.sum_add_distrib, smul_add]

theorem rho_smul {n : ℕ} (c : ℝ) (K : SingleParticle n) : rho (c • K) = c • rho K := by
  simp [rho, Matrix.smul_apply, smul_smul, Finset.smul_sum, mul_comm, mul_assoc]

/-- The column convention: [rho(K), gamma_r] = sum_p K_(p,r) gamma_p. -/
theorem rho_majorana_action {n : ℕ} (K : SingleParticle n) (hK : IsSkew K)
    (r : MajoranaIndex n) :
    rho K * majorana r - majorana r * rho K = ∑ p, K p r • majorana p := by
  have hd : rho K * majorana r - majorana r * rho K =
      (1/4 : ℝ) • ∑ p, ∑ q, K p q •
        ((majorana p * majorana q) * majorana r - majorana r * (majorana p * majorana q)) := by
    simp only [rho, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul,
      Matrix.mul_smul, smul_sub, Finset.sum_sub_distrib]
  have hf : (∑ p, ∑ q, K p q • (if q = r then (2 : ℝ) • majorana p else 0)) =
      (2 : ℝ) • ∑ p, K p r • majorana p := by
    simp [smul_ite, smul_smul, Finset.smul_sum, mul_comm]
  have hs : (∑ p, ∑ q, K p q • (if p = r then (2 : ℝ) • majorana q else 0)) =
      (2 : ℝ) • ∑ q, K r q • majorana q := by
    simp [smul_ite, smul_smul, Finset.smul_sum, mul_comm]
  have hneg : (∑ q, K r q • majorana q) = -(∑ q, K q r • majorana q) := by
    simp_rw [hK r, neg_smul]
    simp only [Finset.sum_neg_distrib]
  rw [hd]
  simp_rw [majorana_pair_action, smul_sub]
  simp only [Finset.sum_sub_distrib]
  rw [hf, hs, hneg]
  module

#print axioms rho_add
#print axioms rho_smul
#print axioms rho_majorana_action

/-- Quadratic operators represent the real skew-matrix Lie bracket.
The statement is slightly stronger: only the acting matrix K must be skew. -/
theorem rho_commutator {n : ℕ} (K L : SingleParticle n) (hK : IsSkew K) :
    rho K * rho L - rho L * rho K = rho (K * L - L * K) := by
  have hact (p q : MajoranaIndex n) :
      rho K * (majorana p * majorana q) - (majorana p * majorana q) * rho K =
        (∑ a, K a p • majorana a) * majorana q +
        majorana p * (∑ a, K a q • majorana a) := by
    rw [← rho_majorana_action K hK p, ← rho_majorana_action K hK q]
    noncomm_ring
  have perm (f : MajoranaIndex n → MajoranaIndex n → MajoranaIndex n → Register n) :
      (∑ p, ∑ q, ∑ a, f p q a) = ∑ a, ∑ q, ∑ p, f p q a := by
    calc
      _ = ∑ p, ∑ a, ∑ q, f p q a := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.sum_comm]
      _ = ∑ a, ∑ p, ∑ q, f p q a := by rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
  have hf : (∑ p, ∑ q, L p q • ((∑ a, K a p • majorana a) * majorana q)) =
      ∑ a, ∑ q, (K * L) a q • (majorana a * majorana q) := by
    simp only [Finset.sum_mul, Matrix.smul_mul, Finset.smul_sum, smul_smul]
    rw [perm]
    simp only [Matrix.mul_apply, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro p _
    rw [mul_comm (L p q) (K a p)]
  have hs : (∑ p, ∑ q, L p q • (majorana p * (∑ a, K a q • majorana a))) =
      -(∑ p, ∑ a, (L * K) p a • (majorana p * majorana a)) := by
    simp only [Finset.mul_sum, Matrix.mul_smul, Finset.smul_sum, smul_smul]
    calc
      _ = ∑ p, ∑ a, ∑ q, (L p q * K a q) • (majorana p * majorana a) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.sum_comm]
      _ = _ := by
        simp only [Matrix.mul_apply, Finset.sum_smul, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro q _
        rw [hK a q, mul_neg, neg_smul]
  have hd : rho K * rho L - rho L * rho K =
      (1/4 : ℝ) • ∑ p, ∑ q, L p q •
        (rho K * (majorana p * majorana q) - (majorana p * majorana q) * rho K) := by
    change rho K * ((1/4 : ℝ) • ∑ p, ∑ q, L p q • (majorana p * majorana q)) -
      ((1/4 : ℝ) • ∑ p, ∑ q, L p q • (majorana p * majorana q)) * rho K = _
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      smul_sub, Finset.sum_sub_distrib]
  rw [hd]
  simp_rw [hact, smul_add]
  simp only [Finset.sum_add_distrib]
  rw [hf, hs]
  simp only [rho, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
  rw [sub_eq_add_neg]

#print axioms rho_commutator


theorem rho_sum {n : ℕ} {I : Type*} (s : Finset I) (K : I → SingleParticle n) :
    rho (∑ i ∈ s, K i) = ∑ i ∈ s, rho (K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rho]
  | @insert a s ha ih => simp only [Finset.sum_insert ha, rho_add, ih]

/-- A real skew plane generator with the physical coefficient -2 at (p,q). -/
def plane {n : ℕ} (p q : MajoranaIndex n) : SingleParticle n :=
  fun i j => (if i = p ∧ j = q then -2 else 0) +
    (if i = q ∧ j = p then 2 else 0)

theorem plane_skew {n : ℕ} (p q : MajoranaIndex n) : IsSkew (plane p q) := by
  intro i j
  simp only [plane, and_comm]
  split_ifs <;> norm_num

theorem rho_plane {n : ℕ} (p q : MajoranaIndex n) (hpq : p ≠ q) :
    rho (plane p q) = -(majorana p * majorana q) := by
  simp [rho, plane, add_smul, ite_and, Finset.sum_add_distrib]
  rw [majorana_anticommute q p hpq.symm]
  module

/-- Both single-particle matrices are indexed by the actual site/parity labels. -/
def fieldMatrix (n : ℕ) : SingleParticle n :=
  ∑ j : Fin n, plane (j, false) (j, true)

def bondMatrix (n : ℕ) : SingleParticle n :=
  ∑ e : Fin (n-1), plane (edgeLeft e, true) (edgeRight e, false)

theorem fieldMatrix_skew (n : ℕ) : IsSkew (fieldMatrix n) := by
  intro p q
  simp only [fieldMatrix, Matrix.sum_apply]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact plane_skew (j, false) (j, true) p q

theorem bondMatrix_skew (n : ℕ) : IsSkew (bondMatrix n) := by
  intro p q
  simp only [bondMatrix, Matrix.sum_apply]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  exact plane_skew (edgeLeft e, true) (edgeRight e, false) p q

theorem rho_fieldMatrix (n : ℕ) :
    rho (fieldMatrix n) = ∑ j : Fin n, slot j (Complex.I • X) := by
  rw [fieldMatrix, rho_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [rho_plane (j, false) (j, true) (by simp)]
  exact jwZ_jwY_is_iX j

theorem rho_bondMatrix (n : ℕ) :
    rho (bondMatrix n) = ∑ e : Fin (n-1),
      Complex.I • (slot (edgeLeft e) Z * slot (edgeRight e) Z) := by
  rw [bondMatrix, rho_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [rho_plane (edgeLeft e, true) (edgeRight e, false) (by simp)]
  exact jwY_bond_identity_scalar (edgeLeft e) (edgeRight e) rfl

/-- The actual fields-first/bonds-second Hamiltonian is rho(K_A + K_B). -/
theorem rho_ising_hamiltonian (n : ℕ) :
    rho (fieldMatrix n + bondMatrix n) = (isingGenerators n).sum := by
  rw [rho_add, rho_fieldMatrix, rho_bondMatrix]
  simp [isingGenerators, List.sum_ofFn]

/-- This physical pair consumes the general Lie bridge without assuming it. -/
theorem ising_quadratic_commutator (n : ℕ) :
    rho (fieldMatrix n) * rho (bondMatrix n) -
      rho (bondMatrix n) * rho (fieldMatrix n) =
      rho (fieldMatrix n * bondMatrix n - bondMatrix n * fieldMatrix n) :=
  rho_commutator (fieldMatrix n) (bondMatrix n) (fieldMatrix_skew n)

#print axioms rho_sum
#print axioms plane_skew
#print axioms rho_plane
#print axioms fieldMatrix_skew
#print axioms bondMatrix_skew
#print axioms rho_fieldMatrix
#print axioms rho_bondMatrix
#print axioms rho_ising_hamiltonian
#print axioms ising_quadratic_commutator


/-- Skew real matrices lift to anti-Hermitian matrices in the actual spin space. -/
theorem rho_antiHermitian {n : ℕ} (K : SingleParticle n) (hK : IsSkew K) :
    (rho K)ᴴ = -(rho K) := by
  have hsum : (∑ p, ∑ q, K p q • (majorana q * majorana p)) =
      -(∑ p, ∑ q, K p q • (majorana p * majorana q)) := by
    calc
      _ = ∑ p, ∑ q, K q p • (majorana p * majorana q) := by rw [Finset.sum_comm]
      _ = _ := by
        simp only [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro q _
        rw [hK q p, neg_smul]
  simp only [rho, Matrix.conjTranspose_smul, star_trivial,
    Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, majorana_hermitian]
  rw [hsum, smul_neg]

/-- The real single-particle input has exactly the original local order. -/
def singleParticleGenerators (n : ℕ) : List (SingleParticle n) :=
  List.ofFn (fun j : Fin n => plane (j, false) (j, true)) ++
  List.ofFn (fun e : Fin (n-1) => plane (edgeLeft e, true) (edgeRight e, false))

theorem singleParticle_generators_skew (n : ℕ) :
    ∀ K ∈ singleParticleGenerators n, IsSkew K := by
  intro K h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    exact plane_skew (j, false) (j, true)
  · obtain ⟨e, rfl⟩ := List.mem_ofFn.mp h
    exact plane_skew (edgeLeft e, true) (edgeRight e, false)

/-- No ordering or exponential positions are changed by the representation. -/
theorem ising_generators_rho (n : ℕ) :
    isingGenerators n = (singleParticleGenerators n).map rho := by
  simp only [isingGenerators, singleParticleGenerators, List.map_append, List.map_ofFn, Function.comp_def]
  congr 1
  · congr 1
    funext j
    rw [rho_plane (j, false) (j, true) (by simp)]
    exact (jwZ_jwY_is_iX j).symm
  · congr 1
    funext e
    rw [rho_plane (edgeLeft e, true) (edgeRight e, false) (by simp)]
    exact (jwY_bond_identity_scalar (edgeLeft e) (edgeRight e) rfl).symm

theorem ising_generators_antiHermitian (n : ℕ) :
    ∀ A ∈ isingGenerators n, Aᴴ = -A := by
  rw [ising_generators_rho]
  intro A hA
  obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hA
  exact rho_antiHermitian K (singleParticle_generators_skew n K hK)

theorem singleParticle_generators_sum (n : ℕ) :
    (singleParticleGenerators n).sum = fieldMatrix n + bondMatrix n := by
  simp [singleParticleGenerators, fieldMatrix, bondMatrix, List.sum_ofFn]

/-- Exact word identity only: this does NOT assert exp(rho K) = rho(exp K). -/
theorem ising_suzuki_word_rho (n k : ℕ) (t : ℝ) (r : ℕ) :
    Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord (isingGenerators n) k t r =
      Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord ((singleParticleGenerators n).map rho) k t r := by
  rw [ising_generators_rho]

#print axioms rho_antiHermitian
#print axioms singleParticle_generators_skew
#print axioms ising_generators_rho
#print axioms ising_generators_antiHermitian
#print axioms singleParticle_generators_sum
#print axioms ising_suzuki_word_rho


/-- Real linear combinations in the explicit Clifford generating subspace. -/
def majoranaCombination {n : ℕ} (v : MajoranaIndex n → ℝ) : Register n :=
  ∑ p, v p • majorana p

/-- Infinitesimal intertwining for arbitrary vectors, ready for a later
finite-time exponential-action proof. No exponential law is assumed. -/
theorem rho_combination_action {n : ℕ} (K : SingleParticle n) (hK : IsSkew K)
    (v : MajoranaIndex n → ℝ) :
    rho K * majoranaCombination v - majoranaCombination v * rho K =
      majoranaCombination (K.mulVec v) := by
  have hd : rho K * majoranaCombination v - majoranaCombination v * rho K =
      ∑ r, v r • (rho K * majorana r - majorana r * rho K) := by
    simp only [majoranaCombination, Finset.mul_sum, Finset.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_sub, Finset.sum_sub_distrib]
  rw [hd]
  simp_rw [rho_majorana_action K hK, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [majoranaCombination, Matrix.mulVec, dotProduct, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_comm (v r) (K p r)]

/-- The ideal spin evolution uses the very same Hamiltonian sum and time.
This is exp(rho(t K)), not the generally false expression rho(exp(t K)). -/
theorem ising_ideal_rho (n : ℕ) (t : ℝ) :
    NormedSpace.exp (t • (isingGenerators n).sum) =
      NormedSpace.exp (rho (t • (fieldMatrix n + bondMatrix n))) := by
  rw [rho_smul, rho_ising_hamiltonian]

#print axioms rho_combination_action
#print axioms ising_ideal_rho

end TrotterConnectedIsingResearch
