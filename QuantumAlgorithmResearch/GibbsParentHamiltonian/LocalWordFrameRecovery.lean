module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.WordCommutatorBounds
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.KmsFamilyHilbert

@[expose] public section

/-! # A finite local certificate for a complete weighted gradient
A row is reconstructed from words in actual filtered operators. The incidence
count limits how many output neighborhoods reuse one source. An optional
operator residual is charged by its own commutator in the same Gibbs metric.
No comparison of global density condition numbers appears. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ} {P O A : Type*} [Fintype P] [Fintype O] [Fintype A] [DecidableEq P]

noncomputable def recoveryWordValue (Q : P → Operator D) (v : List P) : Operator D :=
  (v.map Q).prod

noncomputable def recoveryWordRow (Q : P → Operator D)
    (v : A → List P) (c : A → ℂ) : Operator D :=
  ∑ a, c a • recoveryWordValue Q (v a)

omit [Fintype P] [DecidableEq P] in
private theorem recovery_local_member {g : P → ℝ} (patch : Finset P)
    {p : P} (hp : p∈patch) : g p ≤ Real.sqrt (∑ j ∈ patch, g j ^ 2) := by
  have h := Finset.single_le_sum (f:=fun j => g j^2) (fun j _ => sq_nonneg (g j)) hp
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt h))

omit [Fintype P] [Fintype O] [DecidableEq P] in
private theorem recovery_single_word {ρ : Operator D} (hρ : ρ.PosDef) (Q : P → Operator D)
    (Y : Operator D) (v : List P) (patch : Finset P) (hpatch : ∀ p∈v, p∈patch)
    {L : ℕ} (hL : v.length≤L) {M : ℝ} (hM : 0≤M)
    (hm : ∀ j < v.length, ‖sharp ρ ((v.map Q).take j).prod‖ *
      ‖flat ρ ((v.map Q).drop (j+1)).prod‖ ≤ M) :
    kmsNorm ρ (recoveryWordValue Q v*Y-Y*recoveryWordValue Q v) ≤
      M*(L:ℝ)*Real.sqrt (∑ p ∈ patch, kmsNorm ρ (Q p*Y-Y*Q p)^2) := by
  let g := fun p => kmsNorm ρ (Q p*Y-Y*Q p)
  let S := Real.sqrt (∑ p ∈ patch, g p^2)
  have hS : 0≤S := Real.sqrt_nonneg _
  apply (kmsNorm_list_prod_commutator_le hρ (v.map Q) Y).trans
  rw [List.length_map]
  calc
    _ ≤ ∑ _j ∈ Finset.range v.length, M*S := by
      apply Finset.sum_le_sum; intro j hj
      have hj' := Finset.mem_range.mp hj
      have hmap : j < (v.map Q).length := by simpa using hj'
      rw [getElem!_pos _ j hmap,List.getElem_map]
      exact mul_le_mul (hm j hj') (recovery_local_member (g:=g) patch (hpatch _ (List.getElem_mem hj')))
        (Real.sqrt_nonneg _) hM
    _ = (v.length:ℝ)*(M*S) := by simp
    _ ≤ _ := by
      change _ ≤ M*L*S
      calc
        _ ≤ (L:ℝ)*(M*S) := mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (mul_nonneg hM hS)
        _ = _ := by ring

omit [Fintype P] [Fintype O] [DecidableEq P] in
/-- A single concrete polynomial in the generators, with total coefficient
mass B, length L and weighted prefix/suffix cost M. -/
theorem recoveryWordRow_local {ρ : Operator D} (hρ : ρ.PosDef) (Q : P → Operator D)
    (Y : Operator D) (v : A → List P) (c : A → ℂ) (patch : Finset P)
    (hpatch : ∀ a p, p ∈ v a → p∈patch) {B : ℝ} (hc : ∑ a, ‖c a‖≤B)
    {L : ℕ} (hl : ∀ a, (v a).length≤L) {M : ℝ} (hM : 0≤M)
    (hm : ∀ a j, j < (v a).length → ‖sharp ρ (((v a).map Q).take j).prod‖ *
      ‖flat ρ (((v a).map Q).drop (j+1)).prod‖ ≤ M) :
    kmsNorm ρ (recoveryWordRow Q v c*Y-Y*recoveryWordRow Q v c) ≤
      (B*M*L)*Real.sqrt (∑ p ∈ patch, kmsNorm ρ (Q p*Y-Y*Q p)^2) := by
  unfold recoveryWordRow
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply (kmsNorm_sum_le_source ρ _ _).trans
  let S := Real.sqrt (∑ p ∈ patch, kmsNorm ρ (Q p*Y-Y*Q p)^2)
  calc
    _ ≤ ∑ a, ‖c a‖*(M*L*S) := by
      apply Finset.sum_le_sum; intro a _
      rw [Matrix.smul_mul,Matrix.mul_smul,← smul_sub,kmsNorm_smul_source]
      exact mul_le_mul_of_nonneg_left (recovery_single_word hρ Q Y (v a) patch (hpatch a) (hl a) hM (hm a)) (norm_nonneg _)
    _ = (∑ a, ‖c a‖)*(M*L*S) := by rw [Finset.sum_mul]
    _ ≤ B*(M*L*S) := mul_le_mul_of_nonneg_right hc (by dsimp only [S]; positivity)
    _ = _ := by dsimp only [S]; ring

/-- From local polynomial identities to an extensive all-source estimate:
the input multiplicity enters only once, independently of the total number
of sites. -/
theorem recoveryWordRows_collective {ρ : Operator D} (hρ : ρ.PosDef) (Q : P → Operator D)
    (Y : Operator D) (v : O → A → List P) (c : O → A → ℂ) (patch : O → Finset P)
    (hpatch : ∀ o a p, p ∈ v o a → p∈patch o) {B : ℝ}
    (hc : ∀ o, ∑ a, ‖c o a‖≤B) {L : ℕ} (hl : ∀ o a, (v o a).length≤L)
    {M : ℝ} (hM : 0≤M) (hm : ∀ o a j, j < (v o a).length →
      ‖sharp ρ (((v o a).map Q).take j).prod‖ * ‖flat ρ (((v o a).map Q).drop (j+1)).prod‖ ≤ M)
    {m : ℕ} (hcol : ∀ p, (Finset.univ.filter (fun o => p∈patch o)).card≤m) :
    (∑ o, kmsNorm ρ (recoveryWordRow Q (v o) (c o)*Y-Y*recoveryWordRow Q (v o) (c o))^2) ≤
      (B*M*L)^2*m*∑ p, kmsNorm ρ (Q p*Y-Y*Q p)^2 := by
  classical
  let g := fun p => kmsNorm ρ (Q p*Y-Y*Q p)^2
  let Z := (B*M*L)^2
  have hg : ∀ p, 0≤g p := fun _ => sq_nonneg _
  have hloc (o : O) := recoveryWordRow_local hρ Q Y (v o) (c o) (patch o) (hpatch o) (hc o) (hl o) hM (hm o)
  have hsum : (∑ o, ∑ p ∈ patch o, g p) ≤ (m:ℝ)*∑ p, g p := by
    have hrow (o : O) : (∑ p ∈ patch o, g p) = ∑ p, if p∈patch o then g p else 0 := by
      rw [← Finset.sum_filter]; simp
    simp_rw [hrow]; rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum; intro p _
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcol p) (hg p)
  calc
    _ ≤ ∑ o, Z*(∑ p ∈ patch o, g p) := by
      apply Finset.sum_le_sum; intro o _
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hloc o) 2
      rw [mul_pow,Real.sq_sqrt (Finset.sum_nonneg (fun p _ => hg p))] at h
      exact h
    _ = Z*(∑ o, ∑ p ∈ patch o, g p) := (Finset.mul_sum ..).symm
    _ ≤ Z*((m:ℝ)*∑ p, g p) := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = _ := by dsimp [Z,g]; ring

end QuantumAlgorithmResearch.GibbsParentHamiltonian
