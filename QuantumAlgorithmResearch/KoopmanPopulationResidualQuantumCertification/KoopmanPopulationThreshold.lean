module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.KoopmanDeviceCertificate
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!

The promised population threshold is over the actual dictionary, with a complete
change of basis to the singular directions on which the device is read.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device
open scoped BigOperators

noncomputable section

/-- Squared coefficient norm in the declared finite dictionary. -/
def coeffNorm {V : Type*} [Fintype V] (c : V → ℂ) : ℝ :=
  ∑ v, Complex.normSq (c v)

/-- Squared population energy on the original transported snapshot rows. -/
def energy {V A : Type*} [Fintype V] [Fintype A]
    (α z : ℂ) (slot : A → Equiv.Perm V) (defect : V → A → Bool) (c : V → ℂ) : ℝ :=
  ∑ s : Seed V A, Complex.normSq (residual α z slot defect c s)

/-- Unit coordinate vector in the true input spectral basis. -/
def coordinate {I : Type*} [DecidableEq I] (i : I) : I → ℂ :=
  fun j => if j = i then 1 else 0

/-- Both true-domain threshold promises transfer through a complete norm-preserving
    diagonalization, including when the smallest singular value has multiplicity. -/
theorem population_threshold_transfer {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I]
    (e : (V → ℂ) → ℝ) (basis : (V → ℂ) ≃ₗ[ℂ] (I → ℂ)) (σ : I → ℝ) (τ : ℝ)
    (ht : 0 < τ) (hσ : ∀ i, 0 ≤ σ i)
    (hiso : ∀ c, coeffNorm (basis c) = coeffNorm c)
    (hdiag : ∀ c, e c = ∑ i, σ i ^ 2 * Complex.normSq (basis c i)) :
    ((∃ c, coeffNorm c = 1 ∧ e c ≤ τ^2) → ∃ i, σ i ≤ τ) ∧
    ((∀ c, coeffNorm c = 1 → (2*τ)^2 ≤ e c) → ∀ i, 2*τ ≤ σ i) := by
  constructor
  · rintro ⟨c, hc, he⟩
    by_contra hall
    push Not at hall
    have hnorm : (∑ i, Complex.normSq (basis c i)) = 1 :=
      (hiso c).trans hc
    have hpositive : ∃ i, 0 < Complex.normSq (basis c i) := by
      by_contra hn
      push Not at hn
      have hz := Finset.sum_nonpos (s := (Finset.univ : Finset I)) fun i _ => hn i
      linarith
    obtain ⟨i, hi⟩ := hpositive
    rw [hdiag] at he
    have hlt : (∑ j, τ^2 * Complex.normSq (basis c j)) <
        ∑ j, σ j ^ 2 * Complex.normSq (basis c j) := by
      apply Finset.sum_lt_sum
      · intro j _
        exact mul_le_mul_of_nonneg_right (by nlinarith only [hall j, ht, hσ j])
          (Complex.normSq_nonneg _)
      · exact ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_right
          (by nlinarith only [hall i, ht, hσ i]) hi⟩
    rw [← Finset.mul_sum, hnorm, mul_one] at hlt
    exact (not_lt_of_ge he) hlt
  · intro high i
    let c := basis.symm (coordinate i)
    have hc : basis c = coordinate i := basis.apply_symm_apply _
    have hn : coeffNorm c = 1 := by
      rw [← hiso, hc]
      classical
      simp [coeffNorm, coordinate, apply_ite Complex.normSq]
    have h := high c hn
    rw [hdiag, hc] at h
    have he : (∑ j, σ j ^ 2 * Complex.normSq (coordinate i j)) = σ i ^ 2 := by
      classical
      simp [coordinate, apply_ite Complex.normSq, mul_ite]
    rw [he] at h
    nlinarith only [h, hσ i, ht]

/-- The raw population low/high promises imply the claimed device success rates
    and paid reflection count. The basis spans the original dictionary. -/
theorem population_threshold {V A I O : Type*}
    [Fintype V] [Fintype A] [Fintype I] [Fintype O] [DecidableEq I]
    (slot : A → Equiv.Perm V) (defect : V → A → Bool)
    (α : ℂ) (x y distance τ : ℝ) (b perBlock : ℕ)
    (basis : (V → ℂ) ≃ₗ[ℂ] (I → ℂ)) (mass σ : I → ℝ)
    (estimate prob : I → O → ℝ) (observed : ℝ)
    (hα : (Fintype.card (A × (Bool × Bool)) : ℝ) * Complex.normSq α = 1)
    (ht : 0 < τ) (htop : τ ≤ 1/16) (hx : 1/2 ≤ x) (hd : 0 ≤ distance)
    (hiso : ∀ c, coeffNorm (basis c) = coeffNorm c)
    (hdiag : ∀ c,
      energy α ((x : ℂ) + (y : ℂ)*Complex.I) slot defect c =
        ∑ i, σ i ^ 2 * Complex.normSq (basis c i))
    (hm : ∀ i, 0 ≤ mass i ∧ mass i ≤ 1) (hsum : ∑ i, mass i = 1)
    (hkeep : ∀ i, distance/2 + x*(1-mass i)/20 ≤
      energy α ((x : ℂ) + (y : ℂ)*Complex.I) slot defect (basis.symm (coordinate i)))
    (hs : ∀ i, 0 ≤ σ i ∧ σ i ≤ 4)
    (hp : ∀ i o, 0 ≤ prob i o) (htotal : ∀ i, ∑ o, prob i o = 1)
    (hbad : ∀ i, (∑ o ∈ Finset.univ.filter
        (fun o => ¬ |estimate i o - phase (σ i)| ≤ τ/16), prob i o) ≤ 1/32)
    (hobs : |observed - lowProbability mass (fun i => acceptance τ (estimate i) (prob i))| ≤ 1/12) :
    let e := energy α ((x : ℂ) + (y : ℂ)*Complex.I) slot defect
    ((∃ c, coeffNorm c = 1 ∧ e c ≤ τ^2) → 2/3 ≤ observed) ∧
    ((∀ c, coeffNorm c = 1 → (2*τ)^2 ≤ e c) → 2/3 ≤ 1 - observed) ∧
    deviceCalls b perBlock + 2*perBlock = 2^b * (2*perBlock) := by
  let e := energy α ((x : ℂ) + (y : ℂ)*Complex.I) slot defect
  let mode := fun i => basis.symm (coordinate i)
  have hmode (i : I) : e (mode i) = σ i ^ 2 := by
    dsimp only [e]
    rw [hdiag, show basis (mode i) = coordinate i from basis.apply_symm_apply _]
    classical
    simp [coordinate, apply_ite Complex.normSq, mul_ite]
  have ⟨_, _, _, low, high, cost⟩ :=
    population_device_end_to_end slot defect α x y distance τ b perBlock mode mass σ
      estimate prob observed hα ht htop hx hd hm hsum hkeep hmode hs hp htotal hbad hobs
  have htransfer :=
    population_threshold_transfer e basis σ τ ht (fun i => (hs i).1) hiso hdiag
  exact ⟨fun h => low (htransfer.1 h), fun h => high (htransfer.2 h), cost⟩

/-- The original snapshot dictionary is evaluated after the public inverse filter,
    before the transport residual is formed and squared. -/
def whitenedSnapshotEnergy {V A : Type*} [Fintype V] [Fintype A]
    (α z : ℂ) (slot : A → Equiv.Perm V) (defect : V → A → Bool)
    (flip : V → V) (c : V → ℂ) : ℝ :=
  energy α z slot defect (dict flip (whiten flip c))

/-- The exact dictionary inverse identifies the original snapshot energy with
    the squared residual used by the projected detector. -/
theorem whitenedSnapshotEnergy_eq {V A : Type*} [Fintype V] [Fintype A]
    (α z : ℂ) (slot : A → Equiv.Perm V) (defect : V → A → Bool)
    (flip : V → V) (hflip : Function.Involutive flip) (c : V → ℂ) :
    whitenedSnapshotEnergy α z slot defect flip c = energy α z slot defect c := by
  exact congrArg (energy α z slot defect) (funext (dict_whiten flip hflip c))

/-- The same paid threshold certifies the original two-entry snapshot
    dictionary after applying the public inverse filter. -/
theorem snapshot_population_threshold {V A I O : Type*}
    [Fintype V] [Fintype A] [Fintype I] [Fintype O] [DecidableEq I]
    (slot : A → Equiv.Perm V) (defect : V → A → Bool)
    (flip : V → V) (hflip : Function.Involutive flip)
    (α : ℂ) (x y distance τ : ℝ) (b perBlock : ℕ)
    (basis : (V → ℂ) ≃ₗ[ℂ] (I → ℂ)) (mass σ : I → ℝ)
    (estimate prob : I → O → ℝ) (observed : ℝ)
    (hα : (Fintype.card (A × (Bool × Bool)) : ℝ) * Complex.normSq α = 1)
    (ht : 0 < τ) (htop : τ ≤ 1/16) (hx : 1/2 ≤ x) (hd : 0 ≤ distance)
    (hiso : ∀ c, coeffNorm (basis c) = coeffNorm c)
    (hdiag : ∀ c,
      whitenedSnapshotEnergy α ((x : ℂ) + (y : ℂ)*Complex.I) slot defect flip c =
        ∑ i, σ i ^ 2 * Complex.normSq (basis c i))
    (hm : ∀ i, 0 ≤ mass i ∧ mass i ≤ 1) (hsum : ∑ i, mass i = 1)
    (hkeep : ∀ i, distance/2 + x*(1-mass i)/20 ≤
      whitenedSnapshotEnergy α ((x : ℂ) + (y : ℂ)*Complex.I) slot defect flip
        (basis.symm (coordinate i)))
    (hs : ∀ i, 0 ≤ σ i ∧ σ i ≤ 4)
    (hp : ∀ i o, 0 ≤ prob i o) (htotal : ∀ i, ∑ o, prob i o = 1)
    (hbad : ∀ i, (∑ o ∈ Finset.univ.filter
        (fun o => ¬ |estimate i o - phase (σ i)| ≤ τ/16), prob i o) ≤ 1/32)
    (hobs : |observed - lowProbability mass (fun i => acceptance τ (estimate i) (prob i))| ≤ 1/12) :
    let e := whitenedSnapshotEnergy α ((x : ℂ) + (y : ℂ)*Complex.I) slot defect flip
    ((∃ c, coeffNorm c = 1 ∧ e c ≤ τ^2) → 2/3 ≤ observed) ∧
    ((∀ c, coeffNorm c = 1 → (2*τ)^2 ≤ e c) → 2/3 ≤ 1 - observed) ∧
    deviceCalls b perBlock + 2*perBlock = 2^b * (2*perBlock) := by
  simp only [whitenedSnapshotEnergy_eq α _ slot defect flip hflip] at hdiag hkeep ⊢
  exact population_threshold slot defect α x y distance τ b perBlock basis mass σ
    estimate prob observed hα ht htop hx hd hiso hdiag hm hsum hkeep hs hp htotal hbad hobs

end

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device
