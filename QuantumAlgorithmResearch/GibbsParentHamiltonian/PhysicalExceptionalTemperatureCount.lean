import QuantumAlgorithmResearch.GibbsParentHamiltonian.ExpDetCardBound
import QuantumAlgorithmResearch.GibbsParentHamiltonian.FixedHamiltonianFilteredKernel
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Cardinal bound for the genuine full Gaussian-filtered original Pauli family
of a fixed Hermitian Hamiltonian, grouped by distinct squared Bohr gaps. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ} {P : Type*}

private def entry00 (D : ℕ) [NeZero D] : Operator D →ₗ[ℂ] ℂ where
  toFun Y := Y 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem entry00_ker_finrank (D : ℕ) [NeZero D] :
    Module.finrank ℂ (LinearMap.ker (entry00 D)) = D^2-1 := by
  have hs : Function.Surjective (entry00 D) := fun z =>
    ⟨z • (1 : Operator D), by
      change (z • (1 : Operator D)) 0 0 = z
      simp [Matrix.smul_apply]⟩
  have hd := (entry00 D).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs] at hd
  simp only [finrank_top, Module.finrank_self] at hd
  change 1 + _ = Module.finrank ℂ (Matrix (Fin D) (Fin D) ℂ) at hd
  rw [Module.finrank_matrix] at hd
  simp only [Fintype.card_fin, Module.finrank_self, mul_one] at hd
  rw [pow_two]
  omega

private noncomputable def fullCommutator (A : P → Operator D) : Operator D →ₗ[ℂ] (P → Operator D) where
  toFun Y := fun p => A p * Y - Y * A p
  map_add' Y Z := by
    funext p
    change A p*(Y+Z)-(Y+Z)*A p = (A p*Y-Y*A p)+(A p*Z-Z*A p)
    rw [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c Y := by funext p; simp [smul_sub]

noncomputable def physicalSquaredBohrGaps (H : Operator D) (hH : H.IsHermitian) : Finset ℝ := by
  classical
  exact Finset.univ.image (fun j => (hermPhysicalBohrFrequencies H hH j)^2)

/-- Physical bad inverse temperatures, rather than the larger set of zeros of
a particular selected left minor. -/
def physicalExceptionalPauliTemperatures {n : ℕ} (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) : Set ℝ := {β | 0 < β ∧
      ∃ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
        (∀ p, physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y =
          Y * physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ∧
        ¬ ∃ c : ℂ, Y = c • 1}

theorem physicalExceptionalPauliTemperatures_card_lt
    {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (u : Finset ℝ) (hu : ∀ β ∈ u, β ∈ physicalExceptionalPauliTemperatures H hH) :
    let m := (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)^2-1
    u.card < Nat.choose ((physicalSquaredBohrGaps H hH).card + m - 1) m := by
  classical
  let D := Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n
  let E := LinearMap.ker (entry00 D)
  let tag := fun j => (hermPhysicalBohrFrequencies H hH j)^2
  let A := fun j => (fullCommutator (fun p => hermPhysicalBohrFamily H hH
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) j)).comp E.subtype
  let w := fun (β : ℝ) j => (Real.exp (-(tag j)*(β^2/8)) : ℂ)
  have he (β : ℝ) (Y : E) (p : Fin n × Fin 3) :
      (∑ j, w β j • A j : E →ₗ[ℂ] (Fin n × Fin 3 → Operator D)) Y p =
        physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * (Y:Operator D) -
        (Y:Operator D) * physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) := by
    have hw : physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) =
        ∑ j, w β j • hermPhysicalBohrFamily H hH (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) j := by
      unfold physicalFilteredProposal filteredBohrSum
      apply Finset.sum_congr rfl
      intro j _
      congr 3
      unfold dllGaussianFilter
      congr 1
      ring
    simp [hw, Finset.sum_apply, LinearMap.sum_apply, A, fullCommutator,
      Finset.sum_mul, Matrix.mul_sum, smul_sub, Finset.sum_sub_distrib]
  have h0 : Function.Injective (∑ j, A j : E →ₗ[ℂ] (Fin n × Fin 3 → Operator D)) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro Y hY
    have hb (p) := he 0 Y p
    simp only [w, zero_pow (by decide : 2 ≠ 0), zero_div, mul_zero, Real.exp_zero,
      Complex.ofReal_one, one_smul, hY, Pi.zero_apply, physicalFilteredProposal_zero] at hb
    have hnorm : ∀ p, (Y:Operator D) * Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p =
        Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p * (Y:Operator D) := by
      intro p
      simp only [Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli, Matrix.mul_smul, Matrix.smul_mul,
        sub_eq_zero.mp (hb p).symm]
    obtain ⟨c,hc⟩ := Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli_commutant_scalar hn (Y:Operator D) hnorm
    have hy : (Y:Operator D) 0 0 = 0 := Y.property
    rw [hc] at hy
    have hc0 : c=0 := by simpa [Matrix.smul_apply] using hy
    apply Subtype.ext
    simpa [hc0] using hc
  let v := u.image fun β => β^2/8
  have hinj : Set.InjOn (fun β : ℝ => β^2/8) u := by
    intro x hx y hy hxy
    have hs : x^2=y^2 := by change x^2/8=y^2/8 at hxy; linarith
    exact (Real.sqrt_sq (hu x hx).1.le).symm.trans
      ((congrArg Real.sqrt hs).trans (Real.sqrt_sq (hu y hy).1.le))
  have hv : v.card = u.card := Finset.card_image_of_injOn hinj
  have hbad (t) (ht : t ∈ v) : ¬ Function.Injective
      (∑ j, (Real.exp (-(tag j)*t) : ℂ) • A j : E →ₗ[ℂ] (Fin n × Fin 3 → Operator D)) := by
    obtain ⟨β,hβ,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨_,Y,hY,hnsc⟩ := hu β hβ
    let Z : E := ⟨Y - Y 0 0 • (1 : Operator D), by
      change (Y - Y 0 0 • (1 : Operator D)) 0 0 = 0
      simp [Matrix.sub_apply, Matrix.smul_apply]⟩
    intro hi
    have hz : Z=0 := by
      apply hi
      rw [map_zero]
      funext p
      rw [show (∑ j, (Real.exp (-(tag j)*(β^2/8)) : ℂ) • A j :
        E →ₗ[ℂ] (Fin n × Fin 3 → Operator D)) Z p = _ from he β Z p]
      change _ * (Y - Y 0 0 • (1 : Operator D)) -
        (Y - Y 0 0 • (1 : Operator D)) * _ = 0
      simp [Matrix.mul_sub, Matrix.sub_mul, hY p]
    apply hnsc
    refine ⟨Y 0 0, sub_eq_zero.mp ?_⟩
    exact congrArg Subtype.val hz
  have hcard := homogeneous_exp_observation_grouped_bad_card_lt A tag (fun z => -z) h0 v hbad
  rw [hv] at hcard
  change _ < Nat.choose (_ + Module.finrank ℂ (LinearMap.ker (entry00 D))-1)
    (Module.finrank ℂ (LinearMap.ker (entry00 D))) at hcard
  rw [entry00_ker_finrank] at hcard
  exact hcard

/-- Closed bound on the cardinality of the full actual exceptional set (not
just finite samples): fewer than choose(r+m-1,m), m=D²-1. -/
theorem physicalExceptionalPauliTemperatures_ncard_lt
    {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) :
    let m := (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)^2-1
    (physicalExceptionalPauliTemperatures H hH).ncard <
      Nat.choose ((physicalSquaredBohrGaps H hH).card + m - 1) m := by
  have hfin : (physicalExceptionalPauliTemperatures H hH).Finite :=
    physicalFilteredLocalPauli_nonscalar_commutant_finite hn H hH
  simpa only [← Set.ncard_eq_toFinset_card _ hfin] using
    physicalExceptionalPauliTemperatures_card_lt hn H hH hfin.toFinset
      (fun _ ht => hfin.mem_toFinset.mp ht)

#print axioms physicalExceptionalPauliTemperatures_ncard_lt
end QuantumAlgorithmResearch.GibbsParentHamiltonian
