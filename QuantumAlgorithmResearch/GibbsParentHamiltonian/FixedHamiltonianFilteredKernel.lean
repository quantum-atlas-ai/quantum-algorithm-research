module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.ExpPolyLinearInjectivity
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalDllGap
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates
public import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceGapCoercivity
public import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceNonzero
public import Qatlib.Concepts.GibbsSource.SpectralGeom.SourcePositiveGap

@[expose] public section

/-! For a fixed finite Hamiltonian the original filtered local-Pauli commutant
is scalar, and the complete plain DLL energy has precisely its Gibbs zero
line, apart from finitely many positive inverse temperatures. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {D : ℕ} {P : Type*}

private noncomputable def matrixEntryPin (i : Fin D) :
    Operator D →ₗ[ℂ] ((P → Operator D) × ℂ) where
  toFun Y := (0, Y i i)
  map_add' _ _ := by simp [Matrix.add_apply]
  map_smul' _ _ := by simp [Matrix.smul_apply]

private noncomputable def proposalCommMap (A : P → Operator D) :
    Operator D →ₗ[ℂ] ((P → Operator D) × ℂ) where
  toFun Y := (fun p => A p * Y - Y * A p, 0)
  map_add' Y Z := by
    apply Prod.ext
    · funext p
      change A p * (Y+Z) - (Y+Z)*A p = (A p*Y-Y*A p)+(A p*Z-Z*A p)
      rw [Matrix.mul_add, Matrix.add_mul]; abel
    · simp
  map_smul' c Y := by
    apply Prod.ext
    · funext p; simp [smul_sub]
    · simp

private noncomputable def pinnedBohrTest (i : Fin D) (A : P → Operator D)
    (H : Operator D) (hH : H.IsHermitian) (t : ℝ) :
    Operator D →ₗ[ℂ] ((P → Operator D) × ℂ) :=
  expLinearObservation (matrixEntryPin i)
    (fun j => proposalCommMap (fun p => hermPhysicalBohrFamily H hH (A p) j))
    (fun j => -(hermPhysicalBohrFrequencies H hH j)^2) t

private theorem pinnedBohrTest_sq (i : Fin D) (A : P → Operator D)
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (Y : Operator D) :
    pinnedBohrTest i A H hH (β^2/8) Y =
      (fun p => physicalFilteredProposal H hH β (A p) * Y -
        Y * physicalFilteredProposal H hH β (A p), Y i i) := by
  classical
  let w := fun j => (Real.exp (-((hermPhysicalBohrFrequencies H hH j)^2)*(β^2/8)):ℂ)
  have hw (p : P) : physicalFilteredProposal H hH β (A p) =
      ∑ j, w j • hermPhysicalBohrFamily H hH (A p) j := by
    unfold physicalFilteredProposal filteredBohrSum
    apply Finset.sum_congr rfl
    intro j _
    congr 3
    unfold dllGaussianFilter
    congr 1
    ring
  simp only [pinnedBohrTest, expLinearObservation, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.smul_apply]
  apply Prod.ext
  · funext p
    simp [matrixEntryPin, proposalCommMap, hw, Matrix.mul_sum, Finset.sum_mul,
      Prod.fst_sum, smul_sub, Finset.sum_sub_distrib, w, Finset.sum_apply] <;> rfl
  · simp [matrixEntryPin, proposalCommMap, Prod.snd_sum] <;> rfl

/-- For every fixed finite Hamiltonian there are only finitely many positive
inverse temperatures at which a nonscalar operator commutes with every
original Gaussian-filtered local Pauli proposal. -/
theorem physicalFilteredLocalPauli_nonscalar_commutant_finite
    {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) :
    {β : ℝ | 0 < β ∧ ∃ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      (∀ p, physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y =
        Y * physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ∧
      ¬ ∃ c : ℂ, Y = c • 1}.Finite := by
  classical
  let T := pinnedBohrTest 0 (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) H hH
  have hT (β : ℝ) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :=
    pinnedBohrTest_sq 0 (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) H hH β Y
  have hT0 (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
      T 0 Y = (fun p => Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p, Y 0 0) := by
    simpa [T, physicalFilteredProposal_zero] using hT 0 Y
  have h0 : Function.Injective (T 0) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro Y hy
    rw [hT0] at hy
    have hnorm : ∀ p, Y * Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p = Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p * Y := by
      intro p
      have he := congrArg (fun z : ((Fin n × Fin 3 → _) × ℂ) => z.1 p) hy
      change Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p = 0 at he
      simp only [Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli, Matrix.mul_smul, Matrix.smul_mul, sub_eq_zero.mp he]
    obtain ⟨c,hc⟩ := Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli_commutant_scalar hn Y hnorm
    have he := congrArg Prod.snd hy
    change Y 0 0 = 0 at he
    rw [hc] at he
    simpa [hc] using congrArg (fun d : ℂ => d • (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)))
      (show c = 0 by simpa [Matrix.smul_apply] using he)
  have hfin : {s : ℝ | ¬ Function.Injective (T s)}.Finite :=
    finite_bad_expLinearObservation _ _ _ h0
  apply (hfin.image (fun s => Real.sqrt (8*s))).subset
  rintro β ⟨hβ,Y,hy,hns⟩
  refine ⟨β^2/8, ?_, ?_⟩
  · intro hgood
    apply hns
    refine ⟨Y 0 0, hgood ?_⟩
    change pinnedBohrTest _ _ _ _ _ _ = pinnedBohrTest _ _ _ _ _ _
    rw [hT, hT]
    apply Prod.ext
    · funext p
      simp [hy p]
    · simp [Matrix.smul_apply]
  · change Real.sqrt (8*(β^2/8)) = β
    rw [show 8 * (β^2/8) = β^2 by ring, Real.sqrt_sq (le_of_lt hβ)]


/-- Conversion of the original filtered commutant to the exact energy zero-line
for arbitrary complex source inputs. No commuting-Hamiltonian premise. -/
theorem physicalLocalPauliDllPlainEnergy_eq_zero_iff_of_filteredComm
    {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ) (hsc : ∀ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      (∀ p, physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y =
        Y * physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) →
        ∃ c : ℂ, Y = c • 1) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) := by
  constructor
  · intro hzero
    let ρ := hermGibbs H hH β
    have hρ : ρ.PosDef := Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β
    obtain ⟨Y, rfl⟩ := thermalSandwich_surjective hρ X
    rw [physicalDllPlainEnergy_eq_filteredGradient hn] at hzero
    have hscale : (1 / (6 * (n : ℝ))) ≠ 0 := by positivity
    have hg := (mul_eq_zero.mp hzero).resolve_left hscale
    unfold physicalPauliFilteredGradient at hg
    have hp := (Finset.sum_eq_zero_iff_of_nonneg
      (fun p (_ : p ∈ (Finset.univ : Finset (Fin n × Fin 3))) =>
        kmsInner_re_self_nonneg ρ
          (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
            Y * physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)))).mp hg
    obtain ⟨c,hc⟩ := hsc Y (fun p => sub_eq_zero.mp ((kmsNorm_eq_zero_iff hρ _).mp
      (by unfold kmsNorm; rw [hp p (Finset.mem_univ p), Real.sqrt_zero])))
    refine ⟨c, ?_⟩
    rw [hc]
    unfold thermalSandwich
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, fourthRoot_mul_self]
  · rintro ⟨c,rfl⟩
    exact physicalDllPlainEnergy_smul_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) c

/-- The exceptional set depends on the fixed finite Hamiltonian. Outside it,
the actual complete plain DLL kernel, actual positive spectral gap, and
Dirichlet form gap are obtained simultaneously. No uniform-in-size or
uniform-in-temperature lower bound on that spectral gap is asserted. -/
theorem physicalLocalPauliDllPlain_cofinite_temperature_kernel_gap
    {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ β : ℝ, 0 < β → β ∉ S →
      (∀ X, physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
        ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β)) ∧
      0 < physicalLocalPauliDllPlainPositiveGap n H hH β ∧
      Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (CFC.sqrt (hermGibbs H hH β)) (physicalLocalPauliDllPlainPositiveGap n H hH β) := by
  classical
  refine ⟨_, physicalFilteredLocalPauli_nonscalar_commutant_finite hn H hH, ?_⟩
  intro β hβ hout
  have hsc (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
      (hc : ∀ p, physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y =
        Y * physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) : ∃ c : ℂ, Y = c • 1 := by
    by_contra h
    exact hout ⟨hβ, Y, hc, h⟩
  have hE := physicalLocalPauliDllPlainEnergy_eq_zero_iff_of_filteredComm hn H hH β hsc
  have hK (X) (hx : physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0) :
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) := by
    apply (hE X).mp
    rw [physicalDllPlainEnergy_eq_parentOp, hx]
    simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  have hsa := physicalDllPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  have hpos := physicalDllPlainParentOp_nonneg H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  have hnz := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceMap_ne_zero_of_kernel_scalar_line (one_lt_localPauliDimension hn) _ _ hK
  refine ⟨hE, Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_pos _ _ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum_nonempty_of_nonneg_ne_zero _ hsa hpos hnz), ?_⟩
  have hf := Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_formGap _ hsa hpos (CFC.sqrt (hermGibbs H hH β))
    (physicalDllPlainParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) hK
  intro X
  rw [physicalDllPlainEnergy_eq_parentOp]
  exact hf X

#print axioms physicalFilteredLocalPauli_nonscalar_commutant_finite
#print axioms physicalLocalPauliDllPlain_cofinite_temperature_kernel_gap

end QuantumAlgorithmResearch.GibbsParentHamiltonian
