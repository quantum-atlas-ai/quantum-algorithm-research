import QuantumAlgorithmResearch.GibbsParentHamiltonian.DimerClockSourceEntries
import QuantumAlgorithmResearch.GibbsParentHamiltonian.DimerKroneckerSpectrum
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight


/-! Any finite number of explicit Hermitian dimer matrices: a literal tensor
sum, not an assumed list of eigenvalue sums. Physical source identification is
a separate coordinate claim. -/
open Matrix Set MeasureTheory
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators Pointwise
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

def DimerTensorIndex : ℕ → Type
  | 0 => Fin 1
  | m+1 => DimerTensorIndex m × Fin 16

instance dimerTensorIndexFintype : (m : ℕ) → Fintype (DimerTensorIndex m)
  | 0 => inferInstanceAs (Fintype (Fin 1))
  | m+1 => @instFintypeProd _ _ (dimerTensorIndexFintype m) inferInstance

instance dimerTensorIndexDecEq : (m : ℕ) → DecidableEq (DimerTensorIndex m)
  | 0 => inferInstanceAs (DecidableEq (Fin 1))
  | m+1 =>
      letI := dimerTensorIndexDecEq m
      inferInstanceAs (DecidableEq (DimerTensorIndex m × Fin 16))

instance dimerTensorIndexNonempty : (m : ℕ) → Nonempty (DimerTensorIndex m)
  | 0 => ⟨(0 : Fin 1)⟩
  | m+1 =>
    letI := dimerTensorIndexNonempty m
    inferInstanceAs (Nonempty (DimerTensorIndex m × Fin 16))

theorem dimerTensorIndex_card (m : ℕ) : Fintype.card (DimerTensorIndex m) = 16^m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Fintype.card (DimerTensorIndex m × Fin 16) = _
    simp [ih,pow_succ]

noncomputable def dimerRawTensorMatrix (a : ℕ → ℝ) (z : ℕ → ℂ) :
    (m : ℕ) → Matrix (DimerTensorIndex m) (DimerTensorIndex m) ℂ
  | 0 => 0
  | m+1 => dimerKronSum (dimerRawTensorMatrix a z m) (dimerColumnMatrix (a m) (z m))

theorem dimerRawTensorMatrix_isHermitian (a : ℕ → ℝ) (z : ℕ → ℂ) (m : ℕ) :
    (dimerRawTensorMatrix a z m).IsHermitian := by
  induction m with
  | zero => exact Matrix.isHermitian_zero
  | succ m ih => exact dimerKronSum_isHermitian ih ((dimerXorMatrix_isHermitian _ _).reindex _)

private theorem sumSpec_succ (a q : ℕ → ℝ) (m : ℕ) (x : ℝ) :
    x ∈ dimerClockSumSpectrum (fun i : Fin (m+1) => a i) (fun i => q i) ↔
      ∃ u ∈ dimerClockSumSpectrum (fun i : Fin m => a i) (fun i => q i),
        ∃ v ∈ dimerRawSpectrum (a m) (q m), u+v=x := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, ⟨fun i => w i.castSucc, fun i => hw i.castSucc,rfl⟩, w (Fin.last m),
      hw (Fin.last m), (Fin.sum_univ_castSucc w).symm⟩
  · rintro ⟨_,⟨w, hw, rfl⟩, v, hv, rfl⟩
    refine ⟨Fin.snoc w v, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simpa only [Fin.snoc_last, Fin.val_last] using hv
      · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hw k
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- Exact, all-sector spectrum for any number of explicit dimers and any
independent (possibly asymmetric) complex first moments. -/
theorem dimerRawTensorMatrix_spectrum (a : ℕ → ℝ) (z : ℕ → ℂ) (m : ℕ) :
    spectrum ℂ (dimerRawTensorMatrix a z m) =
    Complex.ofReal '' dimerClockSumSpectrum (fun i : Fin m => a i) (fun i => ‖z i‖) := by
  induction m with
  | zero =>
    change spectrum ℂ (0:Matrix (DimerTensorIndex 0) (DimerTensorIndex 0) ℂ) = _
    rw [spectrum.zero_eq]
    ext x
    constructor
    · rintro rfl
      exact ⟨0, ⟨0, fun i => i.elim0, by simp⟩, Complex.ofReal_zero⟩
    · rintro ⟨r, ⟨v, _, rfl⟩, rfl⟩
      simp
  | succ m ih =>
    ext x
    have hD : (dimerColumnMatrix (a m) (z m)).IsHermitian :=
      (dimerXorMatrix_isHermitian (a m) (z m)).reindex dimerXorColumnEquiv
    rw [dimerRawTensorMatrix]
    refine (dimerKronSum_mem_spectrum (dimerRawTensorMatrix_isHermitian a z m) hD x).trans ?_
    rw [ih, dimerColumnMatrix_spectrum]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨u+v, (sumSpec_succ a (fun i => ‖z i‖) m _).mpr ⟨u,hu,v,hv,rfl⟩,
        Complex.ofReal_add _ _⟩
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨u,hu,v,hv,rfl⟩ := (sumSpec_succ a (fun i => ‖z i‖) m _).mp hr
      exact ⟨_,⟨u,hu,rfl⟩, _,⟨v,hv,rfl⟩, (Complex.ofReal_add _ _).symm⟩

/-- The common clock's phase must be evaluated separately at 4J_i. The
factor reflects 2m sites, not the number of spectral nodes. -/
noncomputable def dimerNormalizedTensorMatrix (μ : Measure ℝ) (β : ℝ) (J : ℕ → ℝ) (m : ℕ) :
    Matrix (DimerTensorIndex m) (DimerTensorIndex m) ℂ :=
  ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgC/(12*(m:ℝ)):ℝ):ℂ) •
    dimerRawTensorMatrix (fun i => β*J i) (fun i => dimerClockPhase μ (J i)) m

/-- Positive gap of the literal, normalized 16^m square Hermitian tensor matrix.
In particular this is independent of the common probability clock. -/
theorem dimerNormalizedTensorMatrix_positive_gap (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (β : ℝ) (J : ℕ → ℝ) (m : ℕ) (j : Fin m) (hmax : ∀ i : Fin m, |β*J i| ≤ |β*J j|) :
    IsLeast {x : ℝ | (x:ℂ) ∈ spectrum ℂ (dimerNormalizedTensorMatrix μ β J m) ∧ 0<x}
      ((2*Qatlib.Concepts.GibbsSource.CkgBounds.ckgC/(3*(m:ℝ)))*Real.exp (-(β*J j)^2-|β*J j|)) := by
  let a := fun i : ℕ => β*J i
  let z := fun i : ℕ => dimerClockPhase μ (J i)
  let S := dimerClockSumSpectrum (fun i : Fin m => a i) (fun i => ‖z i‖)
  let s := Qatlib.Concepts.GibbsSource.CkgBounds.ckgC/(12*(m:ℝ))
  have hnon : (spectrum ℂ (dimerRawTensorMatrix a z m)).Nonempty := by
    rw [dimerRawTensorMatrix_spectrum]
    exact ⟨0,0,⟨0, fun _ => Or.inl rfl, by simp⟩,Complex.ofReal_zero⟩
  have hmem (x : ℝ) : (x:ℂ) ∈ spectrum ℂ (dimerNormalizedTensorMatrix μ β J m) ↔
      x ∈ (fun r : ℝ => s*r) '' S := by
    change (x:ℂ) ∈ spectrum ℂ ((s:ℂ) • dimerRawTensorMatrix a z m) ↔ _
    rw [spectrum.smul_eq_smul _ _ hnon, dimerRawTensorMatrix_spectrum, Set.mem_smul_set]
    constructor
    · rintro ⟨_,⟨r,hr,rfl⟩,he⟩
      exact ⟨r,hr,Complex.ofReal_injective
        (by simpa only [Complex.ofReal_mul, smul_eq_mul] using! he)⟩
    · rintro ⟨r,hr,rfl⟩
      exact ⟨_,⟨r,hr,rfl⟩,(Complex.ofReal_mul s r).symm⟩
  simp only [hmem]
  exact dimerClockNormalizedGap_isLeast (fun i : Fin m => a i) (fun i => ‖z i‖)
    (fun _ => norm_nonneg _) (fun i => dimerClockPhase_norm_le_one μ (J i)) j hmax

theorem dimerNormalizedTensorMatrix_dirac_gap (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (β : ℝ) (J : ℕ → ℝ) (m : ℕ) (j : Fin m) (hmax : ∀ i : Fin m, |β*J i| ≤ |β*J j|)
    (t : ℝ) :
    sInf {x : ℝ | (x:ℂ) ∈ spectrum ℂ (dimerNormalizedTensorMatrix (Measure.dirac t) β J m) ∧ 0<x} =
      sInf {x : ℝ | (x:ℂ) ∈ spectrum ℂ (dimerNormalizedTensorMatrix μ β J m) ∧ 0<x} :=
  (dimerNormalizedTensorMatrix_positive_gap (Measure.dirac t) β J m j hmax).csInf_eq.trans
    (dimerNormalizedTensorMatrix_positive_gap μ β J m j hmax).csInf_eq.symm

#print axioms dimerRawTensorMatrix_spectrum
#print axioms dimerNormalizedTensorMatrix_dirac_gap
end QuantumAlgorithmResearch.GibbsParentHamiltonian
