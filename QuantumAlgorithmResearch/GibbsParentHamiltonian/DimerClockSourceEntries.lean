import QuantumAlgorithmResearch.GibbsParentHamiltonian.DimerClockXorSpectrum
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight


/-! Probability-clock normalization and the one-time exact gap in the explicit
dimer XOR matrix. -/
open Matrix Set MeasureTheory
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped ComplexConjugate Pointwise

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- A normalized probability clock supplies its complex first moment, with no
symmetry restriction or assumed norm bound. The angular frequency is 4J. -/
noncomputable def dimerClockPhase (μ : Measure ℝ) (J : ℝ) : ℂ :=
  ∫ t, (Circle.exp ((4*J)*t) : ℂ) ∂μ

theorem dimerClockPhase_norm_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (J : ℝ) :
    ‖dimerClockPhase μ J‖ ≤ 1 := by
  unfold dimerClockPhase
  exact (norm_integral_le_integral_norm _).trans_eq (by simp only
    [Circle.norm_coe, integral_const, probReal_univ, one_smul])

/-- The normalized single-dimer matrix, at βJ and the actual clock moment. -/
noncomputable def dimerNormalizedClockMatrix (μ : Measure ℝ) (β J : ℝ) : Matrix (Fin 16) (Fin 16) ℂ :=
  ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgC/12 : ℝ):ℂ) • dimerColumnMatrix (β*J) (dimerClockPhase μ J)

/-- Exact positive spectral gap of the full normalized matrix under every
probability law; neither symmetry, support size nor a temperature cutoff enters. -/
theorem dimerNormalizedClockMatrix_positive_gap (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (β J : ℝ) :
    IsLeast {x : ℝ | (x:ℂ) ∈ spectrum ℂ (dimerNormalizedClockMatrix μ β J) ∧ 0<x}
      ((2*Qatlib.Concepts.GibbsSource.CkgBounds.ckgC/3)*Real.exp (-(β*J)^2-|β*J|)) := by
  let a := β*J
  let z := dimerClockPhase μ J
  let s := Qatlib.Concepts.GibbsSource.CkgBounds.ckgC/12
  have hS : 0<s := div_pos Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos (by norm_num)
  have hnon : (spectrum ℂ (dimerColumnMatrix a z)).Nonempty := by
    rw [dimerColumnMatrix_spectrum]
    exact ⟨0, 0, Or.inl rfl, Complex.ofReal_zero⟩
  have hmem (x : ℝ) :
      (x:ℂ) ∈ spectrum ℂ (dimerNormalizedClockMatrix μ β J) ↔
        ∃ r : ℝ, r ∈ dimerRawSpectrum a ‖z‖ ∧ s*r=x := by
    change (x:ℂ) ∈ spectrum ℂ ((s:ℂ) • dimerColumnMatrix a z) ↔ _
    rw [spectrum.smul_eq_smul _ _ hnon, dimerColumnMatrix_spectrum, Set.mem_smul_set]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, hx⟩
      exact ⟨r, hr, Complex.ofReal_injective
        (by simpa only [Complex.ofReal_mul, smul_eq_mul] using! hx)⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨(r:ℂ), ⟨r, hr, rfl⟩, (Complex.ofReal_mul s r).symm⟩
  have hval : s*dimerRawGap a = (2*Qatlib.Concepts.GibbsSource.CkgBounds.ckgC/3)*Real.exp (-(β*J)^2-|β*J|) := by
    simpa [s,a] using dimerRawGap_normalize (β*J) 1
  have h := dimerRawGap_isLeast a ‖z‖ (norm_nonneg _) (dimerClockPhase_norm_le_one μ J)
  rw [← hval]
  refine ⟨⟨(hmem _).mpr ⟨_, h.1.1, rfl⟩, mul_pos hS h.1.2⟩, ?_⟩
  rintro y ⟨hy, hy0⟩
  obtain ⟨r, hr, rfl⟩ := (hmem _).mp hy
  exact mul_le_mul_of_nonneg_left (h.2 ⟨hr, (mul_pos_iff_of_pos_left hS).mp hy0⟩) hS.le

/-- A single arbitrary time has exactly the same positive gap as the entire
clock in this dimer, even though the parent matrices may differ. -/
theorem dimerNormalizedClockMatrix_dirac_gap (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (β J t : ℝ) :
    sInf {x : ℝ | (x:ℂ) ∈ spectrum ℂ (dimerNormalizedClockMatrix (Measure.dirac t) β J) ∧ 0<x}
    = sInf {x : ℝ | (x:ℂ) ∈ spectrum ℂ (dimerNormalizedClockMatrix μ β J) ∧ 0<x} :=
  (dimerNormalizedClockMatrix_positive_gap (Measure.dirac t) β J).csInf_eq.trans
    (dimerNormalizedClockMatrix_positive_gap μ β J).csInf_eq.symm

/-- Explicit formula indexed by the source's column-major coordinates
i=a+4b, j=a'+4b'. The displacement d=a XOR b must be preserved. -/
noncomputable def dimerSourceXorEntry (θ : ℝ) (z : ℂ) (i j : Fin 16) : ℂ :=
  let a := i.val%4
  let b := i.val/4
  let a' := j.val%4
  let b' := j.val/4
  let d := Nat.xor a b
  let d' := Nat.xor a' b'
  let δ := Nat.xor a a'
  let g := Real.exp (-(θ^2))
  let c := Real.cosh θ
  let p := if a=0 ∨ a=3 then Real.exp θ else Real.exp (-θ)
  if d ≠ d' then 0 else
  if d=0 then
    if a=a' then ((8*g*p : ℝ):ℂ)
    else if δ=1 ∨ δ=2 then ((-(4*g):ℝ):ℂ) else 0
  else if d=3 then
    if a=a' then ((8+8*g*p : ℝ):ℂ) else 0
  else if a=a' then ((4+8*g*c:ℝ):ℂ)
  else if δ=Nat.xor 3 d then -((4*g*c:ℝ):ℂ) * (if a=0 ∨ a=3 then z else conj z)
  else 0

/-- All 256 entries of the full dimer matrix coincide with the source
XOR formula, in its supplied flattening convention. This finite index
check has symbolic θ,z and does not sample any matrices or temperatures. -/
theorem dimerColumnMatrix_apply (θ : ℝ) (z : ℂ) (i j : Fin 16) :
    dimerColumnMatrix θ z i j = dimerSourceXorEntry θ z i j := by
  obtain ⟨u, rfl⟩ := dimerXorColumnEquiv.surjective i
  obtain ⟨v, rfl⟩ := dimerXorColumnEquiv.surjective j
  simp only [dimerColumnMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  change dimerXorMatrix θ z u v = dimerSourceXorEntry θ z
    (dimerXorToColumn u) (dimerXorToColumn v)
  fin_cases u <;> fin_cases v <;> rfl

#print axioms dimerColumnMatrix_apply
#print axioms dimerNormalizedClockMatrix_dirac_gap
end QuantumAlgorithmResearch.GibbsParentHamiltonian
