import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaGlobalError
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaReadoutBasis
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! Observable error of the same actual finite elimination and readout word.
CAR transports the full coefficient L2 error without a dimension factor.
Unitary conjugation then gives the actual U-adjoint Y U and computational
measurement pullbacks. The finite integer-root normalization is paid its own
additive dyadic error. This file does not claim complete ODE correctness or
a distance between the complete actual and ideal quantum unitaries. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaObservableError

open Matrix hiding reindex
open TaylorFiniteInstructions FiniteKnownControlWord
open BoundaryMajoranaAlgebra BoundaryMajoranaLinear BoundaryMajoranaIdealFold
open BoundaryMajoranaActualFold BoundaryMajoranaStepError BoundaryMajoranaGlobalError
open BoundaryMajoranaReadoutBasis
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem reindex_norm {n : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (u : Fin x.v.size → ℝ) : coeffNorm (reindex x u)=coeffNorm u := by
  apply (sq_eq_sq₀ (coeffNorm_nonneg _) (coeffNorm_nonneg _)).mp
  rw [coeffNorm_sq,coeffNorm_sq]
  exact (BoundaryMajoranaArrayNorm.arrayIndexEquiv x).sum_comp (fun i => u i^2)

theorem observable_reindex_difference_norm {n : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (u w : Fin x.v.size → ℝ) :
    ‖observable (reindex x u)-observable (reindex x w)‖=coeffNorm (u-w) := by
  rw [observable_sub,observable_norm_euclidean]
  exact reindex_norm x (u-w)

noncomputable def radius (v : Array ℚ) : ℝ :=
  Real.sqrt (BoundaryMajoranaTailData.tailMass v 0:ℝ)

noncomputable def target (v : Array ℚ) : Fin v.size → ℝ :=
  fun i => if i.val=0 then radius v else 0

theorem observable_target {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) (hn : 0 < n) :
    observable (reindex x (target x.v))=radius x.v • gamma ((⟨0,hn⟩ : Fin n),false) := by
  let z : MajoranaIndex n := ((⟨0,hn⟩ : Fin n),false)
  have he : reindex x (target x.v)=Pi.single z (radius x.v) := by
    funext a
    have hz : (BoundaryMajoranaArrayNorm.arrayIndexEquiv x z).val=0 := rfl
    by_cases ha : a=z
    · subst a
      simp [reindex,target,hz]
    · have hi : (BoundaryMajoranaArrayNorm.arrayIndexEquiv x a).val ≠ 0 := by
        intro h
        exact ha ((BoundaryMajoranaArrayNorm.arrayIndexEquiv x).injective (Fin.ext (h.trans hz.symm)))
      simp [reindex,target,hi,ha]
  rw [he]
  simp [observable,Pi.single_apply,z]

/-- The actual entire physical matrix, before undoing its elimination. -/
theorem forward_error {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) (b : ℕ) (hn : 0 < n) :
    ‖matrix (BoundaryMajoranaTailWord.instructions x b)*
      observable (BoundaryMajoranaArrayNorm.arrayCoefficients x)*
      (matrix (BoundaryMajoranaTailWord.instructions x b))ᴴ-
      radius x.v • gamma ((⟨0,hn⟩ : Fin n),false)‖ ≤
      ((x.v.size-1:ℕ):ℝ)*(4/(2:ℝ)^b)*radius x.v := by
  have hv : 2 ≤ x.v.size := by have hs := x.size_eq; omega
  rw [actual_array_action,← observable_target x hn,observable_reindex_difference_norm]
  exact actualFold_elimination_error x.v b hv

private theorem conjugate_difference {n : ℕ} (E A B : Matrix (Reg n) (Reg n) ℂ)
    (hE : E∈Matrix.unitaryGroup (Reg n) ℂ) :
    ‖A-Eᴴ*B*E‖=‖E*A*Eᴴ-B‖ := by
  have hi : Eᴴ*E=1 := (Matrix.mem_unitaryGroup_iff'.mp hE)
  have he : A-Eᴴ*B*E=Eᴴ*(E*A*Eᴴ-B)*E := by
    calc
      _ = (Eᴴ*E)*A*(Eᴴ*E)-Eᴴ*B*E := by rw [hi]; simp
      _ = _ := by noncomm_ring
  rw [he,CStarRing.norm_mul_mem_unitary _ hE]
  exact CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hE)

theorem pullback_error {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) (b : ℕ) (hn : 0 < n) :
    ‖observable (BoundaryMajoranaArrayNorm.arrayCoefficients x)-
      radius x.v • ((matrix (BoundaryMajoranaTailWord.instructions x b))ᴴ*
        gamma ((⟨0,hn⟩ : Fin n),false)*matrix (BoundaryMajoranaTailWord.instructions x b))‖ ≤
      ((x.v.size-1:ℕ):ℝ)*(4/(2:ℝ)^b)*radius x.v := by
  have he := BoundaryMajoranaTailWord.instructions_unitary x b
  have hs : radius x.v • ((matrix (BoundaryMajoranaTailWord.instructions x b))ᴴ*
      gamma ((⟨0,hn⟩ : Fin n),false)*matrix (BoundaryMajoranaTailWord.instructions x b))=
      (matrix (BoundaryMajoranaTailWord.instructions x b))ᴴ*
        (radius x.v • gamma ((⟨0,hn⟩ : Fin n),false))*matrix (BoundaryMajoranaTailWord.instructions x b) := by
    simp only [Matrix.mul_smul,Matrix.smul_mul]
  rw [hs,conjugate_difference _ _ _ he]
  exact forward_error x b hn

theorem Uword_error {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) (b : ℕ) (hn : 0 < n) :
    ‖observable (BoundaryMajoranaArrayNorm.arrayCoefficients x)-
      radius x.v • ((matrix (Uword x b hn))ᴴ*FilteredEvolution.PauliChain.single n .Y 0*
        matrix (Uword x b hn))‖ ≤
      ((x.v.size-1:ℕ):ℝ)*(4/(2:ℝ)^b)*radius x.v := by
  rw [Uword_pullback]
  exact pullback_error x b hn

theorem measurementWord_error {n : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (b : ℕ) (hn : 0 < n) :
    ‖observable (BoundaryMajoranaArrayNorm.arrayCoefficients x)-
      radius x.v • ((matrix (measurementWord x b hn))ᴴ*FilteredEvolution.PauliChain.single n .Z 0*
        matrix (measurementWord x b hn))‖ ≤
      ((x.v.size-1:ℕ):ℝ)*(4/(2:ℝ)^b)*radius x.v := by
  rw [measurementWord_pullback]
  exact pullback_error x b hn

/-- The integer-root normalization reads the same actual original array. -/
theorem finite_norm_pullback_error {n : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (b bn : ℕ) (hn : 0 < n) :
    ‖observable (BoundaryMajoranaArrayNorm.arrayCoefficients x)-
      (BoundaryMajoranaNormData.normUpper x.v bn:ℝ) •
        ((matrix (BoundaryMajoranaTailWord.instructions x b))ᴴ*
          gamma ((⟨0,hn⟩ : Fin n),false)*matrix (BoundaryMajoranaTailWord.instructions x b))‖ ≤
      ((x.v.size-1:ℕ):ℝ)*(4/(2:ℝ)^b)*(BoundaryMajoranaNormData.normUpper x.v bn:ℝ)+
        1/(2:ℝ)^bn := by
  let E := matrix (BoundaryMajoranaTailWord.instructions x b)
  let B := Eᴴ*gamma ((⟨0,hn⟩ : Fin n),false)*E
  let lam : ℝ := (BoundaryMajoranaNormData.normUpper x.v bn:ℝ)
  have he := BoundaryMajoranaTailWord.instructions_unitary x b
  have hB : ‖B‖=1 := by
    dsimp only [B]
    have hs : Eᴴ∈Matrix.unitaryGroup (Reg n) ℂ := Unitary.star_mem he
    rw [CStarRing.norm_mul_mem_unitary _ he,CStarRing.norm_mem_unitary_mul _ hs]
    exact CStarRing.norm_of_mem_unitary (gamma_unitary _)
  have hu : radius x.v ≤ lam := BoundaryMajoranaNormData.norm_le_normUpper x.v bn
  have hd : lam-radius x.v ≤ 1/(2:ℝ)^bn := BoundaryMajoranaNormData.normUpper_error x.v bn
  have hnorm : ‖radius x.v • B-lam • B‖ ≤ 1/(2:ℝ)^bn := by
    rw [← sub_smul,norm_smul,hB,mul_one,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hu)]
    linarith
  have hm : 0 ≤ ((x.v.size-1:ℕ):ℝ)*(4/(2:ℝ)^b) := by positivity
  calc
    _ ≤ ‖observable (BoundaryMajoranaArrayNorm.arrayCoefficients x)-radius x.v • B‖+
        ‖radius x.v • B-lam • B‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ((x.v.size-1:ℕ):ℝ)*(4/(2:ℝ)^b)*radius x.v+1/(2:ℝ)^bn :=
      add_le_add (pullback_error x b hn) hnorm
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hu hm) le_rfl

theorem finite_norm_Uword_error {n : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (b bn : ℕ) (hn : 0 < n) :
    ‖observable (BoundaryMajoranaArrayNorm.arrayCoefficients x)-
      (BoundaryMajoranaNormData.normUpper x.v bn:ℝ) •
        ((matrix (Uword x b hn))ᴴ*FilteredEvolution.PauliChain.single n .Y 0*
          matrix (Uword x b hn))‖ ≤
      ((x.v.size-1:ℕ):ℝ)*(4/(2:ℝ)^b)*(BoundaryMajoranaNormData.normUpper x.v bn:ℝ)+
        1/(2:ℝ)^bn := by
  rw [Uword_pullback]
  exact finite_norm_pullback_error x b bn hn

theorem finite_norm_measurementWord_error {n : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (b bn : ℕ) (hn : 0 < n) :
    ‖observable (BoundaryMajoranaArrayNorm.arrayCoefficients x)-
      (BoundaryMajoranaNormData.normUpper x.v bn:ℝ) •
        ((matrix (measurementWord x b hn))ᴴ*FilteredEvolution.PauliChain.single n .Z 0*
          matrix (measurementWord x b hn))‖ ≤
      ((x.v.size-1:ℕ):ℝ)*(4/(2:ℝ)^b)*(BoundaryMajoranaNormData.normUpper x.v bn:ℝ)+
        1/(2:ℝ)^bn := by
  rw [measurementWord_pullback]
  exact finite_norm_pullback_error x b bn hn

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaObservableError
