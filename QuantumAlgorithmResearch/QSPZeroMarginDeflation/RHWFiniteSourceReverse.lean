import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFiniteSourceModel
import Qatlib.Concepts.NativeNumerics.NlfftPipeline.NonlinearFourierSU2
import Qatlib.Concepts.UnbiasedBases.ThreeBasis.AmplitudeAmplification
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo
open Qatlib.Concepts.NativeNumerics.NlfftPipeline
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Metric
open scoped ComplexConjugate BigOperators
theorem rhw_finite_source_crev_mapstar (n : ℕ) (P : Polynomial ℂ) :
    conjRevN n (P.map (starRingEnd ℂ))=P.reflect n := by
  ext i
  simp [conjRevN,coeff_reflect,coeff_map]


theorem rhw_finite_source_crev_reflect (n : ℕ) (P : Polynomial ℂ) :
    conjRevN n (P.reflect n)=P.map (starRingEnd ℂ) := by
  ext i
  simp [conjRevN,coeff_reflect,coeff_map,revAt_invol]


theorem rhw_finite_source_reflect_succ_X_mul (n : ℕ) (P : Polynomial ℂ) (hP : P.natDegree≤n) :
    (X*P).reflect (n+1)=P.reflect n := by
  calc
    _ = conjRevN (n+1) ((X*P).map (starRingEnd ℂ)) := (rhw_finite_source_crev_mapstar _ _).symm
    _ = conjRevN (n+1) (X*P.map (starRingEnd ℂ)) := by rw [Polynomial.map_mul,Polynomial.map_X]
    _ = conjRevN n (P.map (starRingEnd ℂ)) := conjRevN_succ_X_mul n _ (natDegree_map_le.trans hP)
    _ = _ := rhw_finite_source_crev_mapstar _ _


theorem rhw_finite_source_reflect_succ_eq_X_mul (n : ℕ) (P : Polynomial ℂ) (hP : P.natDegree≤n) :
    P.reflect (n+1)=X*P.reflect n := by
  calc
    _ = conjRevN (n+1) (P.map (starRingEnd ℂ)) := (rhw_finite_source_crev_mapstar _ _).symm
    _ = X*conjRevN n (P.map (starRingEnd ℂ)) :=
      conjRevN_succ_eq_X_mul_conjRevN n _ (natDegree_map_le.trans hP)
    _ = _ := by rw [rhw_finite_source_crev_mapstar]


theorem rhw_finite_source_reflect_cons_B (g : ℂ) (n : ℕ) (A B : Polynomial ℂ)
    (hA : A.natDegree≤n) (hB : B.natDegree≤n) :
    (C (((Real.sqrt (1+Complex.normSq g))⁻¹:ℝ):ℂ)*(X*B+C g*A)).reflect (n+1)=
      C (((Real.sqrt (1+Complex.normSq g))⁻¹:ℝ):ℂ)*(B.reflect n+C g*(X*A.reflect n)) := by
  simp only [reflect_C_mul,Polynomial.reflect_add,rhw_finite_source_reflect_succ_X_mul n B hB,rhw_finite_source_reflect_succ_eq_X_mul n A hA]


theorem rhw_finite_source_finite_nlft_reverse (gs : List ℂ) :
    nlftSU2 gs.reverse=((nlftSU2 gs).1.map (starRingEnd ℂ),((nlftSU2 gs).2).reflect (gs.length-1)) := by
  induction gs with
  | nil => simp [nlftSU2]
  | cons g rest ih =>
    by_cases hr : rest=[]
    · subst rest
      simp [nlftSU2_singleton]
    · let A := (nlftSU2 rest).1
      let B := (nlftSU2 rest).2
      let n := rest.length-1
      let c : ℂ := (((Real.sqrt (1+Complex.normSq g))⁻¹:ℝ):ℂ)
      have hpos : 0<rest.length := by
        cases rest with
        | nil => exact (hr rfl).elim
        | cons a l => simp
      have hn : rest.length=n+1 := by dsimp only [n]; omega
      have hrev : rest.reverse≠[] := by
        intro he
        have hh := congrArg List.reverse he
        exact hr (by simpa using hh)
      have hA : A.natDegree≤n := nlftSU2_fst_natDegree_le rest
      have hB : B.natDegree≤n := nlftSU2_snd_natDegree_le rest
      have hc : (starRingEnd ℂ) c=c := Complex.conj_ofReal _
      rw [List.reverse_cons,nlftSU2_append _ _ hrev,ih,nlftSU2_singleton]
      simp only [List.length_reverse]
      change (A.map (starRingEnd ℂ)*C c-X*conjRevN n (B.reflect n)*C (c*g),
        X*conjRevN n (A.map (starRingEnd ℂ))*C (c*g)+B.reflect n*C c)=
        ((c • (A-(starRingEnd ℂ g) • (X*B))).map (starRingEnd ℂ),
          (c • (X*B+g • A)).reflect rest.length)
      rw [rhw_finite_source_crev_reflect,rhw_finite_source_crev_mapstar,hn]
      apply Prod.ext
      · simp only [smul_eq_C_mul,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_X,hc,Complex.conj_conj]
        rw [Polynomial.C_mul]
        ring
      · simp only [smul_eq_C_mul]
        rw [rhw_finite_source_reflect_cons_B g n A B hA hB,Polynomial.C_mul]
        ring


/-- Complete original frozen G589. -/
theorem rhw_finite_nlft_reverse_certificate : ∀ gs : List ℂ,
  nlftSU2 gs.reverse=((nlftSU2 gs).1.map (starRingEnd ℂ),
    ((nlftSU2 gs).2).reflect (gs.length-1)) := by
  intro gs
  exact rhw_finite_source_finite_nlft_reverse gs

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
