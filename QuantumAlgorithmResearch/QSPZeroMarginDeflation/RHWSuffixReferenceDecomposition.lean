import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWSuffixReferenceNormalization
import Qatlib.Concepts.NativeNumerics.NlfftPipeline.NonlinearFourierSU2
open Qatlib.Concepts.NativeNumerics.NlfftPipeline
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- Complete original frozen G580. The prefix/tail are actual take/drop of the
returned list, including the empty-prefix case, not unknown factorization data. -/
theorem rhw_actual_suffix_decomposition_certificate : ∀ (d : ℕ) (β : Fin (2*d+1) → ℂ) (R : Polynomial ℂ),
  strictRatioOuterSpec β R → ∀ k : ℕ, k≤d →
  let j := d+k
  let Q := rhwSuffixReferenceFactor β R
  let P := generalFloorInput β
  let L := rhwSuffixReferencePrefix d k β R
  let S := rhwSuffixReferenceTail d k β R
  (j=0 → L=(1,0) ∧ S=(Q,P)) ∧
  (0<j → (Q,P)=(L.1*S.1-X*conjRevN (j-1) L.2*S.2,
    X*conjRevN (j-1) L.1*S.2+L.2*S.1)) ∧
  Q.coeff 0=L.1.coeff 0*S.1.coeff 0 := by
  intro d β R hR k hk
  let j := d+k
  let gs := rhwSuffixReferenceGammas d β R
  let Q := rhwSuffixReferenceFactor β R
  let P := generalFloorInput β
  have hfull : nlftSU2 gs=(Q,P) := (rhw_original_reference_run_certificate d β R hR).2.1
  have hlen : gs.length=2*d+1 := rhw_suffix_gamma_length d β R
  have htake : (gs.take j).length=j := by
    rw [List.length_take,hlen]
    dsimp only [j]
    omega
  refine ⟨?_,?_,?_⟩
  · intro hj
    change j=0 at hj
    constructor
    · change nlftSU2 (gs.take j)=(1,0)
      rw [hj,List.take_zero]
      rfl
    · change nlftSU2 (gs.drop j)=(Q,P)
      rw [hj,List.drop_zero]
      exact hfull
  · intro hj
    have hne : gs.take j≠[] := by
      intro he
      rw [he,List.length_nil] at htake
      omega
    change (Q,P)=((nlftSU2 (gs.take j)).1*(nlftSU2 (gs.drop j)).1-
      X*conjRevN (j-1) (nlftSU2 (gs.take j)).2*(nlftSU2 (gs.drop j)).2,
      X*conjRevN (j-1) (nlftSU2 (gs.take j)).1*(nlftSU2 (gs.drop j)).2+
      (nlftSU2 (gs.take j)).2*(nlftSU2 (gs.drop j)).1)
    calc
      _ = nlftSU2 gs := hfull.symm
      _ = nlftSU2 (gs.take j++gs.drop j) := by rw [List.take_append_drop]
      _ = _ := by simpa only [htake] using nlftSU2_append (gs.take j) (gs.drop j) hne
  · change Q.coeff 0=(nlftSU2 (gs.take j)).1.coeff 0*(nlftSU2 (gs.drop j)).1.coeff 0
    rw [nlftSU2_fst_coeff_zero,nlftSU2_fst_coeff_zero,←Complex.ofReal_mul,
      ←List.prod_append,←List.map_append,List.take_append_drop]
    have hc : (nlftSU2 gs).1.coeff 0=Q.coeff 0 := congrArg (fun x => x.1.coeff 0) hfull
    rw [nlftSU2_fst_coeff_zero] at hc
    exact hc.symm

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
