module

public import QuantumAlgorithmResearch.MultivarNorm.ResponsePortData
public import QuantumAlgorithmResearch.MultivarNorm.TailGradeFrames
public import QuantumAlgorithmResearch.MultivarNorm.FeedbackNode
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement

/-! # Actual coefficient-defined feedback ports

The same known numerical grade frames are used for every signal dimension,
matrix tuple, and compatible unitary completion. Flattening their column
addresses leaves each actual swap equal to a numerical matrix tensor identity.
-/

namespace QuantumAlgorithmResearch.MultivarNorm
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped Kronecker

private theorem columns_gram {R C D C' D' : Type} [Fintype R]
    (F : Matrix R C ℂ) (G : Matrix R D ℂ) (e : C' ≃ C) (f : D' ≃ D) :
    (F.submatrix id e)ᴴ * G.submatrix id f = (Fᴴ * G).submatrix e f := by
  rw [Matrix.conjTranspose_submatrix]
  simpa only [Equiv.coe_refl] using
    Matrix.submatrix_mul_equiv Fᴴ G e (Equiv.refl R) f

private theorem columns_outer {R C C' : Type} [Fintype C] [Fintype C']
    (F G : Matrix R C ℂ) (e : C' ≃ C) :
    F.submatrix id e * (G.submatrix id e)ᴴ = F * Gᴴ := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id]

private theorem columns_mul {R C C' : Type} [Fintype R]
    (A : Matrix R R ℂ) (F : Matrix R C ℂ) (e : C' ≃ C) :
    A * F.submatrix id e = (A * F).submatrix id e := by
  simpa only [Equiv.coe_refl, Matrix.submatrix_id_id] using
    Matrix.submatrix_mul_equiv A F id (Equiv.refl R) e

private theorem columns_corner {R C D C' D' : Type} [Fintype R]
    (F : Matrix R C ℂ) (A : Matrix R R ℂ) (G : Matrix R D ℂ)
    (e : C' ≃ C) (f : D' ≃ D) :
    (F.submatrix id e)ᴴ * A * G.submatrix id f =
      (Fᴴ * A * G).submatrix e f := by
  rw [Matrix.mul_assoc, columns_mul, columns_gram]
  simp only [Matrix.mul_assoc]

private theorem columns_swap {R C C' : Type} [Fintype C] [Fintype C'] [DecidableEq R]
    (F G : Matrix R C ℂ) (e : C' ≃ C) :
    feedbackFrameSwap (F.submatrix id e) (G.submatrix id e) = feedbackFrameSwap F G := by
  simp only [feedbackFrameSwap, columns_outer]

variable {X J Aux : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- The numerical sum of grade projectors fixes every actual grade frame. -/
theorem response_grade_projector_mul_frame (H : List J → EuclideanSpace ℂ X)
    (D : ℕ) (s : Fin D) :
    responseGradeProjector H D * responseGradeFrame H (s : ℕ) =
      responseGradeFrame H (s : ℕ) := by
  classical
  rw [responseGradeProjector, Matrix.sum_mul, Finset.sum_eq_single s]
  · have hs : (responseGradeFrame H (s : ℕ))ᴴ * responseGradeFrame H (s : ℕ) = 1 :=
      response_grade_frame_isometry H s
    rw [Matrix.mul_assoc, hs, Matrix.mul_one]
  · intro t _ht hts
    have hne : (t : ℕ) ≠ (s : ℕ) := fun h => hts (Fin.ext h)
    rw [Matrix.mul_assoc, response_grade_frames_cross_zero H t s hne, Matrix.mul_zero]
  · simp

omit [DecidableEq X] in
/-- All grades together define one genuine numerical orthogonal projector. -/
theorem response_grade_projector_orthogonal (H : List J → EuclideanSpace ℂ X) (D : ℕ) :
    Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.IsOrthogonalProjector (responseGradeProjector H D) := by
  constructor
  · change responseGradeProjector H D * responseGradeProjector H D = responseGradeProjector H D
    calc
      _ = responseGradeProjector H D *
          (∑ s : Fin D, responseGradeFrame H (s : ℕ) *
            (responseGradeFrame H (s : ℕ))ᴴ) := rfl
      _ = ∑ s : Fin D, responseGradeProjector H D *
          (responseGradeFrame H (s : ℕ) * (responseGradeFrame H (s : ℕ))ᴴ) := by
        rw [Matrix.mul_sum]
      _ = ∑ s : Fin D, responseGradeFrame H (s : ℕ) *
          (responseGradeFrame H (s : ℕ))ᴴ := by
        apply Finset.sum_congr rfl
        intro s _hs
        rw [← Matrix.mul_assoc, response_grade_projector_mul_frame]
      _ = responseGradeProjector H D := rfl
  · change (responseGradeProjector H D)ᴴ = responseGradeProjector H D
    simp only [responseGradeProjector, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]

/-- The numerical projector covers exactly the full response coefficient span. -/
theorem response_grade_projector_range (H : List J → EuclideanSpace ℂ X) (D : ℕ)
    (htruncate : ∀ w, D ≤ w.length → H w = 0) :
    (responseGradeProjector H D).toEuclideanLin.range = responseTail H 0 := by
  apply le_antisymm
  · rintro x ⟨v, rfl⟩
    have he : (responseGradeProjector H D).toEuclideanLin v =
        ∑ s : Fin D, (responseGradeFrame H (s : ℕ) *
          (responseGradeFrame H (s : ℕ))ᴴ).toEuclideanLin v := by
      rw [responseGradeProjector, map_sum, LinearMap.sum_apply]
    rw [he]
    apply Submodule.sum_mem
    intro s _hs
    have hmem : (responseGradeFrame H (s : ℕ) *
        (responseGradeFrame H (s : ℕ))ᴴ).toEuclideanLin v ∈
        (responseGradeFrame H (s : ℕ)).toEuclideanLin.range := by
      refine ⟨((responseGradeFrame H (s : ℕ))ᴴ).toEuclideanLin v, ?_⟩
      apply WithLp.ofLp_injective
      change responseGradeFrame H (s : ℕ) *ᵥ
        ((responseGradeFrame H (s : ℕ))ᴴ *ᵥ v.ofLp) =
        (responseGradeFrame H (s : ℕ) * (responseGradeFrame H (s : ℕ))ᴴ) *ᵥ v.ofLp
      rw [Matrix.mulVec_mulVec]
    rw [response_grade_frame_range] at hmem
    exact response_tail_antitone H (Nat.zero_le (s : ℕ)) hmem.1
  · rw [response_tail_grade_cover H D htruncate]
    apply iSup_le
    intro s
    rw [← response_grade_frame_range H (s : ℕ)]
    rintro x ⟨v, rfl⟩
    refine ⟨(responseGradeFrame H (s : ℕ)).toEuclideanLin v, ?_⟩
    apply WithLp.ofLp_injective
    change responseGradeProjector H D *ᵥ (responseGradeFrame H (s : ℕ) *ᵥ v.ofLp) =
      responseGradeFrame H (s : ℕ) *ᵥ v.ofLp
    rw [Matrix.mulVec_mulVec, response_grade_projector_mul_frame]


section Signal
variable [Fintype Aux] [DecidableEq Aux]
variable {S : Type} [Fintype S] [DecidableEq S]

private theorem tensor_mul {R C M : Type} [Fintype M]
    (F : Matrix R M ℂ) (G : Matrix M C ℂ) :
    (F ⊗ₖ (1 : Matrix S S ℂ)) * (G ⊗ₖ (1 : Matrix S S ℂ)) =
      (F * G) ⊗ₖ (1 : Matrix S S ℂ) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

omit [DecidableEq Aux] in
private theorem tensor_gram {C D : Type} (F : Matrix Aux C ℂ) (G : Matrix Aux D ℂ) :
    (F ⊗ₖ (1 : Matrix S S ℂ))ᴴ * (G ⊗ₖ (1 : Matrix S S ℂ)) =
      (Fᴴ * G) ⊗ₖ (1 : Matrix S S ℂ) := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, tensor_mul]

omit [DecidableEq X] [DecidableEq Aux] in
private theorem embedded_gram {C D : Type} (J₁ J₂ : Matrix Aux X ℂ)
    (F : Matrix X C ℂ) (G : Matrix X D ℂ) :
    (J₁ * F)ᴴ * (J₂ * G) = Fᴴ * (J₁ᴴ * J₂) * G := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

omit [DecidableEq X] [DecidableEq Aux] in
private theorem port_frame_gram (J₁ J₂ : Matrix Aux X ℂ)
    (H : List J → EuclideanSpace ℂ X) (s t : ℕ) :
    (responsePortFrame S J₁ H s)ᴴ * responsePortFrame S J₂ H t =
      (Matrix.kronecker
        ((responseGradeFrame H s)ᴴ * (J₁ᴴ * J₂) * responseGradeFrame H t)
        (1 : Matrix S S ℂ)).submatrix
        (responseSignalIndex S (responseGradeRank H s)).symm
        (responseSignalIndex S (responseGradeRank H t)).symm := by
  simp only [responsePortFrame, Matrix.kronecker]
  rw [columns_gram, tensor_gram, embedded_gram]

omit [DecidableEq Aux] in
/-- A known numerical bank preserves the grade isometry after signal lifting
and the finite column-address relabeling. -/
theorem response_port_frame_isometry (Jst : Matrix Aux X ℂ) (hJ : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Jst)
    (H : List J → EuclideanSpace ℂ X) (s : ℕ) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (responsePortFrame S Jst H s) := by
  have hJJ : Jstᴴ * Jst = 1 := hJ
  have hFF : (responseGradeFrame H s)ᴴ * responseGradeFrame H s = 1 :=
    response_grade_frame_isometry H s
  change (responsePortFrame S Jst H s)ᴴ * responsePortFrame S Jst H s = 1
  rw [port_frame_gram]
  simp only [hJJ, Matrix.mul_one, hFF, Matrix.kronecker]
  rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

omit [DecidableEq Aux] in
private theorem port_same_bank_zero (Jst : Matrix Aux X ℂ) (hJ : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Jst)
    (H : List J → EuclideanSpace ℂ X) (s t : ℕ) (hst : s ≠ t) :
    (responsePortFrame S Jst H s)ᴴ * responsePortFrame S Jst H t =
      (0 : Matrix (Fin (responseGradeRank H s * Fintype.card S))
        (Fin (responseGradeRank H t * Fintype.card S)) ℂ) := by
  have hJJ : Jstᴴ * Jst = 1 := hJ
  rw [port_frame_gram]
  simp only [hJJ, Matrix.mul_one, response_grade_frames_cross_zero H s t hst,
    Matrix.kronecker, Matrix.zero_kronecker, Matrix.submatrix_zero]
  rfl

omit [DecidableEq X] [DecidableEq Aux] in
private theorem port_cross_bank_zero (Jst Jsave : Matrix Aux X ℂ)
    (hcross : Jstᴴ * Jsave = 0) (H : List J → EuclideanSpace ℂ X) (s t : ℕ) :
    (responsePortFrame S Jst H s)ᴴ * responsePortFrame S Jsave H t =
      (0 : Matrix (Fin (responseGradeRank H s * Fintype.card S))
        (Fin (responseGradeRank H t * Fintype.card S)) ℂ) := by
  rw [port_frame_gram]
  simp only [hcross, Matrix.mul_zero, Matrix.zero_mul, Matrix.kronecker,
    Matrix.zero_kronecker, Matrix.submatrix_zero]
  rfl

omit [DecidableEq X] [DecidableEq Aux] in
private theorem port_saved_fixed (Jsave : Matrix Aux X ℂ)
    (H : List J → EuclideanSpace ℂ X) (s : ℕ)
    (W : Matrix (Aux × S) (Aux × S) ℂ)
    (hfix : W * Matrix.kronecker Jsave (1 : Matrix S S ℂ) =
      Matrix.kronecker Jsave (1 : Matrix S S ℂ)) :
    W * responsePortFrame S Jsave H s = responsePortFrame S Jsave H s := by
  have hfix' : W * (Jsave ⊗ₖ (1 : Matrix S S ℂ)) = Jsave ⊗ₖ (1 : Matrix S S ℂ) := hfix
  have hraw : W * ((Jsave * responseGradeFrame H s) ⊗ₖ (1 : Matrix S S ℂ)) =
      (Jsave * responseGradeFrame H s) ⊗ₖ (1 : Matrix S S ℂ) := by
    calc
      _ = W * ((Jsave ⊗ₖ (1 : Matrix S S ℂ)) *
          (responseGradeFrame H s ⊗ₖ (1 : Matrix S S ℂ))) := by rw [tensor_mul]
      _ = (W * (Jsave ⊗ₖ (1 : Matrix S S ℂ))) *
          (responseGradeFrame H s ⊗ₖ (1 : Matrix S S ℂ)) := by rw [Matrix.mul_assoc]
      _ = (Jsave ⊗ₖ (1 : Matrix S S ℂ)) *
          (responseGradeFrame H s ⊗ₖ (1 : Matrix S S ℂ)) := by rw [hfix']
      _ = _ := tensor_mul _ _
  simp only [responsePortFrame, Matrix.kronecker]
  rw [columns_mul, hraw]

variable [Fintype J]

omit [DecidableEq Aux] in
private theorem port_corner_zero (T : J → Matrix X X ℂ)
    (H : List J → EuclideanSpace ℂ X)
    (hrec : ∀ j w, (T j).toEuclideanLin (H w) = H (j :: w))
    (Jst : Matrix Aux X ℂ) (A : J → Matrix S S ℂ)
    (W : Matrix (Aux × S) (Aux × S) ℂ)
    (hcorner : (Matrix.kronecker Jst (1 : Matrix S S ℂ))ᴴ * W *
      Matrix.kronecker Jst (1 : Matrix S S ℂ) = ∑ j, Matrix.kronecker (T j) (A j))
    (s t : ℕ) (hst : s ≤ t) :
    (responsePortFrame S Jst H s)ᴴ * W * responsePortFrame S Jst H t =
      (0 : Matrix (Fin (responseGradeRank H s * Fintype.card S))
        (Fin (responseGradeRank H t * Fintype.card S)) ℂ) := by
  have hc : (Jst ⊗ₖ (1 : Matrix S S ℂ))ᴴ * W *
      (Jst ⊗ₖ (1 : Matrix S S ℂ)) = ∑ j, (T j ⊗ₖ A j) := hcorner
  have hfactor (r : ℕ) : (Jst * responseGradeFrame H r) ⊗ₖ (1 : Matrix S S ℂ) =
      (Jst ⊗ₖ (1 : Matrix S S ℂ)) * (responseGradeFrame H r ⊗ₖ (1 : Matrix S S ℂ)) :=
    (tensor_mul _ _).symm
  have hraw : ((Jst * responseGradeFrame H s) ⊗ₖ (1 : Matrix S S ℂ))ᴴ * W *
      ((Jst * responseGradeFrame H t) ⊗ₖ (1 : Matrix S S ℂ)) =
      (0 : Matrix (Fin (responseGradeRank H s) × S) (Fin (responseGradeRank H t) × S) ℂ) := by
    rw [hfactor s, hfactor t, Matrix.conjTranspose_mul]
    calc
      _ = (responseGradeFrame H s ⊗ₖ (1 : Matrix S S ℂ))ᴴ *
          ((Jst ⊗ₖ (1 : Matrix S S ℂ))ᴴ * W * (Jst ⊗ₖ (1 : Matrix S S ℂ))) *
          (responseGradeFrame H t ⊗ₖ (1 : Matrix S S ℂ)) := by
        simp only [Matrix.mul_assoc]
      _ = (responseGradeFrame H s ⊗ₖ (1 : Matrix S S ℂ))ᴴ *
          (∑ j, (T j ⊗ₖ A j)) *
          (responseGradeFrame H t ⊗ₖ (1 : Matrix S S ℂ)) := by rw [hc]
      _ = 0 := response_grade_joint_zero T H hrec S A s t hst
  simp only [responsePortFrame, Matrix.kronecker]
  rw [columns_corner, hraw]
  rfl

omit [DecidableEq Aux] in
/-- Source-selected internal blocks, not assumed triangular corners, supply the
entire ordered-port geometry for every compatible completion. -/
theorem response_feedback_ports_ordered (T : J → Matrix X X ℂ)
    (H : List J → EuclideanSpace ℂ X) (D : ℕ)
    (hrec : ∀ j w, (T j).toEuclideanLin (H w) = H (j :: w))
    (Jst Jsave : Matrix Aux X ℂ) (hJst : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Jst) (hJsave : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Jsave)
    (hcross : Jstᴴ * Jsave = 0) (A : J → Matrix S S ℂ)
    (W : Matrix (Aux × S) (Aux × S) ℂ)
    (hfix : W * Matrix.kronecker Jsave (1 : Matrix S S ℂ) =
      Matrix.kronecker Jsave (1 : Matrix S S ℂ))
    (hcorner : (Matrix.kronecker Jst (1 : Matrix S S ℂ))ᴴ * W *
      Matrix.kronecker Jst (1 : Matrix S S ℂ) = ∑ j, Matrix.kronecker (T j) (A j)) :
    OrderedFeedbackPorts W (responseFeedbackPorts S Jst Jsave H D) := by
  have hreverse : Jsaveᴴ * Jst = 0 := by
    have h := congrArg Matrix.conjTranspose hcross
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using h
  constructor
  · intro p hp
    rw [responseFeedbackPorts, List.mem_ofFn] at hp
    obtain ⟨s, rfl⟩ := hp
    exact ⟨response_port_frame_isometry Jst hJst H s,
      response_port_frame_isometry Jsave hJsave H s,
      port_cross_bank_zero Jst Jsave hcross H s s,
      port_saved_fixed Jsave H s W hfix,
      port_corner_zero T H hrec Jst A W hcorner s s le_rfl⟩
  · rw [responseFeedbackPorts, List.pairwise_ofFn]
    intro s t hst
    have hne : (s : ℕ) ≠ (t : ℕ) := ne_of_lt hst
    exact ⟨port_same_bank_zero Jst hJst H s t hne,
      port_same_bank_zero Jsave hJsave H s t hne,
      port_cross_bank_zero Jst Jsave hcross H s t,
      port_cross_bank_zero Jsave Jst hreverse H s t,
      port_corner_zero T H hrec Jst A W hcorner s t hst.le⟩

end Signal


section PortOutputs
variable [Fintype Aux] [DecidableEq Aux]
variable {S : Type} [Fintype S] [DecidableEq S]

omit [Fintype S] in
private theorem tensor_sum {I R C : Type} [Fintype I] (F : I → Matrix R C ℂ) :
    (∑ i, F i) ⊗ₖ (1 : Matrix S S ℂ) = ∑ i, F i ⊗ₖ (1 : Matrix S S ℂ) := by
  ext ⟨r,s⟩ ⟨c,t⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

omit [DecidableEq X] [Fintype Aux] [DecidableEq Aux] in
private theorem port_frame_outer (Jst : Matrix Aux X ℂ)
    (H : List J → EuclideanSpace ℂ X) (s : ℕ) :
    responsePortFrame S Jst H s * (responsePortFrame S Jst H s)ᴴ =
      Matrix.kronecker
        (Jst * (responseGradeFrame H s * (responseGradeFrame H s)ᴴ) * Jstᴴ)
        (1 : Matrix S S ℂ) := by
  simp only [responsePortFrame, Matrix.kronecker]
  rw [columns_outer, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    tensor_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [Fintype Aux] in
private theorem tensor_swap {C : Type} [Fintype C] (F G : Matrix Aux C ℂ) :
    feedbackFrameSwap (F ⊗ₖ (1 : Matrix S S ℂ)) (G ⊗ₖ (1 : Matrix S S ℂ)) =
      feedbackFrameSwap F G ⊗ₖ (1 : Matrix S S ℂ) := by
  have hone : (1 : Matrix (Aux × S) (Aux × S) ℂ) =
      (1 : Matrix Aux Aux ℂ) ⊗ₖ (1 : Matrix S S ℂ) := Matrix.one_kronecker_one.symm
  unfold feedbackFrameSwap
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, tensor_mul]
  rw [hone]
  ext ⟨a,s⟩ ⟨b,t⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, sub_mul, add_mul]

omit [DecidableEq X] [Fintype Aux] in
/-- Flattened active/saved addresses leave the real gate numerical tensor I. -/
theorem response_feedback_port_swap (Jst Jsave : Matrix Aux X ℂ)
    (H : List J → EuclideanSpace ℂ X) (s : ℕ) :
    feedbackFrameSwap (responseFeedbackPort S Jst Jsave H s).active
      (responseFeedbackPort S Jst Jsave H s).saved =
      Matrix.kronecker (feedbackFrameSwap (Jst * responseGradeFrame H s)
        (Jsave * responseGradeFrame H s)) (1 : Matrix S S ℂ) := by
  simp only [responseFeedbackPort, responsePortFrame, Matrix.kronecker]
  rw [columns_swap, tensor_swap]

omit [DecidableEq X] [Fintype Aux] [DecidableEq Aux] in
/-- Saved channels have exactly response-rank times signal dimension. -/
theorem response_feedback_ports_rank (Jst Jsave : Matrix Aux X ℂ)
    (H : List J → EuclideanSpace ℂ X) (D : ℕ)
    (htruncate : ∀ w, D ≤ w.length → H w = 0) :
    ((responseFeedbackPorts S Jst Jsave H D).map (fun p => p.rank)).sum =
      Module.finrank ℂ (responseTail H 0) * Fintype.card S := by
  simp only [responseFeedbackPorts, List.map_ofFn, List.sum_ofFn, responseFeedbackPort]
  change (∑ s : Fin D, responseGradeRank H (s : ℕ) * Fintype.card S) =
    Module.finrank ℂ (responseTail H 0) * Fintype.card S
  rw [← Finset.sum_mul, response_grade_total_rank H D htruncate]

omit [DecidableEq X] [Fintype Aux] [DecidableEq Aux] in
/-- The actual full-space internal projector is the lifted known tail projector. -/
theorem response_feedback_active_projector (Jst Jsave : Matrix Aux X ℂ)
    (H : List J → EuclideanSpace ℂ X) (D : ℕ) :
    feedbackActiveProjector (responseFeedbackPorts S Jst Jsave H D) =
      Matrix.kronecker (Jst * responseGradeProjector H D * Jstᴴ) (1 : Matrix S S ℂ) := by
  simp only [feedbackActiveProjector, responseFeedbackPorts, List.map_ofFn, List.sum_ofFn,
    responseFeedbackPort]
  change (∑ s : Fin D, responsePortFrame S Jst H (s : ℕ) *
      (responsePortFrame S Jst H (s : ℕ))ᴴ) =
    Matrix.kronecker (Jst * responseGradeProjector H D * Jstᴴ) (1 : Matrix S S ℂ)
  simp_rw [port_frame_outer]
  rw [responseGradeProjector, Matrix.mul_sum, Matrix.sum_mul]
  exact (tensor_sum (S := S) (fun s : Fin D =>
    Jst * (responseGradeFrame H (s : ℕ) * (responseGradeFrame H (s : ℕ))ᴴ) * Jstᴴ)).symm

end PortOutputs

variable [Fintype Aux] [DecidableEq Aux] [Fintype J]

/-- G23: the same coefficient-defined numerical banks give genuine ordered
ports for every signal size, joint matrix tuple and compatible macro completion.
The zero corners, projector coverage and signal-local swap are conclusions. -/
theorem response_feedback_ports (T : J → Matrix X X ℂ)
    (H : List J → EuclideanSpace ℂ X) (D : ℕ) (Jst Jsave : Matrix Aux X ℂ)
    (hrec : ∀ j w, (T j).toEuclideanLin (H w) = H (j :: w))
    (htruncate : ∀ w, D ≤ w.length → H w = 0)
    (hJst : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Jst) (hJsave : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Jsave) (hcross : Jstᴴ * Jsave = 0) :
    Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.IsOrthogonalProjector (responseGradeProjector H D) ∧
    (responseGradeProjector H D).toEuclideanLin.range = responseTail H 0 ∧
    (∀ (S : Type) [Fintype S] [DecidableEq S] (A : J → Matrix S S ℂ)
      (W : Matrix (Aux × S) (Aux × S) ℂ),
      W ∈ Matrix.unitaryGroup (Aux × S) ℂ →
      W * Matrix.kronecker Jsave (1 : Matrix S S ℂ) =
        Matrix.kronecker Jsave (1 : Matrix S S ℂ) →
      (Matrix.kronecker Jst (1 : Matrix S S ℂ))ᴴ * W *
        Matrix.kronecker Jst (1 : Matrix S S ℂ) = ∑ j, Matrix.kronecker (T j) (A j) →
      let ps := responseFeedbackPorts S Jst Jsave H D
      OrderedFeedbackPorts W ps ∧ ps.length = D ∧
      (ps.map (fun p => p.rank)).sum =
        Module.finrank ℂ (responseTail H 0) * Fintype.card S ∧
      feedbackActiveProjector ps =
        Matrix.kronecker (Jst * responseGradeProjector H D * Jstᴴ) (1 : Matrix S S ℂ) ∧
      (∀ s : Fin D,
        feedbackFrameSwap (responseFeedbackPort S Jst Jsave H (s : ℕ)).active
          (responseFeedbackPort S Jst Jsave H (s : ℕ)).saved =
        Matrix.kronecker (feedbackFrameSwap (Jst * responseGradeFrame H (s : ℕ))
          (Jsave * responseGradeFrame H (s : ℕ))) (1 : Matrix S S ℂ))) := by
  refine ⟨response_grade_projector_orthogonal H D,
    response_grade_projector_range H D htruncate, ?_⟩
  intro S _ _ A W _hW hfix hcorner
  refine ⟨response_feedback_ports_ordered T H D hrec Jst Jsave hJst hJsave hcross A W hfix hcorner,
    ?_, response_feedback_ports_rank Jst Jsave H D htruncate,
    response_feedback_active_projector Jst Jsave H D, ?_⟩
  · simp only [responseFeedbackPorts, List.length_ofFn]
  · intro s
    exact response_feedback_port_swap Jst Jsave H s

end QuantumAlgorithmResearch.MultivarNorm
