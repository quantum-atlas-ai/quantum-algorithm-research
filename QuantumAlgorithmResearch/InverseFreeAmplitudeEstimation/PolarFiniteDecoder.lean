import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PolarPhaseInverse
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # Total finite-net decoding of the observed polar phases

The finite table depends only on the known precision. Its fixed enumeration
makes ties deterministic. The decoder reads only the known root and observed
phase vector; all records, including inaccurate ones, have an output. This is
an exact finite-table construction in the query-only model, with no claim of
uniform polynomial classical time or table-size optimality.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix Set
open scoped Classical BigOperators Matrix.Norms.L2Operator

private theorem exists_polar_net (h : ℝ) (hh : 0 < h) :
    ∃ f : Finset (EuclideanSpace ℝ (Fin 3)), f.Nonempty ∧
      (∀ x ∈ f, ‖x‖ ≤ 1/8) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ 1/8 → ∃ w ∈ f, ‖w-x‖ ≤ h) := by
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1/8)
  obtain ⟨t,htK,htfin,hcover⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1/8)).finite_cover_balls hh
  refine ⟨insert 0 htfin.toFinset,⟨0,Finset.mem_insert_self _ _⟩,?_,?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · norm_num
    · have hmem := htK (by simpa using hx)
      simpa only [Metric.mem_closedBall,dist_zero_right] using hmem
  · intro x hx
    have hxK : x ∈ K := by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hx
    have hmem := hcover hxK
    simp only [Set.mem_iUnion,Metric.mem_ball] at hmem
    obtain ⟨w,hwt,hwx⟩ := hmem
    refine ⟨w,Finset.mem_insert_of_mem (by simpa using hwt),?_⟩
    simpa only [dist_eq_norm,norm_sub_rev] using hwx.le

noncomputable def polarNet (h : ℝ) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  if hh : 0 < h then Classical.choose (exists_polar_net h hh) else {0}

theorem polar_net_nonempty (h : ℝ) : (polarNet h).Nonempty := by
  by_cases hh : 0 < h
  · rw [polarNet,dif_pos hh]
    exact (Classical.choose_spec (exists_polar_net h hh)).1
  · rw [polarNet,dif_neg hh]
    exact Finset.singleton_nonempty _

theorem polar_net_mem_bound (h : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (hx : x ∈ polarNet h) : ‖x‖ ≤ 1/8 := by
  by_cases hh : 0 < h
  · rw [polarNet,dif_pos hh] at hx
    exact (Classical.choose_spec (exists_polar_net h hh)).2.1 x hx
  · rw [polarNet,dif_neg hh,Finset.mem_singleton] at hx
    rw [hx]
    norm_num

theorem polar_net_cover (h : ℝ) (hh : 0 < h) (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ ≤ 1/8) :
    ∃ w ∈ polarNet h, ‖w-x‖ ≤ h := by
  rw [polarNet,dif_pos hh]
  exact (Classical.choose_spec (exists_polar_net h hh)).2.2 x hx

theorem polar_net_card_pos (h : ℝ) : 0 < (polarNet h).card :=
  Finset.card_pos.mpr (polar_net_nonempty h)

noncomputable def polarNetPoint (h : ℝ) (i : Fin (polarNet h).card) : EuclideanSpace ℝ (Fin 3) :=
  ((polarNet h).equivFin.symm i).val

theorem polar_net_point_mem (h : ℝ) (i : Fin (polarNet h).card) : polarNetPoint h i ∈ polarNet h :=
  ((polarNet h).equivFin.symm i).property

theorem polar_net_point_bound (h : ℝ) (i : Fin (polarNet h).card) : ‖polarNetPoint h i‖ ≤ 1/8 :=
  polar_net_mem_bound h _ (polar_net_point_mem h i)

theorem polar_net_point_cover (h : ℝ) (hh : 0 < h) (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ ≤ 1/8) :
    ∃ i : Fin (polarNet h).card, ‖polarNetPoint h i-x‖ ≤ h := by
  obtain ⟨w,hw,hd⟩ := polar_net_cover h hh x hx
  refine ⟨(polarNet h).equivFin ⟨w,hw⟩,?_⟩
  simpa only [polarNetPoint,Equiv.symm_apply_apply] using hd

noncomputable def polarDecoderObjective (T : Operator 2) (theta : EuclideanSpace ℝ (Fin 3))
    (h : ℝ) (i : Fin (polarNet h).card) : ℝ := ‖polarPhaseMap T (polarNetPoint h i)-theta‖

noncomputable def polarDecoderMinima (T : Operator 2) (theta : EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    Finset (Fin (polarNet h).card) :=
  Finset.univ.filter (fun i => ∀ j, polarDecoderObjective T theta h i ≤ polarDecoderObjective T theta h j)

theorem polar_decoder_minima_nonempty (T : Operator 2) (theta : EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    (polarDecoderMinima T theta h).Nonempty := by
  letI : Nonempty (Fin (polarNet h).card) := ⟨⟨0,polar_net_card_pos h⟩⟩
  obtain ⟨i,_,hmin⟩ := Finset.exists_min_image Finset.univ (polarDecoderObjective T theta h) Finset.univ_nonempty
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j => hmin j (Finset.mem_univ _)⟩⟩

noncomputable def polarDecoderIndex (T : Operator 2) (theta : EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    Fin (polarNet h).card := (polarDecoderMinima T theta h).min' (polar_decoder_minima_nonempty T theta h)

noncomputable def polarFiniteCoordinate (T : Operator 2) (theta : EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    EuclideanSpace ℝ (Fin 3) := polarNetPoint h (polarDecoderIndex T theta h)

noncomputable def polarFiniteDecoder (T : Operator 2) (theta : EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    Operator 2 := polarCoordinateUnitary (polarFiniteCoordinate T theta h)*T

/-- Every input has a domain-valid first argmin, including completely inaccurate data. -/
theorem polar_finite_decoder_total (T : Operator 2) (theta : EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    ‖polarFiniteCoordinate T theta h‖ ≤ 1/8 ∧
    (∀ i : Fin (polarNet h).card,
      ‖polarPhaseMap T (polarFiniteCoordinate T theta h)-theta‖ ≤
        ‖polarPhaseMap T (polarNetPoint h i)-theta‖) ∧
    (∀ i : Fin (polarNet h).card,
      ‖polarPhaseMap T (polarNetPoint h i)-theta‖ =
        ‖polarPhaseMap T (polarFiniteCoordinate T theta h)-theta‖ →
      polarDecoderIndex T theta h ≤ i) := by
  have hmem : polarDecoderIndex T theta h ∈ polarDecoderMinima T theta h :=
    Finset.min'_mem _ _
  have hmin := (Finset.mem_filter.mp hmem).2
  refine ⟨polar_net_point_bound _ _,hmin,?_⟩
  intro i he
  apply Finset.min'_le
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  intro j
  exact he.trans_le (hmin j)

/-- The actual fixed finite net and first argmin recover the matrix with the frozen error budget. -/
theorem polar_finite_decoder_accuracy (S T : Operator 2)
    (hS : S.IsHermitian) (hT : T.IsHermitian)
    (hs : ‖S-1‖ ≤ 1/64) (ht : ‖T-1‖ ≤ 1/64)
    (x theta : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ ≤ 1/8)
    (h sigma nu : ℝ) (hh : 0 < h) (_hsigma : 0 ≤ sigma) (_hnu : 0 ≤ nu)
    (hroot : ‖S-T‖ ≤ sigma) (hphase : ‖theta-polarPhaseMap S x‖ ≤ nu) :
    ‖polarFiniteDecoder T theta h-polarCoordinateUnitary x*S‖ ≤
      (5/2)*h+10*sigma+2*nu := by
  let y := polarFiniteCoordinate T theta h
  obtain ⟨i,hi⟩ := polar_net_point_cover h hh x hx
  have hw := polar_net_point_bound h i
  have hy := (polar_finite_decoder_total T theta h).1
  have hopt := (polar_finite_decoder_total T theta h).2.1 i
  have hnear := (polar_phase_local_bilipschitz T hT ht (polarNetPoint h i) x hw hx).2
  have hnear' : ‖polarPhaseMap T (polarNetPoint h i)-polarPhaseMap T x‖ ≤ (5/2)*h :=
    hnear.trans (mul_le_mul_of_nonneg_left hi (by norm_num))
  have hTS : ‖T-S‖ ≤ sigma := by simpa only [norm_sub_rev] using hroot
  have hpert : ‖polarPhaseMap T x-polarPhaseMap S x‖ ≤ 5*sigma :=
    (polar_phase_root_perturbation T S hT hS ht hs x hx).trans
      (mul_le_mul_of_nonneg_left hTS (by norm_num))
  have hphase' : ‖polarPhaseMap S x-theta‖ ≤ nu := by simpa only [norm_sub_rev] using hphase
  have htri1 : ‖polarPhaseMap T (polarNetPoint h i)-theta‖ ≤
      ‖polarPhaseMap T (polarNetPoint h i)-polarPhaseMap T x‖+‖polarPhaseMap T x-theta‖ := by
    simpa only [dist_eq_norm] using dist_triangle (polarPhaseMap T (polarNetPoint h i)) (polarPhaseMap T x) theta
  have htri2 : ‖polarPhaseMap T x-theta‖ ≤
      ‖polarPhaseMap T x-polarPhaseMap S x‖+‖polarPhaseMap S x-theta‖ := by
    simpa only [dist_eq_norm] using dist_triangle (polarPhaseMap T x) (polarPhaseMap S x) theta
  have htri3 : ‖polarPhaseMap T y-polarPhaseMap S x‖ ≤
      ‖polarPhaseMap T y-theta‖+‖theta-polarPhaseMap S x‖ := by
    simpa only [dist_eq_norm] using dist_triangle (polarPhaseMap T y) theta (polarPhaseMap S x)
  have hinv := polar_phase_matrix_inverse T S hT hS ht hs y x hy hx
  change ‖polarCoordinateUnitary y*T-polarCoordinateUnitary x*S‖ ≤ _
  exact hinv.trans (by dsimp only [y] at *; linarith)

theorem polar_finite_coordinate_nonpos (T : Operator 2) (theta : EuclideanSpace ℝ (Fin 3))
    (h : ℝ) (hh : h ≤ 0) : polarFiniteCoordinate T theta h=0 := by
  have hm := polar_net_point_mem h (polarDecoderIndex T theta h)
  rw [polarNet,dif_neg (not_lt.mpr hh),Finset.mem_singleton] at hm
  exact hm

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
