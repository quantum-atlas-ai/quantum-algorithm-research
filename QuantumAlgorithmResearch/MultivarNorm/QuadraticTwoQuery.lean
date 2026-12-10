module

public import Qatlib.Concepts.BlockEncoding.Postselection
public import QuantumAlgorithmResearch.MultivarNorm.QuadraticTwoQueryData
public import QuantumAlgorithmResearch.MultivarNorm.QuadraticCertificate
public import QuantumAlgorithmResearch.MultivarNorm.QuadraticBinomialNorm
public import QuantumAlgorithmResearch.MultivarNorm.QuadraticWeightedNorm
public import QuantumAlgorithmResearch.MultivarNorm.TwoQueryRoute
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
public import Qatlib.Foundations.PureStateMath.Tensor
public import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
public import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Sharp mixed transformation in two original forward queries

The sixteen-dimensional auxiliary consists of the original eight raw ports and
one failure bit. The second numerical gate explicitly prepares the input.
All numerical gates are fixed before the signal and arbitrary raw completion.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix Qatlib
open scoped Kronecker Matrix.Norms.L2Operator

private theorem route_row_bound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a^2+b^2 ≤ 1) (x y : ℂ) :
    ‖(a : ℂ)*x+(b : ℂ)*y‖^2 ≤ ‖x‖^2+‖y‖^2 := by
  have ht := norm_add_le ((a : ℂ)*x) ((b : ℂ)*y)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ha, abs_of_nonneg hb] at ht
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ a*‖x‖+b*‖y‖)).2 ht
  have hc := sq_nonneg (a*‖y‖-b*‖x‖)
  have hbudget := mul_nonneg (sub_nonneg.mpr hab)
    (add_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖y‖))
  nlinarith

theorem quadratic_route_port_contraction (a b : ℝ) (lam mu : ℂ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a^2+b^2 ≤ 1) :
    ‖quadraticRoutePortContraction a b lam mu‖ ≤ 1 := by
  apply l2_opNorm_le_of_mulVec_le zero_le_one
  intro v
  simp only [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hrow := route_row_bound a b ha hb hab (v (Sum.inl 0)) (v (Sum.inl 2))
  have he : quadraticUnitPhase lam * (a : ℂ) * v (Sum.inl 0) +
      quadraticUnitPhase lam * (b : ℂ) * v (Sum.inl 2) =
      quadraticUnitPhase lam * ((a : ℂ) * v (Sum.inl 0) + (b : ℂ) * v (Sum.inl 2)) := by ring
  simp [norm_toEuclidean_fromVec_sq, Matrix.mulVec, dotProduct, quadraticRoutePortContraction,
    Fintype.sum_sum_type, Fin.sum_univ_succ, Matrix.cons_val_two, he,
    quadratic_unit_phase_norm]
  nlinarith [sq_nonneg ‖v (Sum.inr ())‖]

theorem quadratic_route_port_input_isometry (c d : ℝ) (hn : c^2+d^2=1) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (quadraticRoutePortInput c d) := by
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry
  ext i j
  have hc := congrArg (fun x : ℝ => (x : ℂ)) hn
  simpa [quadraticRoutePortInput, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_sum_type, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.one_apply,
    pow_two] using hc

theorem quadratic_route_port_output {S : Type} [Fintype S] [DecidableEq S]
    (a b c d : ℝ) (lam mu : ℂ) (A : Bool → Matrix S S ℂ) :
    (quadraticRoutePortInput 1 0 ⊗ₖ (1 : Matrix S S ℂ))ᴴ * packingJointBlock quadraticF A *
      (quadraticRoutePortContraction a b lam mu ⊗ₖ (1 : Matrix S S ℂ)) *
      packingJointBlock quadraticF A * (quadraticRoutePortInput c d ⊗ₖ (1 : Matrix S S ℂ)) =
    (1 : Matrix Unit Unit ℂ) ⊗ₖ
      ((((2*d*a+c*b : ℝ) : ℂ) * quadraticUnitPhase lam) • (A false * A true) +
       (((2*c : ℝ) : ℂ) * quadraticUnitPhase mu) • (A true * A false)) := by
  ext ⟨u,i⟩ ⟨v,j⟩
  cases u; cases v
  simp [quadraticRoutePortInput, quadraticRoutePortContraction, packingJointBlock, quadraticF,
    Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Fintype.sum_sum_type, Fin.sum_univ_succ,
    Matrix.cons_val_two, Matrix.one_apply, Finset.mul_sum, Finset.sum_mul]
  simp only [add_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem quadratic_route_port_prepare_unitary (c d : ℝ) (hn : c^2+d^2=1) :
    quadraticRoutePortPrepare c d ∈ Matrix.unitaryGroup QuadraticPort ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  have hs : (c : ℂ)^2+(d : ℂ)^2=1 := by exact_mod_cast hn
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · fin_cases i <;> fin_cases j <;>
      simp [quadraticRoutePortPrepare, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_succ, Matrix.cons_val_two] <;>
      ring_nf <;> simpa [add_comm] using hs
  · simp [quadraticRoutePortPrepare, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [quadraticRoutePortPrepare, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [quadraticRoutePortPrepare, Matrix.mul_apply, Fintype.sum_sum_type]

theorem quadratic_route_port_prepare_column (c d : ℝ) :
    quadraticRoutePortPrepare c d * quadraticRoutePortInput 1 0 = quadraticRoutePortInput c d := by
  ext i u
  rcases i with i|i
  · fin_cases i <;> simp [quadraticRoutePortPrepare, quadraticRoutePortInput, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_succ, Matrix.cons_val_two]
  · simp [quadraticRoutePortPrepare, quadraticRoutePortInput, Matrix.mul_apply,
      Fintype.sum_sum_type]

theorem quadratic_route_contraction (a b : ℝ) (lam mu : ℂ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a^2+b^2 ≤ 1) :
    ‖quadraticRouteContraction a b lam mu‖ ≤ 1 := by
  have hF := isometry_norm_le quadratic_frame_isometry
  have hM := quadratic_route_port_contraction a b lam mu ha hb hab
  have hFt : ‖quadraticFrameᴴ‖ ≤ 1 := by
    simpa only [Matrix.l2_opNorm_conjTranspose] using hF
  calc
    _ ≤ ‖quadraticFrame * quadraticRoutePortContraction a b lam mu‖ * ‖quadraticFrameᴴ‖ :=
      Matrix.l2_opNorm_mul _ _
    _ ≤ (‖quadraticFrame‖ * ‖quadraticRoutePortContraction a b lam mu‖) * ‖quadraticFrameᴴ‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1*1)*1 := by gcongr
    _ = 1 := by norm_num

theorem quadratic_route_input_isometry (c d : ℝ) (hn : c^2+d^2=1) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (quadraticRouteInput c d) := by
  have hF : quadraticFrameᴴ * quadraticFrame = 1 := quadratic_frame_isometry
  have hR : (quadraticRoutePortInput c d)ᴴ * quadraticRoutePortInput c d = 1 := quadratic_route_port_input_isometry c d hn
  change (quadraticFrame * quadraticRoutePortInput c d)ᴴ * (quadraticFrame * quadraticRoutePortInput c d) = 1
  calc
    _ = (quadraticRoutePortInput c d)ᴴ * (quadraticFrameᴴ * quadraticFrame) * quadraticRoutePortInput c d := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hF, Matrix.mul_one, hR]

theorem quadratic_route_prepare_unitary (c d : ℝ) (hn : c^2+d^2=1) :
    quadraticRoutePrepare c d ∈ Matrix.unitaryGroup QuadraticAux ℂ :=
  one_query_copy_unitary _ (quadratic_route_port_prepare_unitary c d hn)

theorem quadratic_route_prepare_column (c d : ℝ) :
    quadraticRoutePrepare c d * quadraticRouteInput 1 0 = quadraticRouteInput c d := by
  simp only [quadraticRoutePrepare, quadraticRouteInput, quadraticFrame,
    one_query_clean_mul, Matrix.one_mul]
  rw [one_query_copy_clean, quadratic_route_port_prepare_column]

theorem quadratic_route_signal_mul {X Y Z S : Type} [Fintype Y] [Fintype S] [DecidableEq S]
    (A : Matrix X Y ℂ) (B : Matrix Y Z ℂ) :
    (A ⊗ₖ (1 : Matrix S S ℂ)) * (B ⊗ₖ (1 : Matrix S S ℂ)) =
    (A*B) ⊗ₖ (1 : Matrix S S ℂ) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem quadratic_route_raw_output {S : Type} [Fintype S] [DecidableEq S]
    (a b c d : ℝ) (lam mu : ℂ) (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ)
    (hspec : (quadraticFrame ⊗ₖ (1 : Matrix S S ℂ))ᴴ * U *
      (quadraticFrame ⊗ₖ (1 : Matrix S S ℂ)) = packingJointBlock quadraticF A) :
    (quadraticRouteInput 1 0 ⊗ₖ (1 : Matrix S S ℂ))ᴴ * U *
      (quadraticRouteContraction a b lam mu ⊗ₖ (1 : Matrix S S ℂ)) * U *
      (quadraticRouteInput c d ⊗ₖ (1 : Matrix S S ℂ)) =
    (1 : Matrix Unit Unit ℂ) ⊗ₖ
      ((((2*d*a+c*b : ℝ) : ℂ) * quadraticUnitPhase lam) • (A false * A true) +
       (((2*c : ℝ) : ℂ) * quadraticUnitPhase mu) • (A true * A false)) := by
  calc
    _ = (quadraticRoutePortInput 1 0 ⊗ₖ (1 : Matrix S S ℂ))ᴴ *
        ((quadraticFrame ⊗ₖ (1 : Matrix S S ℂ))ᴴ * U *
          (quadraticFrame ⊗ₖ (1 : Matrix S S ℂ))) *
        (quadraticRoutePortContraction a b lam mu ⊗ₖ (1 : Matrix S S ℂ)) *
        ((quadraticFrame ⊗ₖ (1 : Matrix S S ℂ))ᴴ * U *
          (quadraticFrame ⊗ₖ (1 : Matrix S S ℂ))) *
        (quadraticRoutePortInput c d ⊗ₖ (1 : Matrix S S ℂ)) := by
      simp only [quadraticRouteInput, quadraticRouteContraction, ← quadratic_route_signal_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, Matrix.mul_assoc]
    _ = _ := by rw [hspec]; exact quadratic_route_port_output a b c d lam mu A

theorem quadratic_route_scalar_parameters (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    let v := Real.sqrt (1-t^2)
    let h := Real.sqrt (1+3*t^2)
    0 < h ∧ 0 ≤ v ∧ v^2+t^2=1 ∧
    (2*t/h)^2+(v/h)^2=1 ∧
    2*(v/h)*v+(2*t/h)*t=2/h := by
  dsimp
  set v := Real.sqrt (1-t^2)
  set h := Real.sqrt (1+3*t^2)
  have hv : v^2=1-t^2 := Real.sq_sqrt (by nlinarith)
  have hh : 0 < h := Real.sqrt_pos.mpr (by positivity)
  have hh2 : h^2=1+3*t^2 := Real.sq_sqrt (by positivity)
  refine ⟨hh, Real.sqrt_nonneg _, by linarith, ?_, ?_⟩
  · field_simp
    nlinarith
  · field_simp
    nlinarith

theorem quadratic_route_sharp_scale (a b : ℝ) (ha : 0 < a) :
    Real.sqrt (4*a^2+3*b^2)/4 =
      a * Real.sqrt (1+3*(b/(2*a))^2)/2 := by
  have he : 4*a^2+3*b^2=(2*a)^2*(1+3*(b/(2*a))^2) := by
    field_simp
    ring
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2*a)]
  ring

theorem quadratic_route_phase_ratio (z : ℂ) (f : ℝ) :
    (((‖z‖ / f : ℝ) : ℂ) * quadraticUnitPhase z) = (f : ℂ)⁻¹*z := by
  rw [Complex.ofReal_div, div_eq_mul_inv]
  calc
    _ = (f : ℂ)⁻¹ * ((‖z‖ : ℂ) * quadraticUnitPhase z) := by ring
    _ = _ := by rw [quadratic_unit_phase_factor]

theorem quadratic_route_low_coefficients (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hba : b ≤ 2*a) :
    let t := b/(2*a)
    let v := Real.sqrt (1-t^2)
    let h := Real.sqrt (1+3*t^2)
    let f := Real.sqrt (4*a^2+3*b^2)/4
    0 ≤ v ∧ 0 ≤ t ∧ v^2+t^2 ≤ 1 ∧
    (2*t/h)^2+(v/h)^2=1 ∧
    2*(v/h)*v+(2*t/h)*t=a/f ∧ 2*(2*t/h)=b/f := by
  dsimp
  let t := b/(2*a)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]
    exact (div_le_one (by positivity)).2 hba
  have hp := quadratic_route_scalar_parameters t ht ht1
  dsimp only at hp
  let h := Real.sqrt (1+3*t^2)
  have hh : 0 < h := hp.1
  have hf := quadratic_route_sharp_scale a b ha
  refine ⟨hp.2.1,ht,hp.2.2.1.le,hp.2.2.2.1,?_,?_⟩
  · change 2*(Real.sqrt (1-t^2)/h)*Real.sqrt (1-t^2)+(2*t/h)*t = _
    rw [hp.2.2.2.2, hf]
    change 2/h = a/(a*h/2)
    field_simp
  · rw [hf]
    change 2*(2*t/h)=b/(a*h/2)
    dsimp [t]
    field_simp

theorem quadratic_route_high_coefficients (a b : ℝ) (ha : 0 ≤ a) (hba : 2*a < b) :
    0 ≤ 2*a/b ∧ (2*a/b)^2 ≤ 1 ∧ 2*a/b=a/(b/2) ∧ (2 : ℝ)=b/(b/2) := by
  have hb : 0 < b := by linarith
  have hn : 0 ≤ 2*a/b := by positivity
  have hu : 2*a/b ≤ 1 := (div_le_one hb).2 hba.le
  refine ⟨hn,by nlinarith,?_,?_⟩ <;> field_simp

theorem quadratic_route_parameters_valid (lam mu : ℂ) (hF : 0 < quadraticMixedBound lam mu) :
    let p := quadraticRouteParameters lam mu
    0 ≤ p.a ∧ 0 ≤ p.b ∧ p.a^2+p.b^2 ≤ 1 ∧ p.c^2+p.d^2=1 ∧
    (((2*p.d*p.a+p.c*p.b : ℝ) : ℂ) * quadraticUnitPhase lam) =
      (quadraticMixedBound lam mu : ℂ)⁻¹*lam ∧
    (((2*p.c : ℝ) : ℂ) * quadraticUnitPhase mu) =
      (quadraticMixedBound lam mu : ℂ)⁻¹*mu := by
  by_cases hb : ‖mu‖ ≤ 2*‖lam‖
  · have ha : 0 < ‖lam‖ := by
      by_contra hn
      have ha0 : ‖lam‖=0 := le_antisymm (le_of_not_gt hn) (norm_nonneg _)
      have hb0 : ‖mu‖=0 := le_antisymm (by simpa [ha0] using hb) (norm_nonneg _)
      simp [quadraticMixedBound, ha0, hb0] at hF
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ :=
      quadratic_route_low_coefficients ‖lam‖ ‖mu‖ ha (norm_nonneg _) hb
    simp only [quadraticRouteParameters, if_pos hb]
    refine ⟨h1,h2,h3,h4,?_,?_⟩
    · rw [h5]
      simpa only [quadraticMixedBound, if_pos hb] using
        quadratic_route_phase_ratio lam (Real.sqrt (4*‖lam‖^2+3*‖mu‖^2)/4)
    · rw [h6]
      simpa only [quadraticMixedBound, if_pos hb] using
        quadratic_route_phase_ratio mu (Real.sqrt (4*‖lam‖^2+3*‖mu‖^2)/4)
  · obtain ⟨h1,h2,h3,h4⟩ := quadratic_route_high_coefficients ‖lam‖ ‖mu‖ (norm_nonneg _) (lt_of_not_ge hb)
    simp only [quadraticRouteParameters, if_neg hb]
    refine ⟨by norm_num,h1,by simpa using h2,by norm_num,?_,?_⟩
    · simp only [mul_zero, zero_add, one_mul]
      rw [h3]
      simpa only [quadraticMixedBound, if_neg hb] using quadratic_route_phase_ratio lam (‖mu‖/2)
    · rw [mul_one, h4]
      simpa only [quadraticMixedBound, if_neg hb] using quadratic_route_phase_ratio mu (‖mu‖/2)

theorem quadratic_route_raw_exact {S : Type} [Fintype S] [DecidableEq S]
    (lam mu : ℂ) (hF : 0 < quadraticMixedBound lam mu)
    (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ)
    (hspec : (quadraticFrame ⊗ₖ (1 : Matrix S S ℂ))ᴴ * U *
      (quadraticFrame ⊗ₖ (1 : Matrix S S ℂ)) = packingJointBlock quadraticF A) :
    let p := quadraticRouteParameters lam mu
    (quadraticRouteInput 1 0 ⊗ₖ (1 : Matrix S S ℂ))ᴴ * U *
      (quadraticRouteContraction p.a p.b lam mu ⊗ₖ (1 : Matrix S S ℂ)) * U *
      (quadraticRouteInput p.c p.d ⊗ₖ (1 : Matrix S S ℂ)) =
    (1 : Matrix Unit Unit ℂ) ⊗ₖ
      ((quadraticMixedBound lam mu : ℂ)⁻¹ •
        (lam • (A false * A true)+mu • (A true * A false))) := by
  have hp := quadratic_route_parameters_valid lam mu hF
  dsimp only at hp ⊢
  rw [quadratic_route_raw_output _ _ _ _ lam mu A U hspec, hp.2.2.2.2.1, hp.2.2.2.2.2]
  simp only [smul_add, smul_smul]

theorem quadratic_two_query_circuit (lam mu : ℂ) (hF : 0 < quadraticMixedBound lam mu) :
    ∃ D P : Matrix (QuadraticAux ⊕ QuadraticAux) (QuadraticAux ⊕ QuadraticAux) ℂ,
    D ∈ unitaryGroup (QuadraticAux ⊕ QuadraticAux) ℂ ∧
    P ∈ unitaryGroup (QuadraticAux ⊕ QuadraticAux) ℂ ∧
    Fintype.card (QuadraticAux ⊕ QuadraticAux)=16 ∧
    ∀ (S : Type) [Fintype S] [DecidableEq S]
      (A : Bool → Matrix S S ℂ)
      (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ),
    U ∈ unitaryGroup (QuadraticAux × S) ℂ →
    (quadraticFrame ⊗ₖ (1 : Matrix S S ℂ))ᴴ * U *
      (quadraticFrame ⊗ₖ (1 : Matrix S S ℂ)) = packingJointBlock quadraticF A →
    WellFormedAdjointCircuit (quadraticTwoQueryWord (S := S) D P) ∧
    ForwardOnly (quadraticTwoQueryWord (S := S) D P) ∧
    adjointQueryCount (quadraticTwoQueryWord (S := S) D P)=2 ∧
    adjointGateCount (quadraticTwoQueryWord (S := S) D P)=2 ∧
    ProjectedUnitaryEncoding
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ ((quadraticMixedBound lam mu : ℂ)⁻¹ •
        (lam • (A false * A true)+mu • (A true * A false))))
      (evaluate (oneQuerySignalRaw U) (quadraticTwoQueryWord D P))
      (oneQuerySignalFrame (quadraticRouteInput 1 0)) (oneQuerySignalFrame (quadraticRouteInput 1 0)) := by
  let p := quadraticRouteParameters lam mu
  have hp := quadratic_route_parameters_valid lam mu hF
  have hL := quadratic_route_input_isometry 1 0 (by norm_num)
  have hR := quadratic_route_input_isometry p.c p.d hp.2.2.2.1
  have hM := quadratic_route_contraction p.a p.b lam mu hp.1 hp.2.1 hp.2.2.1
  obtain ⟨D,hD,_,hroute⟩ := two_query_route QuadraticAux Unit Unit
    (quadraticRouteContraction p.a p.b lam mu) (quadraticRouteInput 1 0) (quadraticRouteInput p.c p.d) hM hL hR
  let P := oneQueryCopy (quadraticRoutePrepare p.c p.d)
  have hP : P ∈ unitaryGroup (QuadraticAux ⊕ QuadraticAux) ℂ :=
    one_query_copy_unitary _ (quadratic_route_prepare_unitary p.c p.d hp.2.2.2.1)
  refine ⟨D,P,hD,hP,by decide,?_⟩
  intro S _ _ A U hU hspec
  have hw : WellFormedAdjointCircuit (quadraticTwoQueryWord (S := S) D P) := by
    simp only [quadraticTwoQueryWord, Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.forward_cons_iff,
      Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.gate_cons_iff, Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.nil, and_true]
    exact ⟨tensorGate_unitary hD (unitaryGroup S ℂ).one_mem,
      tensorGate_unitary hP (unitaryGroup S ℂ).one_mem⟩
  have he := (hroute S U hU).2.2.2.2
  have hprep : (P ⊗ₖ (1 : Matrix S S ℂ)) *
      oneQuerySignalFrame (S := S) (quadraticRouteInput 1 0) =
      oneQuerySignalFrame (S := S) (quadraticRouteInput p.c p.d) := by
    simp only [oneQuerySignalFrame, quadratic_route_signal_mul]
    rw [show P * oneQueryClean (quadraticRouteInput 1 0) =
      oneQueryClean (quadraticRouteInput p.c p.d) from by
        dsimp only [P]
        rw [one_query_copy_clean, quadratic_route_prepare_column]]
  have hev : evaluate (oneQuerySignalRaw U) (quadraticTwoQueryWord D P) =
      evaluate (oneQuerySignalRaw U) (twoQueryRouteWord D) * (P ⊗ₖ (1 : Matrix S S ℂ)) := by
    simp [quadraticTwoQueryWord, twoQueryRouteWord, evaluate, instructionMatrix, Matrix.mul_assoc]
  refine ⟨hw,by simp [quadraticTwoQueryWord, ForwardOnly],
    by simp [quadraticTwoQueryWord, adjointQueryCount],by simp [quadraticTwoQueryWord, adjointGateCount],
    ⟨hw.evaluate_unitary (oneQuerySignalRaw_unitary hU),
      oneQuerySignalFrame_isometry hL,oneQuerySignalFrame_isometry hL,?_⟩⟩
  calc
    _ = compress (oneQuerySignalFrame (quadraticRouteInput 1 0))
        (evaluate (oneQuerySignalRaw U) (twoQueryRouteWord D))
        (oneQuerySignalFrame (quadraticRouteInput p.c p.d)) := by
      rw [compress, hev]
      simp only [Matrix.mul_assoc]
      rw [hprep]
      simp only [compress, Matrix.mul_assoc]
    _ = _ := by
      rw [he.encoded]
      exact quadratic_route_raw_exact lam mu hF A U hspec


/-- The same constructed word has the actual Born branch and correct kernel behavior. -/
theorem quadratic_two_query_filter (lam mu : ℂ) (hF : 0 < quadraticMixedBound lam mu) :
    ∃ D P : Matrix (QuadraticAux ⊕ QuadraticAux) (QuadraticAux ⊕ QuadraticAux) ℂ,
    D ∈ unitaryGroup (QuadraticAux ⊕ QuadraticAux) ℂ ∧
    P ∈ unitaryGroup (QuadraticAux ⊕ QuadraticAux) ℂ ∧
    Fintype.card (QuadraticAux ⊕ QuadraticAux)=16 ∧
    ∀ (S : Type) [Fintype S] [DecidableEq S]
      (A : Bool → Matrix S S ℂ) (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ),
    U ∈ unitaryGroup (QuadraticAux × S) ℂ →
    (quadraticFrame ⊗ₖ (1 : Matrix S S ℂ))ᴴ * U *
      (quadraticFrame ⊗ₖ (1 : Matrix S S ℂ)) = packingJointBlock quadraticF A →
    let W := evaluate (oneQuerySignalRaw U) (quadraticTwoQueryWord D P)
    let E := oneQuerySignalFrame (S := S) (quadraticRouteInput 1 0)
    let T := (1 : Matrix Unit Unit ℂ) ⊗ₖ ((quadraticMixedBound lam mu : ℂ)⁻¹ •
        (lam • (A false * A true)+mu • (A true * A false)))
    WellFormedAdjointCircuit (quadraticTwoQueryWord (S := S) D P) ∧
    ForwardOnly (quadraticTwoQueryWord (S := S) D P) ∧
    adjointQueryCount (quadraticTwoQueryWord (S := S) D P)=2 ∧
    adjointGateCount (quadraticTwoQueryWord (S := S) D P)=2 ∧
    ProjectedUnitaryEncoding T W E E ∧
    ∀ ψ : Qatlib.Foundations.PureStateMath.QState (Unit × S),
      postselectionVector W E E ψ = T *ᵥ ψ ∧
      postselectionProbability W E E ψ = ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (T *ᵥ ψ)‖^2 ∧
      postselectionOutput W E E ψ = ConditionalState (T *ᵥ ψ) ∧
      (Qatlib.Foundations.PureStateMath.Normalized ψ → postselectionProbability W E E ψ ∈ Set.Icc (0 : ℝ) 1) ∧
      (T *ᵥ ψ=0 → postselectionProbability W E E ψ=0 ∧ postselectionOutput W E E ψ=none) := by
  obtain ⟨D,P,hD,hP,hcard,h⟩ := quadratic_two_query_circuit lam mu hF
  refine ⟨D,P,hD,hP,hcard,?_⟩
  intro S _ _ A U hU hspec
  have hc := h S A U hU hspec
  have he := hc.2.2.2.2
  dsimp only
  refine ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,he,?_⟩
  intro ψ
  have hv : postselectionVector
      (evaluate (oneQuerySignalRaw U) (quadraticTwoQueryWord D P))
      (oneQuerySignalFrame (quadraticRouteInput 1 0))
      (oneQuerySignalFrame (quadraticRouteInput 1 0)) ψ =
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ ((quadraticMixedBound lam mu : ℂ)⁻¹ •
        (lam • (A false * A true)+mu • (A true * A false)))) *ᵥ ψ := by
    simp only [postselectionVector, he.encoded]
  refine ⟨hv,?_,?_,?_,?_⟩
  · rw [postselectionProbability_eq_norm_sq he.left_isometry, hv]
  · simp only [postselectionOutput, hv]
  · intro hψ
    exact postselectionProbability_mem_Icc he.unitary he.left_isometry he.right_isometry hψ
  · intro hz
    constructor
    · rw [postselectionProbability_eq_norm_sq he.left_isometry, hv, hz]
      simp [Qatlib.Concepts.BlockEncoding.Postselection.stateVector]
    · rw [postselectionOutput, hv, hz]
      simp [ConditionalState, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb]

end QuantumAlgorithmResearch.MultivarNorm
