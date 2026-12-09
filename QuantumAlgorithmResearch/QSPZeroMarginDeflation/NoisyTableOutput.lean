import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyTableExp
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! # The actual returned noisy-input complement against the original P

The returned/sealed coefficient array is fixed before compatible true inputs.
Exact extraction and the new fourth-FFT theorem are connected to the existing
true-coefficient degree-grid analytic reference and generic residual kernel.
No observed-word unit bound or accurate output/reference callback is assumed.
Returned word widths and structural coverage are not whole bit/space/phase fees.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
noncomputable section
open Polynomial Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- A structural view of this table execution, not a separately run producer. -/
theorem table_exp_retained_exp_stages (d t : ℕ) (input : GaussianDyadicArray d) :
    tableExpRetainedStages d t input=gramCauchyDegreeExpStages d t input := by
  change (let r := (gramCauchyDegreeTableExpRun d t input).previous.1
    let view := r.2.2.previous.previous.previous.previous
    view.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages)=_
  rw [table_exp_output_previous]
  rfl

/-- The actual extracted and sealed array encodes this same stage output. -/
theorem table_exp_retained_output_input (d t : ℕ) (input : GaussianDyadicArray d) :
    let w := tableExpRetainedRun d t input
    gaussianArrayInput w.previous.previous.2.2.value=(tableExpRetainedStages d t input).output := by
  dsimp only
  change gaussianArrayInput (gramCauchyDegreeTableExpRun d t input).previous.2.2.value=_
  rw [table_exp_output_previous,degree_exp_output_input,table_exp_retained_exp_stages]

/-- No new rounding occurs in extraction/sealing. Reads use the actual fourth
vector and paid exponent; the paid grid-fit proof excludes fallback reads. -/
theorem table_exp_retained_output_decode (d t : ℕ) (input : GaussianDyadicArray d) :
    let p := (gramCauchyDegreePlan d t).value
    let w := tableExpRetainedRun d t input
    let a := w.previous.previous.2.2.value
    let stages := tableExpRetainedStages d t input
    ∀ i : Fin (d+1), gaussianDyadicDecode (gaussianArrayInput a) i=
      gaussianScalarDecode p.exponent stages.fourth.binary.run.values[(Fin.ofNat (2^p.k) i.val).val] := by
  dsimp only
  rw [table_exp_retained_output_input]
  intro i
  rw [table_exp_retained_stages_value]
  rfl

/-- The analytic reference is constructed from TRUE coefficients in the proof.
It is not a caller-supplied factor or an executed numerical output. -/
theorem table_exp_noisy_coefficients (d t : ℕ) (input : GaussianDyadicArray d)
    (P : Polynomial ℂ) (δ : ℝ) (hδ : 0≤δ) (hdegree : P.natDegree≤d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1)
    (hnoise : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ)
    (hbudget : δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7)) :
    let p := (gramCauchyDegreePlan d t).value
    let w := tableExpRetainedRun d t input
    let a := w.previous.previous.2.2.value
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
    let Q := generalFloorOutput (fun i : Fin (d+1) => P.coeff i.val) (1/(2:ℝ)^p.s) p.k
    q.natDegree≤d ∧
      (∑ i : Fin (d+1), ‖Q.coeff i.val-gaussianDyadicDecode (gaussianArrayInput a) i‖)≤
        (d+1:ℕ)/(2:ℝ)^(p.v+p.k) := by
  dsimp only
  let p := (gramCauchyDegreePlan d t).value
  let w := tableExpRetainedRun d t input
  let a := w.previous.previous.2.2.value
  let stages := tableExpRetainedStages d t input
  let pt : Fin (d+1) → ℂ := fun i => P.coeff i.val
  let Q := generalFloorOutput pt (1/(2:ℝ)^p.s) p.k
  have hpoly : generalFloorInput pt=P := general_floor_input_of_coefficients d P hdegree
  have hpt : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput pt).eval z‖≤1 := by simpa only [hpoly] using hP
  obtain ⟨_hsetup,_hvalues,_hfourth,_hlast,_hexponent,_hcoverage,hfourier⟩ :=
    table_exp_noisy_exp_fourier d t input P δ hδ hdegree hP hnoise hbudget
  have he (i : Fin (d+1)) : ‖Q.coeff i.val-gaussianDyadicDecode (gaussianArrayInput a) i‖≤1/(2:ℝ)^(p.v+p.k) := by
    have hh := (hfourier (Fin.ofNat (2^p.k) i.val)).2
    rw [general_floor_unscaled_coefficients d p.k p.s pt (degree_exp_grid_fit d t) hpt] at hh
    have hdecode : gaussianDyadicDecode (gaussianArrayInput a) i=
      gaussianScalarDecode p.exponent stages.fourth.binary.run.values[(Fin.ofNat (2^p.k) i.val).val] :=
        table_exp_retained_output_decode d t input i
    rw [←hdecode,norm_sub_rev] at hh
    rw [show Q.coeff i.val=(generalFloorRun pt (1/(2:ℝ)^p.s) p.k).coefficients
      (Fin.ofNat (2^p.k) i.val) from general_floor_output_coeff d p.k pt _ i]
    exact hh
  refine ⟨laurentCoefficientPolynomial_degree _,?_⟩
  calc
    _ ≤ ∑ _i : Fin (d+1), 1/(2:ℝ)^(p.v+p.k) := Finset.sum_le_sum (fun i _ => he i)
    _ = _ := by simp [div_eq_mul_inv,p]

/-- SAME returned array, original unscaled P residual and Bool Gram guarantee.
The explicit strong source-noise budget replaces, not silently deletes, the
old observed-unit-norm applicability restriction. Numerical fee/space bounds,
canonical/root/phase outputs and acquisition/query rates remain separate. -/
theorem table_exp_noisy_output (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0<d) :
    let p := (gramCauchyDegreePlan d t).value
    let w := tableExpRetainedRun d t input
    let a := w.previous.previous.2.2.value
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
    (w.previous=gramCauchyDegreeTableExpRun d t input ∧
      w.ledger=degreeRetainedScanRun d t input ∧ w.ledger.previous=w.previous.previous) ∧
    (w.entries.length=17 ∧ w.entries.sum=w.ledger.retainedCharge ∧
      (∀ c ∈ w.entries, c≤w.ledger.retainedCharge) ∧ w.ledger.selectedCharge≤w.ledger.retainedCharge) ∧
    ∀ (P : Polynomial ℂ) (δ : ℝ), 0≤δ → P.natDegree≤d →
      (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1) →
      (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ →
      δ≤1/(2:ℝ)^(p.s+p.log+7) →
      q.natDegree≤d ∧
      (∀ z : ℂ, ‖z‖=1 → circleResidual P q z≤1/(2:ℝ)^t ∧
        ‖(circleCompletion P q z)ᴴ*circleCompletion P q z-1‖≤1/(2:ℝ)^t) ∧
      (∀ i : Fin (d+1), a.coefficients[i.val].1.natAbs.size≤a.precision+2 ∧
        a.coefficients[i.val].2.natAbs.size≤a.precision+2) := by
  dsimp only
  refine ⟨table_exp_retained_records d t input,table_exp_retained_coverage d t input,?_⟩
  intro P δ hδ hdegree hP hnoise hbudget
  let p := (gramCauchyDegreePlan d t).value
  let w := tableExpRetainedRun d t input
  let a := w.previous.previous.2.2.value
  let pt : Fin (d+1) → ℂ := fun i => P.coeff i.val
  let Q := generalFloorOutput pt (1/(2:ℝ)^p.s) p.k
  have hpoly : generalFloorInput pt=P := general_floor_input_of_coefficients d P hdegree
  have hpt : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput pt).eval z‖≤1 := by simpa only [hpoly] using hP
  have hs : p.s=t+5 := by dsimp only [p];rw [(gram_cauchy_degree_plan_values d t).2.1];rfl
  have hk : p.k=gramCauchyDegreeGrid d p.s := by dsimp only [p];rw [(gram_cauchy_degree_plan_values d t).2.1];rfl
  have hv : p.v=p.s+(d+1).size+2 := by dsimp only [p];rw [(gram_cauchy_degree_plan_values d t).2.1];rfl
  have hs5 : 5≤p.s := by omega
  have hQ := gram_cauchy_degree_grid_reference d p.s pt hd hs5 hpt
  rw [←hk] at hQ
  have hout := table_exp_noisy_coefficients d t input P δ hδ hdegree hP hnoise hbudget
  have hpow : (32:ℝ)≤2^p.s := by
    simpa only [show (2:ℝ)^5=32 by norm_num] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hs5
  have hε : 16/(2:ℝ)^p.s<1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hdist : (∑ i : Fin (d+1), ‖Q.coeff i.val-gaussianDyadicDecode (gaussianArrayInput a) i‖)≤
      (16/(2:ℝ)^p.s)/64 := by
    apply hout.2.trans
    rw [hv]
    exact gaussian_integer_output_budget d p.k p.s
  have herr := general_output_rounding_residual d P Q (gaussianDyadicDecode (gaussianArrayInput a))
    (16/(2:ℝ)^p.s) (by positivity) hε hQ.1
    (by
      intro z hz
      have he := (hQ.2 z hz).1
      rw [hpoly] at he
      change circleResidual P Q z≤2/(2:ℝ)^p.s at he
      simpa only [show (16/(2:ℝ)^p.s)/2=8/(2:ℝ)^p.s by ring] using
        he.trans (div_le_div_of_nonneg_right (by norm_num : (2:ℝ)≤8) (by positivity)))
    hdist
  have hfinal : 16/(2:ℝ)^p.s≤1/(2:ℝ)^t := by
    calc
      _ = (1/2:ℝ)/(2:ℝ)^t := by rw [hs,pow_add];norm_num;ring
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  refine ⟨hout.1,fun z hz => ⟨((herr z hz).1).trans hfinal,((herr z hz).2).trans hfinal⟩,?_⟩
  intro i
  have hi := gaussian_output_numerators_of_residual d (gaussianArrayInput a) P
    (fun z hz => ((herr z hz).1).trans hε.le) i
  exact hi.2.2

end
end QuantumAlgorithmResearch.QSPZeroMarginDeflation
