import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonOffsetClusters
set_option autoImplicit false
set_option warningAsError true
namespace Qatlib.Tests.PoissonOffsetClustersRegression
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

example (m s : ℝ) (hm : m ≤ 1) (hc : 0 ≤ m+(1-m)*s) (t : ℂ) :
    |poissonOffsetValue m t-(m+(1-m)*s)| ≤ (1-m)*‖t-(s:ℂ)‖ :=
  poisson_offset_value_error m s hm hc t

example (alpha beta epsilon rho : ℝ)
    (ha : 0<alpha) (hab : alpha<beta) (hb : beta<1)
    (he : 0<epsilon) (hr : 0≤rho)
    (hsep : 2*epsilon ≤ (1-(alpha+beta)/2)*rho)
    (hwidth : 5*((1-(alpha+beta)/2)*rho) ≤ 2*(beta-alpha)) :
    let m := (alpha+beta)/2
    (∀ t : ℂ, ‖t-(-rho:ℂ)‖≤rho/4 →
      alpha≤poissonOffsetValue m t ∧ poissonOffsetValue m t≤beta ∧
      ∀ report : ℝ, |report-poissonOffsetValue m t|≤epsilon → report<m) ∧
    (∀ t : ℂ, ‖t-(rho:ℂ)‖≤rho/4 →
      alpha≤poissonOffsetValue m t ∧ poissonOffsetValue m t≤beta ∧
      ∀ report : ℝ, |report-poissonOffsetValue m t|≤epsilon → m<report) :=
  poisson_offset_promise_clusters alpha beta epsilon rho ha hab hb he hr hsep hwidth

example : poissonOffsetValue (1/2) (-1/4:ℂ) = 3/8 := by
  norm_num [poissonOffsetValue, Complex.norm_def, Complex.normSq_apply]
example : poissonOffsetValue (1/2) (1/4:ℂ) = 5/8 := by
  norm_num [poissonOffsetValue, Complex.norm_def, Complex.normSq_apply]

-- A genuinely complex good point lies at the edge of its allowed disk.
example (report : ℝ)
    (h : |report-poissonOffsetValue (1/2) ((1/4:ℂ)+Complex.I/16)|≤1/20) :
    (1/2:ℝ)<report := by
  have hc := poisson_offset_promise_clusters (1/4) (3/4) (1/20) (1/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num at hc
  apply (hc.2 _ ?_).2.2 report h
  norm_num [norm_div]

#print axioms poisson_offset_value_error
#print axioms poisson_offset_promise_clusters
end Qatlib.Tests.PoissonOffsetClustersRegression
