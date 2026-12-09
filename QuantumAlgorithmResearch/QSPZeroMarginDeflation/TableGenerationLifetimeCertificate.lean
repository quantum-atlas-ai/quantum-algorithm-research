import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableGenerationLifetimePipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem table_generation_degree_peak (d t : ℕ) (input : GaussianDyadicArray d) :
    let s := t+5
    let k := gramCauchyDegreeGrid d s
    let v := s+(d+1).size+2
    let A := k+s+v+16
    (tableGenerationRetainedRun d t input).peak ≤
      2*gaussianArrayPayload input+(2:ℕ)^20*2^k*A+(2:ℕ)^92*A^4 := by
  let s := t+5
  let k := gramCauchyDegreeGrid d s
  let v := s+(d+1).size+2
  let A := k+s+v+16
  let L := gaussianArrayPayload input
  let p := (gramCauchyDegreePlan d t).value
  let source := gaussianBinarySourceArray d p.first input
  have hp : p = gramCauchyDegreePlanValues d t := (gram_cauchy_degree_plan_values d t).2.1
  have hk : p.k = k := by rw [hp]; rfl
  have hs : p.s = s := by rw [hp]; rfl
  have hv : p.v = v := by rw [hp]; rfl
  have he : p.exponent = p.last+p.k := by rw [hp]; rfl
  have henv : p.first ≤ 32*A ∧ p.log ≤ 32*A ∧ p.half ≤ 32*A ∧ p.last ≤ 32*A := by
    rw [hp]; exact gaussian_optimized_precision_envelope k s v
  have hA : 16 ≤ A := by dsimp only [A]; omega
  have hKA : p.k+16 ≤ A := by rw [hk]; dsimp only [A]; omega
  have hS : p.s ≤ A := by rw [hs]; dsimp only [A]; omega
  have hV : p.v ≤ A := by rw [hv]; dsimp only [A]; omega
  have hK : p.k ≤ A := by omega
  have hE : p.exponent ≤ 33*A := by rw [he]; omega
  have hwords := table_generation_plan_words_envelope p A hS hK hV henv.1 henv.2.1 henv.2.2.1 henv.2.2.2 hE hA
  have how := gaussian_outer_setup_words_bound p
  have houter : gaussianOuterSetupWords (gaussianOuterSetupScan p).value ≤ 1024*A := by
    apply how.trans; omega
  have hfit : d+1 ≤ 2^k := by
    have h := (gram_cauchy_degree_grid_size d s).2.1
    change 2*d < 2^k at h; omega
  have hds : (d+1).size ≤ k+1 := by simpa only [Nat.size_pow] using Nat.size_le_size hfit
  have hdsA : (d+1).size ≤ A := by dsimp only [A]; omega
  have hpN : 2*(d+1)*p.first ≤ 64*2^k*A := by
    have h := Nat.mul_le_mul hfit henv.1
    nlinarith only [h]
  have hsource := gaussian_fft_context_source_bound d p.first input
  change gaussianVectorFootprint source.values ≤ L+2*(d+1)*p.first+(d+1).size+1 at hsource
  have hraw : input.precision.size+gaussianVectorFootprint input.coefficients = L+(d+1).size+1 := by
    dsimp only [L,gaussianArrayPayload,gaussianVectorFootprint]; omega
  have hn : A ≤ 2^k*A := Nat.le_mul_of_pos_left A (by positivity)
  have hprep := table_generation_prepared_peak d p source.values A hA hKA henv.1 henv.2.1 henv.2.2.1 henv.2.2.2
  have hN : (2 : ℕ)^p.k = 2^k := congrArg (fun n : ℕ => (2 : ℕ)^n) hk
  rw [hN] at hprep
  change input.precision.size+gaussianVectorFootprint input.coefficients+
    (generalFloorPreparedTableGenerationRun d p source.values).peak ≤ _
  rw [hraw]
  change _ ≤ 2*L+(2:ℕ)^20*2^k*A+(2:ℕ)^92*A^4
  nlinarith only [hprep,hsource,hwords,houter,hpN,hdsA,hn,hA,Nat.zero_le (A^4)]

theorem table_generation_retained_certificate : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let L := gaussianArrayPayload input
  let actual := tableGenerationRetainedRun d t input
  let w := actual.previous
  let run := w.previous
  let r := run.previous
  let a := r.2.2.value
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
  actual.previous = tableExpRetainedRun d t input ∧
  actual.peak ≤ 2 * L + (2 : ℕ) ^ 20 * 2 ^ k * A + (2 : ℕ) ^ 92 * A ^ 4 ∧
  w.ledger.retainedCharge ≤ (2 : ℕ) ^ 112 * (L ^ 2 + 2 ^ k * A ^ 7) ∧
  w.ledger.retainedCharge ≤ (2 : ℕ) ^ 132 * (L ^ 2 + (d + 1) *
    (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2) * A ^ 7) ∧
  run.expScalarPeak ≤ (2 : ℕ) ^ 72 * A ^ 4 ∧
  r.1.2.2.expScalarPeak ≤ (2 : ℕ) ^ 100 * A ^ 6 ∧
  input.precision.size + gaussianVectorFootprint input.coefficients +
    r.1.2.2.previous.previous.previous.previous.fftSetupWordPeak ≤
      2 * L + (2 : ℕ) ^ 20 * 2 ^ k * A + (2 : ℕ) ^ 32 * A ^ 2 + 1024 * A ∧
  q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  (∀ i : Fin (d + 1), a.coefficients[i.val].1.natAbs.size ≤ a.precision + 2 ∧
    a.coefficients[i.val].2.natAbs.size ≤ a.precision + 2)

 := by
  intro d t input hd hP
  have he := table_generation_retained_previous d t input
  refine ⟨he,table_generation_degree_peak d t input,?_⟩
  rw [he]
  exact table_exp_retained_certificate d t input hd hP

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
