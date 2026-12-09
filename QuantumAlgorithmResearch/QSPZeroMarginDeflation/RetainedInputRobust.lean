import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableExpRetained
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyLocatorGapFamily
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! # One retained finite-word output for a ball of compatible original inputs

Execution still reads ONLY the finite word input and t. True P and noise delta
are later proof benchmarks, not execution arguments. The old seventeen-term
selected ledger and its distinct peak/footprint scopes are unchanged. The
observed-word norm premise is separate from the true-P norm promise; it is
derived, rather than assumed, for the actual compact gap-family input below.
No true root, canonical/signed output, complete bit/live or phase claim follows.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
noncomputable section
open Polynomial Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- Sharp noise transport for two independently unit-bounded values. -/
theorem retained_input_norm_square_error (u v : ℂ) (δ : ℝ) (hδ : 0≤δ)
    (hu : ‖u‖≤1) (hv : ‖v‖≤1) (he : ‖u-v‖≤δ) : |‖u‖^2-‖v‖^2|≤2*δ := by
  have hid : ‖u‖^2-‖v‖^2=(‖u‖-‖v‖)*(‖u‖+‖v‖) := by ring
  rw [hid,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v))]
  calc
    _ ≤ δ*(‖u‖+‖v‖) := mul_le_mul_of_nonneg_right
      ((abs_norm_sub_norm_le u v).trans he) (add_nonneg (norm_nonneg u) (norm_nonneg v))
    _ ≤ δ*2 := mul_le_mul_of_nonneg_left (by linarith) hδ
    _ = 2*δ := by ring

/-- The actual retained run and complete existing selected certificate precede
ALL compatible true inputs. No output accuracy certificate is a caller input. -/
theorem table_exp_retained_input_robust (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0<d)
    (hword : ∀ z : ℂ, ‖z‖=1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1) :
    let s := t+5
    let k := gramCauchyDegreeGrid d s
    let v := s+(d+1).size+2
    let A := k+s+v+16
    let L := gaussianArrayPayload input
    let w := tableExpRetainedRun d t input
    let run := w.previous
    let r := run.previous
    let a := r.2.2.value
    let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
    (w.previous=gramCauchyDegreeTableExpRun d t input ∧ w.ledger=degreeRetainedScanRun d t input ∧
      w.ledger.previous=w.previous.previous) ∧
    (w.entries.length=17 ∧ w.entries.sum=w.ledger.retainedCharge ∧
      (∀ c ∈ w.entries, c≤w.ledger.retainedCharge) ∧ w.ledger.selectedCharge≤w.ledger.retainedCharge) ∧
    (w.ledger.retainedCharge≤(2:ℕ)^112*(L^2+2^k*A^7) ∧
      w.ledger.retainedCharge≤(2:ℕ)^132*(L^2+(d+1)*(3*(d+1).size+s+4)*2^((s+1)/2)*A^7) ∧
      run.expScalarPeak≤(2:ℕ)^72*A^4 ∧ r.1.2.2.expScalarPeak≤(2:ℕ)^100*A^6 ∧
      input.precision.size+gaussianVectorFootprint input.coefficients+
        r.1.2.2.previous.previous.previous.previous.fftSetupWordPeak≤
          2*L+(2:ℕ)^20*2^k*A+(2:ℕ)^32*A^2+1024*A ∧
      q.natDegree≤d ∧
      (∀ z : ℂ, ‖z‖=1 → circleResidual p q z≤1/(2:ℝ)^t ∧
        ‖(circleCompletion p q z)ᴴ*circleCompletion p q z-1‖≤1/(2:ℝ)^t) ∧
      (∀ i : Fin (d+1), a.coefficients[i.val].1.natAbs.size≤a.precision+2 ∧
        a.coefficients[i.val].2.natAbs.size≤a.precision+2)) ∧
    ∀ (δ : ℝ), 0≤δ → ∀ (P : Polynomial ℂ), P.natDegree≤d →
      (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1) →
      (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ →
      ∀ z : ℂ, ‖z‖=1 → circleResidual P q z≤1/(2:ℝ)^t+2*δ ∧
        ‖(circleCompletion P q z)ᴴ*circleCompletion P q z-1‖≤1/(2:ℝ)^t+2*δ := by
  dsimp only
  have hc := table_exp_retained_certificate d t input hd hword
  refine ⟨table_exp_retained_records d t input,table_exp_retained_coverage d t input,hc,?_⟩
  intro δ hδ P hdegree hP hnoise z hz
  let pw := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let a := (tableExpRetainedRun d t input).previous.previous.2.2.value
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
  have heval : ‖P.eval z-pw.eval z‖≤δ := by
    have he := general_input_circle_error d (fun i : Fin (d+1) => P.coeff i.val)
      (gaussianDyadicDecode (gaussianArrayInput input)) z hz
    rw [general_floor_input_of_coefficients d P hdegree] at he
    exact he.trans hnoise
  have hs := retained_input_norm_square_error (P.eval z) (pw.eval z) δ hδ (hP z hz) (hword z hz) heval
  have hres : circleResidual P q z≤1/(2:ℝ)^t+2*δ := by
    have hw := (hc.2.2.2.2.2.2.1 z hz).1
    have ht := circle_residual_input_transport P pw q z
    rw [abs_sub_comm] at hs
    exact ht.trans (add_le_add hw hs)
  exact ⟨hres,by rw [circleCompletion_unitarity_defect_eq_residual];exact hres⟩

/-- The compact representation is the SAME Gaussian QQ coefficient packet.
This semantic identity does not charge or execute an Array-to-QQ converter. -/
theorem retained_gap_array_decode (q : ℕ) (i : Fin 3) :
    gaussianDyadicDecode (gaussianArrayInput (noisyLocatorGapArray q)) i=
      gaussianRatComplex ((noisyLocatorGapWords (1/(2:ℚ)^q)).getD i.val gzero) := by
  change gaussianScalarDecode (q+1) (noisyLocatorGapArray q).coefficients[i.val]=_
  exact (gaussian_rat_dyadic_decode (q+1) _).symm.trans
    (congrArg gaussianRatComplex (noisy_locator_gap_array_words q i))

/-- Derive the OBSERVED-word norm from the actual original family, not the
unknown true-P norm or a promise of accurate algorithm output. -/
theorem retained_gap_word_norm (q : ℕ) (hq : 1≤q) :
    ∀ z : ℂ, ‖z‖=1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput (noisyLocatorGapArray q)))).eval z‖≤1 := by
  let b : ℚ := 1/2^q
  let xs := noisyLocatorGapWords b
  let P := dataPolynomial xs
  have hb : 0<b := by dsimp [b];positivity
  have hbhalf : b≤1/2 := by
    exact one_div_le_one_div_of_le (by norm_num)
      (by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hq)
  obtain ⟨hlen,hdegree,hκ,hκB,hzero,hnoise,hmass,hcircle,hsharp0,hsharp1⟩ := noisy_locator_gap_family b hb hbhalf
  have hfun : gaussianDyadicDecode (gaussianArrayInput (noisyLocatorGapArray q))=
      fun i : Fin 3 => P.coeff i.val := by
    funext i
    exact (retained_gap_array_decode q i).trans (dataPolynomial_coeff xs i.val).symm
  rw [hfun,general_floor_input_of_coefficients 2 P hdegree]
  intro z hz
  have hκR : (0:ℝ)≤noisyLocatorGapKappa b := by exact_mod_cast hκ.le
  have hH : 0≤(complexLaurentEval (noisyLocatorGapHalf b) z).re := hκR.trans (hcircle z hz).2.1
  have hprod := mul_nonneg (sq_nonneg ‖z-1‖) hH
  have hid := (hcircle z hz).1
  nlinarith [norm_nonneg (P.eval z)]

/-- A gap-independent selected-ledger bound for this actual finite input,
with ALL compatible unit-bounded original P transported to the SAME output.
This is approximate residual/Gram, not a correct noisy-contact or canonical theorem. -/
theorem retained_gap_input_robust (q t : ℕ) (hq : 1≤q) :
    let input := noisyLocatorGapArray q
    let w := tableExpRetainedRun 2 t input
    let a := w.previous.previous.2.2.value
    let Q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
    let s := t+5
    let k := gramCauchyDegreeGrid 2 s
    let v := s+(3:ℕ).size+2
    let A := k+s+v+16
    w.ledger.previous=w.previous.previous ∧ w.entries.length=17 ∧
    w.entries.sum=w.ledger.retainedCharge ∧
    w.ledger.retainedCharge≤(2:ℕ)^112*((3*q+9+(q+1).size)^2+2^k*A^7) ∧
    Q.natDegree≤2 ∧
    (∀ i : Fin 3, a.coefficients[i.val].1.natAbs.size≤a.precision+2 ∧
      a.coefficients[i.val].2.natAbs.size≤a.precision+2) ∧
    ∀ (δ : ℝ), 0≤δ → ∀ (P : Polynomial ℂ), P.natDegree≤2 →
      (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1) →
      (∑ i : Fin 3, ‖P.coeff i.val-gaussianRatComplex
        ((noisyLocatorGapWords (1/(2:ℚ)^q)).getD i.val gzero)‖)≤δ →
      ∀ z : ℂ, ‖z‖=1 → circleResidual P Q z≤1/(2:ℝ)^t+2*δ ∧
        ‖(circleCompletion P Q z)ᴴ*circleCompletion P Q z-1‖≤1/(2:ℝ)^t+2*δ := by
  dsimp only
  obtain ⟨hr,hcov,hcert,hrob⟩ :=
    table_exp_retained_input_robust 2 t (noisyLocatorGapArray q) (by decide) (retained_gap_word_norm q hq)
  obtain ⟨hfee1,hfee2,hpeak1,hpeak2,hsetup,hdegree,hwordres,hbits⟩ := hcert
  have hL := noisy_locator_gap_array_payload q hq
  have hfee := hfee1.trans (Nat.mul_le_mul_left (2^112)
    (Nat.add_le_add_right (pow_le_pow_left₀ (Nat.zero_le _) hL 2) _))
  refine ⟨hr.2.2,hcov.1,hcov.2.1,hfee,hdegree,hbits,?_⟩
  intro δ hδ P hdegreeP hP hnoise
  apply hrob δ hδ P hdegreeP hP
  simpa only [retained_gap_array_decode] using hnoise

end
end QuantumAlgorithmResearch.QSPZeroMarginDeflation
