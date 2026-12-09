import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpLifetimeCertificate
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPExpLifetimeRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- G407: complete independent literal.
example : ∀ (a B b : ℕ),
  let r := gaussianExpSetupLive a B b
  r.previous = gaussianScanExpSetup a B b ∧
  a.size + B.size + b.size + 8 ≤ r.peak ∧ gaussianExpSetupWords r.previous.value ≤ r.peak :=
  gaussian_exp_setup_live_certificate
#print axioms gaussian_exp_setup_live_certificate

-- G408: complete independent literal.
example : ∀ (b n h : ℕ) (r : GaussianExpIntegerState) (q : GaussianIntegerSquareResult),
  let f := gaussianExpFinishLive b n h r q
  f.previous = gaussianScanExpFinish b n h r q ∧
  b.size + n.size + h.size + gaussianExpStateWords r + gaussianSquareStateWords q + 8 ≤ f.peak ∧
  gaussianExpResultWords f.previous.value ≤ f.peak :=
  gaussian_exp_finish_live_certificate
#print axioms gaussian_exp_finish_live_certificate

-- G409: complete independent literal.
example : ∀ (a B b : ℕ) (x : GaussianDyadicScalar),
  let r := gaussianIntegerExpLive a x B b
  r.previous = gaussianExtendedIntegerExp a x B b ∧
  (⟨r.previous.previous.value, r.previous.previous.charge + r.previous.extraCharge⟩ :
    GaussianScanResult GaussianCountedExpResult) = gaussianScanIntegerExp a x B b :=
  gaussian_exp_lifetime_records
#print axioms gaussian_exp_lifetime_records

-- G410: complete independent literal.
example : ∀ (a B b W : ℕ) (x : GaussianDyadicScalar), GaussianExpWorkBounded a x B b W →
  let n := gaussianExpTerms B (b + 2)
  let h := gaussianExpScale B
  let r := gaussianIntegerExpLive a x B b
  r.previous.previous.charge + r.previous.extraCharge ≤ 4194304 * (n + h + 2) * (W + 16) ^ 2 ∧
  r.peak ≤ 128 * (n + h + 2) * (W + 32) + 1048576 * (W + 32) ^ 2 :=
  gaussian_exp_lifetime_work_certificate
#print axioms gaussian_exp_lifetime_work_certificate

-- G411: complete independent literal.
example : ∀ (a B b : ℕ) (x : GaussianDyadicScalar), ‖gaussianScalarDecode a x‖ ≤ (B : ℝ) →
  let n := gaussianExpTerms B (b + 2)
  let h := gaussianExpScale B
  let W := gaussianIntegerExpBits a x B b
  let r := gaussianIntegerExpLive a x B b
  ‖gaussianScalarDecode b r.previous.previous.value.value - Complex.exp (gaussianScalarDecode a x)‖ ≤ 2 / (2 : ℝ) ^ b ∧
  r.previous.previous.charge + r.previous.extraCharge ≤ 4194304 * (n + h + 2) * (W + 16) ^ 2 ∧
  r.peak ≤ 128 * (n + h + 2) * (W + 32) + 1048576 * (W + 32) ^ 2 :=
  gaussian_exp_lifetime_certificate
#print axioms gaussian_exp_lifetime_certificate

-- G412: complete independent literal.
example : ∀ (a B b : ℕ) (x : GaussianDyadicScalar),
  let r := gaussianIntegerExpLive a x B b
  a.size + x.1.natAbs.size + x.2.natAbs.size + B.size + b.size + 8 ≤ r.peak ∧
  gaussianExpResultWords r.previous.previous.value ≤ r.peak :=
  gaussian_exp_lifetime_resident
#print axioms gaussian_exp_lifetime_resident

-- The new Taylor fraction drives the live restoration, then both drive the finish.
example (a B b : ℕ) (x : GaussianDyadicScalar) :
    let s := gaussianExpSetupLive a B b
    let r := gaussianExpLoopLive x s.previous.value.denominator s.previous.value.terms
    let q := gaussianSquareLoopLive ⟨r.previous.value.numerator, r.previous.value.denominator⟩ s.previous.value.squarings
    let f := gaussianExpFinishLive b s.previous.value.terms s.previous.value.squarings r.previous.value q.previous.value
    let all := gaussianIntegerExpLive a x B b
    all.previous.previous.value = f.previous.value ∧
    all.previous.previous.charge = r.previous.charge + q.previous.charge ∧
    all.previous.extraCharge = s.previous.charge + f.previous.charge := ⟨rfl, rfl, rfl⟩
example : (gaussianExpSetupLive 0 0 0).previous.value = ⟨15, 2, 4⟩ := rfl
example : (gaussianExpFinishLive 1 0 0 ⟨(1, 0), (0, 0), 1, 0, 0⟩
    ⟨⟨(3, -2), 0⟩, 0, 0⟩).previous.value.value = (0, 0) := rfl
end Qatlib.Tests.QSPExpLifetimeRegression
