import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyTableLogWork
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearchTests.QSPNoisyTableLogWork
open Polynomial Matrix
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator

/-- The fee view and stage view observe the same actual prepared record. -/
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d+1)) :
    (tableExpPreparedLogView d p source).stages=tableExpPreparedStages d p source := rfl

/-- Full generic fee identity, no positivity/observed-unit-bound hypothesis.
Conversion, signed-word reads, Nat-copy/index scans and the live array's
underlying log-scan charge are
separate charged layers. Defect arithmetic is not included in this identity. -/
example : ∀ (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d+1)),
    let stages := tableExpPreparedStages d p source
    let ds := stages.first.binary.run.values.map (gaussianIntegerDefect p.first p.s)
    let us := ds.map Int.toNat
    let logs := gaussianLogArrayLive (2*p.first+p.s) p.log us
    (tableExpPreparedLogView d p source).logCharge=
      (2^p.k:ℕ).size+8+(∑ j : Fin (2^p.k),
        ((gaussianScanIntToNat ds[j.val]).charge+
          8*(j.val.size+ds[j.val].natAbs.size+us[j.val].size+8)))+logs.previous.charge := table_exp_prepared_log_charge

/-- Exact ledger identity for this same actual retained first/defect/log feed.
It does not transfer a value-equal producer's unrelated cost measurement. -/
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
    let p := (gramCauchyDegreePlan d t).value
    let w := tableExpRetainedRun d t input
    let stages := tableExpRetainedStages d t input
    let ds := stages.first.binary.run.values.map (gaussianIntegerDefect p.first p.s)
    let us := ds.map Int.toNat
    let logs := gaussianLogArrayLive (2*p.first+p.s) p.log us
    w.ledger.logCharge=(2^p.k:ℕ).size+8+(∑ j : Fin (2^p.k),
      ((gaussianScanIntToNat ds[j.val]).charge+
        8*(j.val.size+ds[j.val].natAbs.size+us[j.val].size+8)))+logs.previous.charge := table_exp_retained_log_charge

/-- Complete literal numerical contract. The word radius is a BIT-LENGTH
budget; the vector length 2^k is not assumed numerically <=W. Each log loop
has cutoff <=8A, not a combined two-loop term count <=8A. All exposed log
work is retained, including the signed final pre-division data. -/
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d) (P : Polynomial ℂ) (δ : ℝ),
    0≤δ → P.natDegree≤d → (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1) →
    (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ →
    δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7) →
    let p := (gramCauchyDegreePlan d t).value
    let w := tableExpRetainedRun d t input
    let stages := tableExpRetainedStages d t input
    let ds := stages.first.binary.run.values.map (gaussianIntegerDefect p.first p.s)
    let us := ds.map Int.toNat
    let logs := gaussianLogArrayLive (2*p.first+p.s) p.log us
    let A := p.first+p.s+p.log+p.k+16
    let V := 2*p.first+p.s+7
    (∀ j : Fin (2^p.k), ‖gaussianScalarDecode p.first stages.first.binary.run.values[j.val]‖≤2 ∧
      (∀ z ∈ gaussianDefectWork p.first p.s stages.first.binary.run.values[j.val], z.natAbs.size≤V) ∧
      0<ds[j.val] ∧ (us[j.val]:ℤ)=ds[j.val] ∧ us[j.val].size≤V ∧
      gaussianLogTerms (2*p.first+p.s) us[j.val] (p.log+2)≤8*A ∧
      GaussianLogWorkBounded (2*p.first+p.s) us[j.val] p.log (1024*A^2)) ∧
    logs.previous=gaussianScanLogArray (2*p.first+p.s) p.log us ∧
    logs.previous.charge≤262144*(2^p.k+1)*(8*A+1)*(1024*A^2+16)^2 ∧
    w.ledger.logCharge≤64*(2^p.k+1)*A+262144*(2^p.k+1)*(8*A+1)*(1024*A^2+16)^2 := table_exp_noisy_log_work

/-- Negative-toNat clamping is not a free runtime rejection path: even this
isolated conversion is charged. This scalar fixture is not an FFT run. -/
example : (gaussianScanIntToNat (-8)).value=0 ∧ (gaussianScanIntToNat (-8)).charge=5 := by decide

/-- The actual k, not the ghost defect-amplitude parameter, pays N's header.
These are encoded-length checks, not evaluations of a complete paid plan. -/
example (k : ℕ) : (2^k:ℕ).size=k+1 := Nat.size_pow
example : (2^0:ℕ).size=1 ∧ (0:ℕ).size=0 := by decide

end QuantumAlgorithmResearchTests.QSPNoisyTableLogWork
