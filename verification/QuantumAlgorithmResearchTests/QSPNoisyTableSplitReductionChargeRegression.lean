import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyTableSplitReductionCharge
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearchTests.QSPNoisyTableSplitReductionCharge
open Polynomial Matrix
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator

/-- Third WHOLE child preserves both new reduction and previous pi fields. -/
example : ∀ (a B b : ℕ) {m : ℕ} (xs : Vector GaussianDyadicScalar m),
    (gaussianExpLiveSplitArray a B b xs).previous.previous.previous=
      gaussianReductionSplitArray a B b xs := table_exp_live_split_reduction_record

/-- Same paid angle, not an independent second pi execution or value-only fee. -/
example : ∀ (a B b : ℕ) (x : GaussianDyadicScalar),
    let q := gaussianSplitPrecision B b
    let r := gaussianReductionSplitCore a x B b
    r.reductionCharge=(gaussianExtendedReducedAngle a x.2 q).reductionCharge ∧
    r.previous.piCharge+r.reductionCharge=(gaussianScanReducedAngle a x.2 q).charge :=
  table_exp_split_reduction_fee_records

/-- FULL original-input type: exact same scalar/array fees, combined majorant
and single-field corollary. M ALREADY includes pi, no R63 F is added. -/
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d) (P : Polynomial ℂ) (δ : ℝ),
    0≤δ → P.natDegree≤d → (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1) →
    (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ →
    δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7) →
    let p := (gramCauchyDegreePlan d t).value
    let stages := tableExpRetainedStages d t input
    let setup := (gaussianOuterSetupLifetime p).previous.value
    let xs := stages.third.binary.run.values
    let samples := gaussianExpLiveSplitArray p.half setup.splitBound p.last xs
    let child := samples.previous.previous.previous
    let V := 2*p.half+2*p.k+p.s+5
    let q := gaussianSplitPrecision (p.s+2) p.last
    let M := (2:ℕ)^40*(p.half+q+V+80)^5
    setup.splitBound=p.s+2 ∧ child=gaussianReductionSplitArray p.half setup.splitBound p.last xs ∧
    (∀ j : Fin (2^p.k),
      let x := xs[j.val]
      let r := gaussianReductionSplitCore p.half x setup.splitBound p.last
      GaussianScalarBits x V ∧ r.previous=gaussianPiSplitCore p.half x setup.splitBound p.last ∧
      r.reductionCharge=(gaussianExtendedReducedAngle p.half x.2 (gaussianSplitPrecision setup.splitBound p.last)).reductionCharge ∧
      r.previous.piCharge+r.reductionCharge=(gaussianScanReducedAngle p.half x.2 (gaussianSplitPrecision setup.splitBound p.last)).charge ∧
      r.previous.piCharge+r.reductionCharge≤M) ∧
    child.reductionCharge=(∑ j : Fin (2^p.k), (gaussianReductionSplitCore p.half xs[j.val] setup.splitBound p.last).reductionCharge) ∧
    child.previous.piCharge+child.reductionCharge=(∑ j : Fin (2^p.k),
      ((gaussianReductionSplitCore p.half xs[j.val] setup.splitBound p.last).previous.piCharge+
        (gaussianReductionSplitCore p.half xs[j.val] setup.splitBound p.last).reductionCharge)) ∧
    child.reductionCharge≤2^p.k*M ∧ child.previous.piCharge+child.reductionCharge≤2^p.k*M := by
  with_reducible exact table_exp_noisy_split_reduction_charge

/-- Empty new fields do not erase the old extended-array boundary header.
Generic m=0 is not the actual paid-plan N=2^k>0 instance. -/
example (a B b : ℕ) :
    let xs : Vector GaussianDyadicScalar 0 := Vector.ofFn (Fin.elim0 : Fin 0 → GaussianDyadicScalar)
    let child := (gaussianExpLiveSplitArray a B b xs).previous.previous.previous
    child.reductionCharge=0 ∧ child.previous.piCharge=0 ∧
      child.previous.previous.previous.charge=a.size+B.size+b.size+8 := by
  dsimp only
  rw [table_exp_live_split_reduction_record]
  simp [gaussianReductionSplitArray]

/-- Signed input word length remains magnitude-bit length in the majorant,
not a zero imaginary input or a signed arithmetic subtraction. -/
example (c q : ℕ) : c+q+(-8:ℤ).natAbs.size+80=c+q+84 := by
  rw [show (-8:ℤ).natAbs.size=4 by decide]

/-- Nonnegativity projects the new red field from the combined total. -/
example (pi red cap : ℕ) (h : pi+red≤cap) : red≤cap := (Nat.le_add_left _ _).trans h

end QuantumAlgorithmResearchTests.QSPNoisyTableSplitReductionCharge
