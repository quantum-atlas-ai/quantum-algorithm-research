import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyTableSplitPiCharge
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearchTests.QSPNoisyTableSplitPiCharge
open Polynomial Matrix
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator

/-- Fourth WHOLE record keeps the new pi fee; a fifth erasure would lose it. -/
example : ∀ (a B b : ℕ) {m : ℕ} (xs : Vector GaussianDyadicScalar m),
    (gaussianExpLiveSplitArray a B b xs).previous.previous.previous.previous=
      gaussianPiSplitArray a B b xs := table_exp_live_split_pi_record

/-- Full original-input contract: exact paid pi call, numeric precision cap,
same scalar/array records, sum identity and fee. No table-pi or ledger claim. -/
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d) (P : Polynomial ℂ) (δ : ℝ),
    0≤δ → P.natDegree≤d → (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1) →
    (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ →
    δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7) →
    let p := (gramCauchyDegreePlan d t).value
    let stages := tableExpRetainedStages d t input
    let setup := (gaussianOuterSetupLifetime p).previous.value
    let xs := stages.third.binary.run.values
    let samples := gaussianExpLiveSplitArray p.half setup.splitBound p.last xs
    let child := samples.previous.previous.previous.previous
    let V := 2*p.half+2*p.k+p.s+5
    let q := gaussianSplitPrecision (p.s+2) p.last
    let F := (2:ℕ)^30*(q+V+10)^5
    setup.splitBound=p.s+2 ∧ child=gaussianPiSplitArray p.half setup.splitBound p.last xs ∧
    (∀ j : Fin (2^p.k),
      let x := xs[j.val]
      let r := gaussianPiSplitCore p.half x setup.splitBound p.last
      GaussianScalarBits x V ∧ r.previous=gaussianExtendedSplitCore p.half x setup.splitBound p.last ∧
      gaussianSplitPrecision setup.splitBound p.last+x.2.natAbs.size+2≤q+V+2 ∧
      r.piCharge=(gaussianScanPi (gaussianSplitPrecision setup.splitBound p.last+x.2.natAbs.size+2)).charge ∧
      r.piCharge≤F) ∧
    child.piCharge=(∑ j : Fin (2^p.k), (gaussianPiSplitCore p.half xs[j.val] setup.splitBound p.last).piCharge) ∧
    child.piCharge≤2^p.k*F := by
  with_reducible exact table_exp_noisy_split_pi_charge

/-- Empty split-pi component has no scalar call, yet its OLD boundary header
remains in the previous layer. Generic m=0 is not a paid-plan N=2^k>0. -/
example (a B b : ℕ) :
    let xs : Vector GaussianDyadicScalar 0 := Vector.ofFn (Fin.elim0 : Fin 0 → GaussianDyadicScalar)
    let child := (gaussianExpLiveSplitArray a B b xs).previous.previous.previous.previous
    child.piCharge=0 ∧ child.previous.previous.charge=a.size+B.size+b.size+8 := by
  dsimp only
  rw [table_exp_live_split_pi_record]
  simp [gaussianPiSplitArray]

/-- An imaginary numerator -8 still requires four bits: pi precision depends
on that encoded size, not a zero imaginary part or its signed numeric value. -/
example (B b : ℕ) :
    gaussianSplitPrecision B b+((-8:ℤ).natAbs.size)+2=gaussianSplitPrecision B b+6 := by
  rw [show (-8:ℤ).natAbs.size=4 by decide]

/-- The K+8 in the scalar pi scan tariff accounts for the +10 here. -/
example (q m : ℕ) : (q+m+2)+8=q+m+10 := by omega

end QuantumAlgorithmResearchTests.QSPNoisyTableSplitPiCharge
