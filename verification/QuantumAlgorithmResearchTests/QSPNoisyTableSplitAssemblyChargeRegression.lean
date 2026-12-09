import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyTableSplitAssemblyCharge
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearchTests.QSPNoisyTableSplitAssemblyCharge
open Polynomial Matrix
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator

/-- Second whole child keeps assembly and every previous actual fee field. -/
example : ∀ (a B b : ℕ) {m : ℕ} (xs : Vector GaussianDyadicScalar m),
    (gaussianExpLiveSplitArray a B b xs).previous.previous=
      gaussianAssemblySplitArray a B b xs := table_exp_live_split_assembly_record

/-- Full original-input assembly contract, including same core and exact sum. -/
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d) (P : Polynomial ℂ) (δ : ℝ),
    0≤δ → P.natDegree≤d → (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1) →
    (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ →
    δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7) →
    let p := (gramCauchyDegreePlan d t).value
    let stages := tableExpRetainedStages d t input
    let setup := (gaussianOuterSetupLifetime p).previous.value
    let xs := stages.third.binary.run.values
    let samples := gaussianExpLiveSplitArray p.half setup.splitBound p.last xs
    let child := samples.previous.previous
    let V := 2*p.half+2*p.k+p.s+5
    let S := p.half+p.last+p.s+V+82
    let A := 16777216*(65536*S^3+16)^2
    setup.splitBound=p.s+2 ∧ child=gaussianAssemblySplitArray p.half setup.splitBound p.last xs ∧
    (∀ j : Fin (2^p.k),
      let r := gaussianAssemblySplitCore p.half xs[j.val] setup.splitBound p.last
      r.previous=gaussianReductionSplitCore p.half xs[j.val] setup.splitBound p.last ∧ r.assemblyCharge≤A) ∧
    child.assemblyCharge=(∑ j : Fin (2^p.k), (gaussianAssemblySplitCore p.half xs[j.val] setup.splitBound p.last).assemblyCharge) ∧
    child.assemblyCharge≤2^p.k*A := by
  with_reducible exact table_exp_noisy_split_assembly_charge

/-- Full selected five-field type: exact previous projections, E already
includes loops, M already includes pi, and A already pays split finish. -/
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d) (P : Polynomial ℂ) (δ : ℝ),
    0≤δ → P.natDegree≤d → (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1) →
    (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ →
    δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7) →
    let p := (gramCauchyDegreePlan d t).value
    let stages := tableExpRetainedStages d t input
    let setup := (gaussianOuterSetupLifetime p).previous.value
    let xs := stages.third.binary.run.values
    let child := (gaussianExpLiveSplitArray p.half setup.splitBound p.last xs).previous.previous
    let V := 2*p.half+2*p.k+p.s+5
    let S := p.half+p.last+p.s+V+82
    let T₀ := 2*p.last+16*p.s+160
    let E := 4194304*T₀*(65536*S^3+16)^2
    let O := p.last+2*(p.s+2)+3
    let H := p.half.size+(p.s+2).size+p.last.size+(p.k+1)+8
    let Q := 8*(p.k+p.half.size+(p.s+2).size+p.last.size+2*V+2*O+8)
    let M := (2:ℕ)^40*(p.half+gaussianSplitPrecision (p.s+2) p.last+V+80)^5
    let A := 16777216*(65536*S^3+16)^2
    child.previous.previous.previous.previous.charge+child.previous.previous.previous.extraCharge+
      child.previous.previous.piCharge+child.previous.reductionCharge+child.assemblyCharge≤
        H+2^p.k*(E+Q+M+A) := by
  with_reducible exact table_exp_noisy_split_numeric_total

/-- A generic empty array has no new assembly call, but its selected total
still contains the old header. Not an actual paid-plan N=2^k>0 instance. -/
example (a B b : ℕ) :
    let xs : Vector GaussianDyadicScalar 0 := Vector.ofFn (Fin.elim0 : Fin 0 → GaussianDyadicScalar)
    let child := (gaussianExpLiveSplitArray a B b xs).previous.previous
    child.assemblyCharge=0 ∧
    child.previous.previous.previous.previous.charge+child.previous.previous.previous.extraCharge+
      child.previous.previous.piCharge+child.previous.reductionCharge+child.assemblyCharge=a.size+B.size+b.size+8 := by
  dsimp only
  rw [table_exp_live_split_assembly_record]
  simp [gaussianAssemblySplitArray]

/-- Combining three disjoint scopes keeps header and copy only once. -/
example (H N E Q M A : ℕ) : (H+N*(E+Q))+N*M+N*A=H+N*(E+Q+M+A) := by ring

end QuantumAlgorithmResearchTests.QSPNoisyTableSplitAssemblyCharge
