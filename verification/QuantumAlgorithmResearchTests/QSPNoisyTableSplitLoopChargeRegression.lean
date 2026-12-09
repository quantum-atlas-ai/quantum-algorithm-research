import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyTableSplitLoopCharge
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearchTests.QSPNoisyTableSplitLoopCharge
open Polynomial Matrix
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator

/-- WHOLE child identity, not a values-only fee transfer. Includes m=0. -/
example : ∀ (a B b : ℕ) {m : ℕ} (xs : Vector GaussianDyadicScalar m),
    (gaussianExpLiveSplitArray a B b xs).previous.previous.previous.previous.previous.previous=
      gaussianLoopScanSplitArray a B b xs := table_exp_live_split_loop_record

/-- Full literal original-source contract. Both array overheads H/Q remain;
N times scalar-loop C alone is NOT the actual array fee or splitExpCharge. -/
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d) (P : Polynomial ℂ) (δ : ℝ),
    0≤δ → P.natDegree≤d → (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1) →
    (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ →
    δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7) →
    let p := (gramCauchyDegreePlan d t).value
    let stages := tableExpRetainedStages d t input
    let setup := (gaussianOuterSetupLifetime p).previous.value
    let xs := stages.third.binary.run.values
    let samples := gaussianExpLiveSplitArray p.half setup.splitBound p.last xs
    let child := samples.previous.previous.previous.previous.previous.previous
    let V := 2*p.half+2*p.k+p.s+5
    let S := p.half+p.last+p.s+V+82
    let T₀ := 2*p.last+16*p.s+160
    let C := 32768*T₀*(65536*S^3+2*T₀+8)^2
    let O := p.last+2*(p.s+2)+3
    let H := p.half.size+(p.s+2).size+p.last.size+(p.k+1)+8
    let Q := 8*(p.k+p.half.size+(p.s+2).size+p.last.size+2*V+2*O+8)
    setup.splitBound=p.s+2 ∧
    child=gaussianLoopScanSplitArray p.half setup.splitBound p.last xs ∧
    gaussianSplitExpLoopSteps setup.splitBound p.last≤T₀ ∧
    (∀ j : Fin (2^p.k),
      GaussianScalarBits xs[j.val] V ∧
      GaussianScalarBits (gaussianLoopScanSplitCore p.half xs[j.val] setup.splitBound p.last).value.value O ∧
      (gaussianLoopScanSplitCore p.half xs[j.val] setup.splitBound p.last).charge≤C) ∧
    child.charge≤H+2^p.k*(C+Q) := by
  with_reducible exact table_exp_noisy_split_loop_charge

/-- No scalar invocation does NOT mean a free empty array. This is a
supplied-array structural fixture, not an actual paid plan (N=2^k>0). -/
example (a B b : ℕ) :
    let xs : Vector GaussianDyadicScalar 0 := Vector.ofFn (Fin.elim0 : Fin 0 → GaussianDyadicScalar)
    (gaussianExpLiveSplitArray a B b xs).previous.previous.previous.previous.previous.previous.charge=
      a.size+B.size+b.size+8 := by
  dsimp only
  rw [table_exp_live_split_loop_record]
  simp [gaussianLoopScanSplitArray]

/-- The empty array with supplied numerical parameters 0/2/0 still costs 10
header scans; no enormous exponential run needs to be evaluated. -/
example :
    let xs : Vector GaussianDyadicScalar 0 := Vector.ofFn (Fin.elim0 : Fin 0 → GaussianDyadicScalar)
    (gaussianExpLiveSplitArray 0 2 0 xs).previous.previous.previous.previous.previous.previous.charge=10 := by
  dsimp only
  rw [table_exp_live_split_loop_record]
  norm_num [gaussianLoopScanSplitArray,show Nat.size 2=2 by decide]

/-- Loop-step substitution uses B=s+2 numerically, not B.size. -/
example (s ell : ℕ) : 2*ell+16*(s+2)+128=2*ell+16*s+160 := by omega

end QuantumAlgorithmResearchTests.QSPNoisyTableSplitLoopCharge
