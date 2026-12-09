import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyTableExtendedExpCharge
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearchTests.QSPNoisyTableExtendedExpCharge
open Polynomial Matrix
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator

/-- Fifth layer preserves BOTH previous loop-array fee and extraCharge. -/
example : ∀ (a B b : ℕ) {m : ℕ} (xs : Vector GaussianDyadicScalar m),
    (gaussianExpLiveSplitArray a B b xs).previous.previous.previous.previous.previous=
      gaussianExtendedSplitArray a B b xs := table_exp_live_extended_record

/-- Complete original-source type. E ALREADY includes previous loop fees;
no R61 C is added. Same actual records, I/O bits and boundaries are retained. -/
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d) (P : Polynomial ℂ) (δ : ℝ),
    0≤δ → P.natDegree≤d → (∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1) →
    (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ →
    δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7) →
    let p := (gramCauchyDegreePlan d t).value
    let stages := tableExpRetainedStages d t input
    let setup := (gaussianOuterSetupLifetime p).previous.value
    let xs := stages.third.binary.run.values
    let samples := gaussianExpLiveSplitArray p.half setup.splitBound p.last xs
    let child := samples.previous.previous.previous.previous.previous
    let V := 2*p.half+2*p.k+p.s+5
    let S := p.half+p.last+p.s+V+82
    let T₀ := 2*p.last+16*p.s+160
    let E := 4194304*T₀*(65536*S^3+16)^2
    let O := p.last+2*(p.s+2)+3
    let H := p.half.size+(p.s+2).size+p.last.size+(p.k+1)+8
    let Q := 8*(p.k+p.half.size+(p.s+2).size+p.last.size+2*V+2*O+8)
    setup.splitBound=p.s+2 ∧ child=gaussianExtendedSplitArray p.half setup.splitBound p.last xs ∧
    (∀ j : Fin (2^p.k),
      let r := gaussianExtendedSplitCore p.half xs[j.val] setup.splitBound p.last
      r.previous=gaussianLoopScanSplitCore p.half xs[j.val] setup.splitBound p.last ∧
      GaussianScalarBits xs[j.val] V ∧ GaussianScalarBits r.previous.value.value O ∧
      r.previous.charge+r.extraCharge≤E) ∧
    child.previous.charge+child.extraCharge≤H+2^p.k*(E+Q) := by
  with_reducible exact table_exp_noisy_extended_exp_charge

/-- No extra scalar exp setup/finish charge on an empty array, but its
previous array header is still paid. Generic m=0 is not a paid-plan N=2^k. -/
example (a B b : ℕ) :
    let xs : Vector GaussianDyadicScalar 0 := Vector.ofFn (Fin.elim0 : Fin 0 → GaussianDyadicScalar)
    let child := (gaussianExpLiveSplitArray a B b xs).previous.previous.previous.previous.previous
    child.extraCharge=0 ∧ child.previous.charge+child.extraCharge=a.size+B.size+b.size+8 := by
  dsimp only
  rw [table_exp_live_extended_record]
  simp [gaussianExtendedSplitArray]

/-- Supplied generic 0/2/0 has total header ten, not a free empty child. -/
example :
    let xs : Vector GaussianDyadicScalar 0 := Vector.ofFn (Fin.elim0 : Fin 0 → GaussianDyadicScalar)
    let child := (gaussianExpLiveSplitArray 0 2 0 xs).previous.previous.previous.previous.previous
    child.previous.charge+child.extraCharge=10 := by
  dsimp only
  rw [table_exp_live_extended_record]
  norm_num [gaussianExtendedSplitArray,show Nat.size 2=2 by decide]

/-- The total regrouping must keep old loops and the copy once, not append
an independent loop price to an already total scalar estimate. -/
example (header loop extra copy : ℕ) :
    (header+(loop+copy))+extra=header+((loop+extra)+copy) := by omega

end QuantumAlgorithmResearchTests.QSPNoisyTableExtendedExpCharge
