import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyTableExtendedExpCharge
set_option backward.isDefEq.respectTransparency false
/-! # Same split-pi calls on the actual third words

The fourth LIVE child keeps each paid split-pi call, separate from table pi.
The new pi field is a sum only; old array boundaries remain in previous fees.
This is not a retained-ledger identity, full native split or peak tariff.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
noncomputable section
open Polynomial Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- Whole fourth child: piCharge survives alongside all previous exp fields. -/
theorem table_exp_live_split_pi_record (a B b : ℕ) {m : ℕ}
    (xs : Vector GaussianDyadicScalar m) :
    (gaussianExpLiveSplitArray a B b xs).previous.previous.previous.previous=
      gaussianPiSplitArray a B b xs := by
  rw [gaussian_exp_live_split_array_previous,gaussian_controlled_split_array_previous,
    gaussian_assembly_split_array_previous,gaussian_reduction_split_array_previous]

private theorem split_pi_point (c s b B V : ℕ) (x : GaussianDyadicScalar)
    (hB : B=s+2) (hx : GaussianScalarBits x V) :
    let r := gaussianPiSplitCore c x B b
    let q := gaussianSplitPrecision (s+2) b
    r.previous=gaussianExtendedSplitCore c x B b ∧
    gaussianSplitPrecision B b+x.2.natAbs.size+2≤q+V+2 ∧
    r.piCharge=(gaussianScanPi (gaussianSplitPrecision B b+x.2.natAbs.size+2)).charge ∧
    r.piCharge≤(2:ℕ)^30*(q+V+10)^5 := by
  dsimp only
  subst B
  have h := gaussian_pi_split_certificate c (s+2) b x
  have hi := hx.2
  refine ⟨h.1,by omega,h.2.1,?_⟩
  exact h.2.2.trans (Nat.mul_le_mul_left (2^30) (Nat.pow_le_pow_left (by omega) 5))

private theorem split_pi_array_bound (c B b k F : ℕ) (xs : Vector GaussianDyadicScalar (2^k))
    (hc : ∀ j : Fin (2^k), (gaussianPiSplitCore c xs[j.val] B b).piCharge≤F) :
    (gaussianPiSplitArray c B b xs).piCharge≤2^k*F := by
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin (2^k)))) => hc j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum
  simp only [gaussianPiSplitArray,Vector.getElem_map]
  with_reducible exact hsum

/-- Scalar split-pi precision and fee, summed in THIS actual fourth child.
The same input words supply the imaginary bit bound. No pi accuracy oracle,
old observed-unit-norm premise, shared table-pi or whole-ledger claim. -/
theorem table_exp_noisy_split_pi_charge (d t : ℕ) (input : GaussianDyadicArray d)
    (P : Polynomial ℂ) (δ : ℝ) (hδ : 0≤δ) (hdegree : P.natDegree≤d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1)
    (hnoise : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ)
    (hbudget : δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7)) :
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
  dsimp only
  let p := (gramCauchyDegreePlan d t).value
  let stages := tableExpRetainedStages d t input
  let setup := (gaussianOuterSetupLifetime p).previous.value
  let xs := stages.third.binary.run.values
  let samples := gaussianExpLiveSplitArray p.half setup.splitBound p.last xs
  let child := samples.previous.previous.previous.previous
  let V := 2*p.half+2*p.k+p.s+5
  let q := gaussianSplitPrecision (p.s+2) p.last
  let F := (2:ℕ)^30*(q+V+10)^5
  have hB : setup.splitBound=p.s+2 := table_exp_setup_split_bound p
  have hbits : ∀ j : Fin (2^p.k), GaussianScalarBits xs[j.val] V :=
    table_exp_noisy_third_output_bits d t input P δ hδ hdegree hP hnoise hbudget
  have hrecord : child=gaussianPiSplitArray p.half setup.splitBound p.last xs :=
    table_exp_live_split_pi_record p.half setup.splitBound p.last xs
  have hpoint (j : Fin (2^p.k)) :
      let x := xs[j.val]
      let r := gaussianPiSplitCore p.half x setup.splitBound p.last
      GaussianScalarBits x V ∧ r.previous=gaussianExtendedSplitCore p.half x setup.splitBound p.last ∧
      gaussianSplitPrecision setup.splitBound p.last+x.2.natAbs.size+2≤q+V+2 ∧
      r.piCharge=(gaussianScanPi (gaussianSplitPrecision setup.splitBound p.last+x.2.natAbs.size+2)).charge ∧
      r.piCharge≤F := by
    with_reducible exact ⟨hbits j,split_pi_point p.half p.s p.last setup.splitBound V xs[j.val] hB (hbits j)⟩
  have harray : (gaussianPiSplitArray p.half setup.splitBound p.last xs).piCharge≤2^p.k*F :=
    split_pi_array_bound p.half setup.splitBound p.last p.k F xs (fun j => (hpoint j).2.2.2.2)
  have hfee : child.piCharge=(gaussianPiSplitArray p.half setup.splitBound p.last xs).piCharge :=
    congrArg (fun r : GaussianPiExtension (GaussianExpExtension (GaussianScanLogArrayRun (2^p.k))) => r.piCharge) hrecord
  have hsum : child.piCharge=(∑ j : Fin (2^p.k), (gaussianPiSplitCore p.half xs[j.val] setup.splitBound p.last).piCharge) := by
    apply hfee.trans
    simp only [gaussianPiSplitArray,Vector.getElem_map]
    with_reducible rfl
  with_reducible exact ⟨hB,hrecord,hpoint,hsum,hfee.trans_le harray⟩

end
end QuantumAlgorithmResearch.QSPZeroMarginDeflation
