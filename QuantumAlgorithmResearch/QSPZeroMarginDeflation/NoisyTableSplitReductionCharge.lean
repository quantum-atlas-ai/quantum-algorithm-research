import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyTableSplitPiCharge
set_option backward.isDefEq.respectTransparency false
/-! # Same signed reduction/angle fees, without duplicating the retained pi

The third LIVE child preserves pi and adds reductionCharge. A same-run total
identity ties those two fields to one paid reduced-angle call; its majorant
is used once, not added to an independent pi total. No table/ledger/peak claim.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
noncomputable section
open Polynomial Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- Whole third child retains the new reduction fee AND its previous pi fee. -/
theorem table_exp_live_split_reduction_record (a B b : ℕ) {m : ℕ}
    (xs : Vector GaussianDyadicScalar m) :
    (gaussianExpLiveSplitArray a B b xs).previous.previous.previous=
      gaussianReductionSplitArray a B b xs := by
  rw [gaussian_exp_live_split_array_previous,gaussian_controlled_split_array_previous,
    gaussian_assembly_split_array_previous]

/-- Two actual fee fields come from the same paid angle, not a second pi run. -/
theorem table_exp_split_reduction_fee_records (a B b : ℕ) (x : GaussianDyadicScalar) :
    let q := gaussianSplitPrecision B b
    let r := gaussianReductionSplitCore a x B b
    r.reductionCharge=(gaussianExtendedReducedAngle a x.2 q).reductionCharge ∧
    r.previous.piCharge+r.reductionCharge=(gaussianScanReducedAngle a x.2 q).charge := by
  dsimp only [gaussianReductionSplitCore]
  exact ⟨rfl,(gaussian_extended_reduced_angle_records a (gaussianSplitPrecision B b) x.2).2.2.2.2⟩

private theorem split_reduction_point (c s b B V : ℕ) (x : GaussianDyadicScalar)
    (hB : B=s+2) (hx : GaussianScalarBits x V) :
    let r := gaussianReductionSplitCore c x B b
    r.previous=gaussianPiSplitCore c x B b ∧
    r.reductionCharge=(gaussianExtendedReducedAngle c x.2 (gaussianSplitPrecision B b)).reductionCharge ∧
    r.previous.piCharge+r.reductionCharge=(gaussianScanReducedAngle c x.2 (gaussianSplitPrecision B b)).charge ∧
    r.previous.piCharge+r.reductionCharge≤(2:ℕ)^40*(c+gaussianSplitPrecision (s+2) b+V+80)^5 := by
  dsimp only
  subst B
  have hrecords := table_exp_split_reduction_fee_records c (s+2) b x
  have hb := (gaussian_scan_reduced_angle_certificate c (gaussianSplitPrecision (s+2) b) x.2).2
  have hi := hx.2
  have htotal : (gaussianReductionSplitCore c x (s+2) b).previous.piCharge+
      (gaussianReductionSplitCore c x (s+2) b).reductionCharge≤
        (2:ℕ)^40*(c+gaussianSplitPrecision (s+2) b+V+80)^5 :=
    hrecords.2.trans_le (hb.trans
      (Nat.mul_le_mul_left (2^40) (Nat.pow_le_pow_left (by omega) 5)))
  with_reducible exact ⟨gaussian_reduction_split_previous c (s+2) b x,hrecords.1,hrecords.2,htotal⟩

private theorem split_reduction_array_bound (c B b k M : ℕ) (xs : Vector GaussianDyadicScalar (2^k))
    (hc : ∀ j : Fin (2^k), (gaussianReductionSplitCore c xs[j.val] B b).previous.piCharge+
      (gaussianReductionSplitCore c xs[j.val] B b).reductionCharge≤M) :
    (gaussianReductionSplitArray c B b xs).previous.piCharge+
      (gaussianReductionSplitArray c B b xs).reductionCharge≤2^k*M := by
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin (2^k)))) => hc j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum
  simp only [gaussianReductionSplitArray,Vector.getElem_map]
  rw [←Finset.sum_add_distrib]
  with_reducible exact hsum

/-- Original input class, same actual reduction field and PI+reduction total.
The majorant already includes pi; do not add the previous split-pi bound again.
Other native/table kernels, retained-ledger identities and peaks remain out. -/
theorem table_exp_noisy_split_reduction_charge (d t : ℕ) (input : GaussianDyadicArray d)
    (P : Polynomial ℂ) (δ : ℝ) (hδ : 0≤δ) (hdegree : P.natDegree≤d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1)
    (hnoise : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ)
    (hbudget : δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7)) :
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
  dsimp only
  let p := (gramCauchyDegreePlan d t).value
  let stages := tableExpRetainedStages d t input
  let setup := (gaussianOuterSetupLifetime p).previous.value
  let xs := stages.third.binary.run.values
  let samples := gaussianExpLiveSplitArray p.half setup.splitBound p.last xs
  let child := samples.previous.previous.previous
  let V := 2*p.half+2*p.k+p.s+5
  let q := gaussianSplitPrecision (p.s+2) p.last
  let M := (2:ℕ)^40*(p.half+q+V+80)^5
  have hB : setup.splitBound=p.s+2 := table_exp_setup_split_bound p
  have hbits : ∀ j : Fin (2^p.k), GaussianScalarBits xs[j.val] V :=
    table_exp_noisy_third_output_bits d t input P δ hδ hdegree hP hnoise hbudget
  have hrecord : child=gaussianReductionSplitArray p.half setup.splitBound p.last xs :=
    table_exp_live_split_reduction_record p.half setup.splitBound p.last xs
  have hpoint (j : Fin (2^p.k)) :
      let x := xs[j.val]
      let r := gaussianReductionSplitCore p.half x setup.splitBound p.last
      GaussianScalarBits x V ∧ r.previous=gaussianPiSplitCore p.half x setup.splitBound p.last ∧
      r.reductionCharge=(gaussianExtendedReducedAngle p.half x.2 (gaussianSplitPrecision setup.splitBound p.last)).reductionCharge ∧
      r.previous.piCharge+r.reductionCharge=(gaussianScanReducedAngle p.half x.2 (gaussianSplitPrecision setup.splitBound p.last)).charge ∧
      r.previous.piCharge+r.reductionCharge≤M := by
    with_reducible exact ⟨hbits j,split_reduction_point p.half p.s p.last setup.splitBound V xs[j.val] hB (hbits j)⟩
  have harray : (gaussianReductionSplitArray p.half setup.splitBound p.last xs).previous.piCharge+
      (gaussianReductionSplitArray p.half setup.splitBound p.last xs).reductionCharge≤2^p.k*M :=
    split_reduction_array_bound p.half setup.splitBound p.last p.k M xs (fun j => (hpoint j).2.2.2.2)
  have hred := congrArg
    (fun r : GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianScanLogArrayRun (2^p.k)))) => r.reductionCharge) hrecord
  have hfee := congrArg
    (fun r : GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianScanLogArrayRun (2^p.k)))) => r.previous.piCharge+r.reductionCharge) hrecord
  have hsum : child.reductionCharge=(∑ j : Fin (2^p.k), (gaussianReductionSplitCore p.half xs[j.val] setup.splitBound p.last).reductionCharge) := by
    apply hred.trans
    simp only [gaussianReductionSplitArray,Vector.getElem_map]
    with_reducible rfl
  have hsumtotal : child.previous.piCharge+child.reductionCharge=(∑ j : Fin (2^p.k),
      ((gaussianReductionSplitCore p.half xs[j.val] setup.splitBound p.last).previous.piCharge+
        (gaussianReductionSplitCore p.half xs[j.val] setup.splitBound p.last).reductionCharge)) := by
    apply hfee.trans
    simp only [gaussianReductionSplitArray,Vector.getElem_map,Finset.sum_add_distrib]
    with_reducible rfl
  have htotal : child.previous.piCharge+child.reductionCharge≤2^p.k*M := hfee.trans_le harray
  have hsingle : child.reductionCharge≤2^p.k*M := (Nat.le_add_left _ _).trans htotal
  with_reducible exact ⟨hB,hrecord,hpoint,hsum,hsumtotal,hsingle,htotal⟩

end
end QuantumAlgorithmResearch.QSPZeroMarginDeflation
