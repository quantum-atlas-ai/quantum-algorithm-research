import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyTableSplitLoopCharge
set_option backward.isDefEq.respectTransparency false
/-! # Actual extended-exp array total, with loops included exactly once

The fifth LIVE child retains the old loop fee and the new exp setup/finish
fee. Their sum is bounded directly, retaining the same array boundaries.
This is not a ledger-field identity or a complete native split/peak tariff.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
noncomputable section
open Polynomial Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- Whole fifth child, before erasing its extraCharge into the old loop layer. -/
theorem table_exp_live_extended_record (a B b : ℕ) {m : ℕ}
    (xs : Vector GaussianDyadicScalar m) :
    (gaussianExpLiveSplitArray a B b xs).previous.previous.previous.previous.previous=
      gaussianExtendedSplitArray a B b xs := by
  rw [gaussian_exp_live_split_array_previous,gaussian_controlled_split_array_previous,
    gaussian_assembly_split_array_previous,gaussian_reduction_split_array_previous,
    gaussian_pi_split_array_previous]

private theorem extended_copy_bound (c B b k V O j : ℕ) (x y : GaussianDyadicScalar)
    (hj : j.size≤k) (hi : GaussianScalarBits x V) (ho : GaussianScalarBits y O) :
    8*(j.size+c.size+B.size+b.size+x.1.natAbs.size+x.2.natAbs.size+
      y.1.natAbs.size+y.2.natAbs.size+8)≤8*(k+c.size+B.size+b.size+2*V+2*O+8) := by
  obtain ⟨hxr,hxi⟩ := hi
  obtain ⟨hyr,hyi⟩ := ho
  omega

private theorem extended_scalar_point (c s b B V S : ℕ) (x : GaussianDyadicScalar)
    (hB : B=s+2) (hi : GaussianScalarBits x V)
    (hr : |(gaussianScalarDecode c x).re|≤((s+2:ℕ):ℝ))
    (hw : GaussianSplitAllWorkBounded c x B b (65536*S^3)) :
    let r := gaussianExtendedSplitCore c x B b
    r.previous=gaussianLoopScanSplitCore c x B b ∧ GaussianScalarBits x V ∧
    GaussianScalarBits r.previous.value.value (b+2*(s+2)+3) ∧
    r.previous.charge+r.extraCharge≤4194304*(2*b+16*s+160)*(65536*S^3+16)^2 := by
  dsimp only
  subst B
  have hcert := gaussian_extended_split_certificate c (s+2) b x
  have hT : gaussianSplitExpLoopSteps (s+2) b≤2*b+16*s+160 := by
    have h := gaussian_split_exp_loop_steps_bound (s+2) b
    omega
  have houtput := (gaussian_loop_scan_split_input_certificate c (s+2) b x hr).2.1
  have hout : GaussianScalarBits (gaussianExtendedSplitCore c x (s+2) b).previous.value.value (b+2*(s+2)+3) := by
    rw [hcert.1]
    exact houtput
  have hfee := (hcert.2 (65536*S^3) hw).trans
    (Nat.mul_le_mul_right ((65536*S^3+16)^2) (Nat.mul_le_mul_left 4194304 hT))
  with_reducible exact ⟨hcert.1,hi,hout,hfee⟩

private theorem extended_array_bound (c B b k V O E : ℕ)
    (xs : Vector GaussianDyadicScalar (2^k))
    (hi : ∀ j : Fin (2^k), GaussianScalarBits xs[j.val] V)
    (ho : ∀ j : Fin (2^k), GaussianScalarBits (gaussianExtendedSplitCore c xs[j.val] B b).previous.value.value O)
    (he : ∀ j : Fin (2^k), (gaussianExtendedSplitCore c xs[j.val] B b).previous.charge+
      (gaussianExtendedSplitCore c xs[j.val] B b).extraCharge≤E) :
    let H := c.size+B.size+b.size+(k+1)+8
    let Q := 8*(k+c.size+B.size+b.size+2*V+2*O+8)
    let r := gaussianExtendedSplitArray c B b xs
    r.previous.charge+r.extraCharge≤H+2^k*(E+Q) := by
  dsimp only
  let H := c.size+B.size+b.size+(k+1)+8
  let Q := 8*(k+c.size+B.size+b.size+2*V+2*O+8)
  let fee (j : Fin (2^k)) := (gaussianExtendedSplitCore c xs[j.val] B b).previous.charge
  let extra (j : Fin (2^k)) := (gaussianExtendedSplitCore c xs[j.val] B b).extraCharge
  let copy (j : Fin (2^k)) := 8*(j.val.size+c.size+B.size+b.size+
    xs[j.val].1.natAbs.size+xs[j.val].2.natAbs.size+
    (gaussianExtendedSplitCore c xs[j.val] B b).previous.value.value.1.natAbs.size+
    (gaussianExtendedSplitCore c xs[j.val] B b).previous.value.value.2.natAbs.size+8)
  have hcopy (j : Fin (2^k)) : copy j≤Q :=
    extended_copy_bound c B b k V O j.val xs[j.val]
      (gaussianExtendedSplitCore c xs[j.val] B b).previous.value.value
      (Nat.size_le.mpr j.isLt) (hi j) (ho j)
  have hcell (j : Fin (2^k)) : (fee j+extra j)+copy j≤E+Q := Nat.add_le_add (he j) (hcopy j)
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin (2^k)))) => hcell j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum
  have hsplit : (∑ j : Fin (2^k), ((fee j+extra j)+copy j))=
      (∑ j : Fin (2^k), (fee j+copy j))+(∑ j : Fin (2^k), extra j) := by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => Nat.add_right_comm _ _ _)
  have htotal : (H+(∑ j : Fin (2^k), (fee j+copy j)))+(∑ j : Fin (2^k), extra j)≤H+2^k*(E+Q) := by
    rw [Nat.add_assoc,←hsplit]
    exact Nat.add_le_add_left hsum H
  simp only [gaussianExtendedSplitArray,Vector.getElem_map,Nat.size_pow]
  with_reducible exact htotal

private theorem extended_array_actual_bound (c s b B k V S : ℕ)
    (xs : Vector GaussianDyadicScalar (2^k)) (hB : B=s+2)
    (hpoint : ∀ j : Fin (2^k),
      GaussianScalarBits xs[j.val] V ∧
      GaussianScalarBits (gaussianExtendedSplitCore c xs[j.val] B b).previous.value.value (b+2*(s+2)+3) ∧
      (gaussianExtendedSplitCore c xs[j.val] B b).previous.charge+
        (gaussianExtendedSplitCore c xs[j.val] B b).extraCharge≤4194304*(2*b+16*s+160)*(65536*S^3+16)^2) :
    let E := 4194304*(2*b+16*s+160)*(65536*S^3+16)^2
    let O := b+2*(s+2)+3
    let H := c.size+(s+2).size+b.size+(k+1)+8
    let Q := 8*(k+c.size+(s+2).size+b.size+2*V+2*O+8)
    let r := gaussianExtendedSplitArray c B b xs
    r.previous.charge+r.extraCharge≤H+2^k*(E+Q) := by
  dsimp only
  subst B
  with_reducible
    exact extended_array_bound c (s+2) b k V (b+2*(s+2)+3)
      (4194304*(2*b+16*s+160)*(65536*S^3+16)^2) xs
      (fun j => (hpoint j).1) (fun j => (hpoint j).2.1) (fun j => (hpoint j).2.2)

/-- Same actual extended-exp child TOTAL, including its previous loop charge
once and its extra setup/finish charge. Header/copies remain paid. Not pi,
reduction/assembly/split-setup, a retained-ledger identity or a peak bound. -/
theorem table_exp_noisy_extended_exp_charge (d t : ℕ) (input : GaussianDyadicArray d)
    (P : Polynomial ℂ) (δ : ℝ) (hδ : 0≤δ) (hdegree : P.natDegree≤d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1)
    (hnoise : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ)
    (hbudget : δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7)) :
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
  dsimp only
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
  have hw := table_exp_noisy_split_work d t input P δ hδ hdegree hP hnoise hbudget
  have hB : setup.splitBound=p.s+2 := hw.2.1
  have hrecord : child=gaussianExtendedSplitArray p.half setup.splitBound p.last xs :=
    table_exp_live_extended_record p.half setup.splitBound p.last xs
  have hpoint (j : Fin (2^p.k)) :
      let r := gaussianExtendedSplitCore p.half xs[j.val] setup.splitBound p.last
      r.previous=gaussianLoopScanSplitCore p.half xs[j.val] setup.splitBound p.last ∧
      GaussianScalarBits xs[j.val] V ∧ GaussianScalarBits r.previous.value.value O ∧
      r.previous.charge+r.extraCharge≤E := by
    have hx := hw.2.2.2 j
    with_reducible
      exact extended_scalar_point p.half p.s p.last setup.splitBound V S xs[j.val]
        hB hx.1 hx.2.1 hx.2.2.2
  have harray : (gaussianExtendedSplitArray p.half setup.splitBound p.last xs).previous.charge+
      (gaussianExtendedSplitArray p.half setup.splitBound p.last xs).extraCharge≤H+2^p.k*(E+Q) := by
    with_reducible
      exact extended_array_actual_bound p.half p.s p.last setup.splitBound p.k V S xs hB (fun j => (hpoint j).2)
  have hfee : child.previous.charge+child.extraCharge=
      (gaussianExtendedSplitArray p.half setup.splitBound p.last xs).previous.charge+
        (gaussianExtendedSplitArray p.half setup.splitBound p.last xs).extraCharge :=
    congrArg (fun r : GaussianExpExtension (GaussianScanLogArrayRun (2^p.k)) => r.previous.charge+r.extraCharge) hrecord
  with_reducible exact ⟨hB,hrecord,hpoint,hfee.trans_le harray⟩

end
end QuantumAlgorithmResearch.QSPZeroMarginDeflation
