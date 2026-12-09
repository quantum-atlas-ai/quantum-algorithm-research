import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyTableSplitWork
set_option backward.isDefEq.respectTransparency false
/-! # Actual four-exp-loop array fee, including its boundary scans

Whole subrecord equality retains the LIVE array's loop-scan charge. Its
header, indices and input/output copies are NOT free. This child scope is
not the retained splitExpCharge aggregate or a complete native split tariff.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
noncomputable section
open Polynomial Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- Whole six-layer child record, including values AND array scan charge.
The empty vector still pays its header; no source/accuracy premise is needed. -/
theorem table_exp_live_split_loop_record (a B b : ℕ) {m : ℕ}
    (xs : Vector GaussianDyadicScalar m) :
    (gaussianExpLiveSplitArray a B b xs).previous.previous.previous.previous.previous.previous=
      gaussianLoopScanSplitArray a B b xs := by
  rw [gaussian_exp_live_split_array_previous,gaussian_controlled_split_array_previous,
    gaussian_assembly_split_array_previous,gaussian_reduction_split_array_previous,
    gaussian_pi_split_array_previous,gaussian_extended_split_array_previous]

private theorem split_loop_scalar_bound (c s b S : ℕ) (x : GaussianDyadicScalar)
    (hw : GaussianSplitAllWorkBounded c x (s+2) b (65536*S^3)) :
    let T₀ := 2*b+16*s+160
    gaussianSplitExpLoopSteps (s+2) b≤T₀ ∧
    (gaussianLoopScanSplitCore c x (s+2) b).charge≤32768*T₀*(65536*S^3+2*T₀+8)^2 := by
  let T := gaussianSplitExpLoopSteps (s+2) b
  let T₀ := 2*b+16*s+160
  have hT : T≤T₀ := by
    have h := gaussian_split_exp_loop_steps_bound (s+2) b
    dsimp only [T,T₀]
    omega
  have hs : T.size≤T₀ := (Nat.size_le.mpr Nat.lt_two_pow_self : T.size≤T).trans hT
  have hc := (gaussian_loop_scan_split_core_certificate c (s+2) b x).2 (65536*S^3) hw
  refine ⟨hT,?_⟩
  exact hc.trans (by dsimp only [T,T₀] at hT hs ⊢;gcongr)

private theorem split_copy_bound (c B b k V O j : ℕ) (x y : GaussianDyadicScalar)
    (hj : j.size≤k) (hi : GaussianScalarBits x V) (ho : GaussianScalarBits y O) :
    8*(j.size+c.size+B.size+b.size+x.1.natAbs.size+x.2.natAbs.size+
      y.1.natAbs.size+y.2.natAbs.size+8)≤8*(k+c.size+B.size+b.size+2*V+2*O+8) := by
  obtain ⟨hxr,hxi⟩ := hi
  obtain ⟨hyr,hyi⟩ := ho
  omega

private theorem split_loop_array_bound (c B b k V O C : ℕ)
    (xs : Vector GaussianDyadicScalar (2^k))
    (hi : ∀ j : Fin (2^k), GaussianScalarBits xs[j.val] V)
    (ho : ∀ j : Fin (2^k), GaussianScalarBits (gaussianLoopScanSplitCore c xs[j.val] B b).value.value O)
    (hc : ∀ j : Fin (2^k), (gaussianLoopScanSplitCore c xs[j.val] B b).charge≤C) :
    let H := c.size+B.size+b.size+(k+1)+8
    let Q := 8*(k+c.size+B.size+b.size+2*V+2*O+8)
    (gaussianLoopScanSplitArray c B b xs).charge≤H+2^k*(C+Q) := by
  dsimp only
  let H := c.size+B.size+b.size+(k+1)+8
  let Q := 8*(k+c.size+B.size+b.size+2*V+2*O+8)
  have hcell (j : Fin (2^k)) :
      (gaussianLoopScanSplitCore c xs[j.val] B b).charge+
        8*(j.val.size+c.size+B.size+b.size+xs[j.val].1.natAbs.size+xs[j.val].2.natAbs.size+
          (gaussianLoopScanSplitCore c xs[j.val] B b).value.value.1.natAbs.size+
          (gaussianLoopScanSplitCore c xs[j.val] B b).value.value.2.natAbs.size+8)≤C+Q := by
    exact Nat.add_le_add (hc j)
      (split_copy_bound c B b k V O j.val xs[j.val]
        (gaussianLoopScanSplitCore c xs[j.val] B b).value.value
        (Nat.size_le.mpr j.isLt) (hi j) (ho j))
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin (2^k)))) => hcell j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum
  simp only [gaussianLoopScanSplitArray,Vector.getElem_map,Nat.size_pow]
  with_reducible exact Nat.add_le_add_left hsum H

private theorem split_loop_point (c s b B V S : ℕ) (x : GaussianDyadicScalar)
    (hB : B=s+2) (hi : GaussianScalarBits x V)
    (hr : |(gaussianScalarDecode c x).re|≤((s+2:ℕ):ℝ))
    (hw : GaussianSplitAllWorkBounded c x B b (65536*S^3)) :
    GaussianScalarBits x V ∧
    GaussianScalarBits (gaussianLoopScanSplitCore c x B b).value.value (b+2*(s+2)+3) ∧
    (gaussianLoopScanSplitCore c x B b).charge≤
      32768*(2*b+16*s+160)*(65536*S^3+2*(2*b+16*s+160)+8)^2 := by
  subst B
  exact ⟨hi,(gaussian_loop_scan_split_input_certificate c (s+2) b x hr).2.1,
    (split_loop_scalar_bound c s b S x hw).2⟩

private theorem split_loop_array_actual_bound (c s b B k V S : ℕ)
    (xs : Vector GaussianDyadicScalar (2^k)) (hB : B=s+2)
    (hpoint : ∀ j : Fin (2^k), GaussianScalarBits xs[j.val] V ∧
      GaussianScalarBits (gaussianLoopScanSplitCore c xs[j.val] B b).value.value (b+2*(s+2)+3) ∧
      (gaussianLoopScanSplitCore c xs[j.val] B b).charge≤
        32768*(2*b+16*s+160)*(65536*S^3+2*(2*b+16*s+160)+8)^2) :
    let C := 32768*(2*b+16*s+160)*(65536*S^3+2*(2*b+16*s+160)+8)^2
    let O := b+2*(s+2)+3
    let H := c.size+(s+2).size+b.size+(k+1)+8
    let Q := 8*(k+c.size+(s+2).size+b.size+2*V+2*O+8)
    (gaussianLoopScanSplitArray c B b xs).charge≤H+2^k*(C+Q) := by
  dsimp only
  subst B
  with_reducible
    exact split_loop_array_bound c (s+2) b k V (b+2*(s+2)+3)
      (32768*(2*b+16*s+160)*(65536*S^3+2*(2*b+16*s+160)+8)^2) xs
      (fun j => (hpoint j).1) (fun j => (hpoint j).2.1) (fun j => (hpoint j).2.2)

/-- Same actual LIVE child: four exponential loops plus array header/copies.
Pi/reduction/angle/finish/product, extended-exp scaffolding, assembly/setup,
other retained fields and primitive/lifetime peaks are outside this charge. -/
theorem table_exp_noisy_split_loop_charge (d t : ℕ) (input : GaussianDyadicArray d)
    (P : Polynomial ℂ) (δ : ℝ) (hδ : 0≤δ) (hdegree : P.natDegree≤d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1)
    (hnoise : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ)
    (hbudget : δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7)) :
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
  dsimp only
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
  have hw := table_exp_noisy_split_work d t input P δ hδ hdegree hP hnoise hbudget
  have hB : setup.splitBound=p.s+2 := hw.2.1
  have hrecord : child=gaussianLoopScanSplitArray p.half setup.splitBound p.last xs :=
    table_exp_live_split_loop_record p.half setup.splitBound p.last xs
  have hpoint (j : Fin (2^p.k)) :
      GaussianScalarBits xs[j.val] V ∧
      GaussianScalarBits (gaussianLoopScanSplitCore p.half xs[j.val] setup.splitBound p.last).value.value O ∧
      (gaussianLoopScanSplitCore p.half xs[j.val] setup.splitBound p.last).charge≤C := by
    have hx := hw.2.2.2 j
    with_reducible
      exact split_loop_point p.half p.s p.last setup.splitBound V S xs[j.val]
        hB hx.1 hx.2.1 hx.2.2.2
  have hsteps : gaussianSplitExpLoopSteps setup.splitBound p.last≤T₀ := by
    rw [hB]
    have h := gaussian_split_exp_loop_steps_bound (p.s+2) p.last
    dsimp only [T₀]
    omega
  have harray : (gaussianLoopScanSplitArray p.half setup.splitBound p.last xs).charge≤H+2^p.k*(C+Q) := by
    with_reducible exact split_loop_array_actual_bound p.half p.s p.last setup.splitBound p.k V S xs hB hpoint
  have hcharge : child.charge=(gaussianLoopScanSplitArray p.half setup.splitBound p.last xs).charge :=
    congrArg (fun r : GaussianScanLogArrayRun (2^p.k) => r.charge) hrecord
  with_reducible exact ⟨hB,hrecord,hsteps,hpoint,hcharge.trans_le harray⟩

end
end QuantumAlgorithmResearch.QSPZeroMarginDeflation
