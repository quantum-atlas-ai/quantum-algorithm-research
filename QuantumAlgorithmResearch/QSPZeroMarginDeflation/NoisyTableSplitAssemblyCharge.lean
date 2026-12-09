import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyTableSplitReductionCharge
set_option backward.isDefEq.respectTransparency false
/-! # Actual split assembly and a nonoverlapping numerical-field total

Assembly pays phase-finish conversions/clamps, the complex product and final
shifts. The selected total combines exp, pi/reduction, assembly and old array
boundaries once. Split precision/counter setup, tables, ledger bridges and
primitive/lifetime peaks are NOT consequences of this selected-field bound.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
noncomputable section
open Polynomial Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- Whole second child: the assembly fee and every previous fee survive. -/
theorem table_exp_live_split_assembly_record (a B b : ℕ) {m : ℕ}
    (xs : Vector GaussianDyadicScalar m) :
    (gaussianExpLiveSplitArray a B b xs).previous.previous=
      gaussianAssemblySplitArray a B b xs := by
  rw [gaussian_exp_live_split_array_previous,gaussian_controlled_split_array_previous]

private theorem split_assembly_array_bound (c B b k A : ℕ) (xs : Vector GaussianDyadicScalar (2^k))
    (hc : ∀ j : Fin (2^k), (gaussianAssemblySplitCore c xs[j.val] B b).assemblyCharge≤A) :
    (gaussianAssemblySplitArray c B b xs).assemblyCharge≤2^k*A := by
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin (2^k)))) => hc j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum
  simp only [gaussianAssemblySplitArray,Vector.getElem_map]
  with_reducible exact hsum

/-- Same assembly calls, using the internally derived work budget. This new
field already pays split phase-finish/product/shifts, not only multiplication. -/
theorem table_exp_noisy_split_assembly_charge (d t : ℕ) (input : GaussianDyadicArray d)
    (P : Polynomial ℂ) (δ : ℝ) (hδ : 0≤δ) (hdegree : P.natDegree≤d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1)
    (hnoise : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ)
    (hbudget : δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7)) :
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
  dsimp only
  let p := (gramCauchyDegreePlan d t).value
  let stages := tableExpRetainedStages d t input
  let setup := (gaussianOuterSetupLifetime p).previous.value
  let xs := stages.third.binary.run.values
  let samples := gaussianExpLiveSplitArray p.half setup.splitBound p.last xs
  let child := samples.previous.previous
  let V := 2*p.half+2*p.k+p.s+5
  let S := p.half+p.last+p.s+V+82
  let A := 16777216*(65536*S^3+16)^2
  have hw := table_exp_noisy_split_work d t input P δ hδ hdegree hP hnoise hbudget
  have hB : setup.splitBound=p.s+2 := hw.2.1
  have hrecord : child=gaussianAssemblySplitArray p.half setup.splitBound p.last xs :=
    table_exp_live_split_assembly_record p.half setup.splitBound p.last xs
  have hpoint (j : Fin (2^p.k)) :
      let r := gaussianAssemblySplitCore p.half xs[j.val] setup.splitBound p.last
      r.previous=gaussianReductionSplitCore p.half xs[j.val] setup.splitBound p.last ∧ r.assemblyCharge≤A := by
    have hcert := gaussian_assembly_split_certificate p.half setup.splitBound p.last xs[j.val]
    with_reducible exact ⟨hcert.1,hcert.2 (65536*S^3) (hw.2.2.2 j).2.2.2⟩
  have harray : (gaussianAssemblySplitArray p.half setup.splitBound p.last xs).assemblyCharge≤2^p.k*A :=
    split_assembly_array_bound p.half setup.splitBound p.last p.k A xs (fun j => (hpoint j).2)
  have hfee := congrArg
    (fun r : GaussianAssemblyExtension (GaussianReductionExtension (GaussianPiExtension (GaussianExpExtension (GaussianScanLogArrayRun (2^p.k))))) => r.assemblyCharge) hrecord
  have hsum : child.assemblyCharge=(∑ j : Fin (2^p.k), (gaussianAssemblySplitCore p.half xs[j.val] setup.splitBound p.last).assemblyCharge) := by
    apply hfee.trans
    simp only [gaussianAssemblySplitArray,Vector.getElem_map]
    with_reducible rfl
  with_reducible exact ⟨hB,hrecord,hpoint,hsum,hfee.trans_le harray⟩

private theorem selected_fee_sum_bound (N H E Q M A loop extra pi red assembly : ℕ)
    (he : loop+extra≤H+N*(E+Q)) (hr : pi+red≤N*M) (ha : assembly≤N*A) :
    loop+extra+pi+red+assembly≤H+N*(E+Q+M+A) := by
  calc
    _ = ((loop+extra)+(pi+red))+assembly := by omega
    _ ≤ (H+N*(E+Q)+N*M)+N*A := Nat.add_le_add (Nat.add_le_add he hr) ha
    _ = _ := by ring

/-- Selected numerical fees from one actual second child. E includes loops,
M includes pi, and A includes split phase finish/product/shifts. Header/copy
is paid once. Not the entire producer, setup, table, ledger or peak contract. -/
theorem table_exp_noisy_split_numeric_total (d t : ℕ) (input : GaussianDyadicArray d)
    (P : Polynomial ℂ) (δ : ℝ) (hδ : 0≤δ) (hdegree : P.natDegree≤d)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖≤1)
    (hnoise : (∑ i : Fin (d+1), ‖P.coeff i.val-gaussianDyadicDecode (gaussianArrayInput input) i‖)≤δ)
    (hbudget : δ≤1/(2:ℝ)^((gramCauchyDegreePlan d t).value.s+(gramCauchyDegreePlan d t).value.log+7)) :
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
  dsimp only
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
  have he := table_exp_noisy_extended_exp_charge d t input P δ hδ hdegree hP hnoise hbudget
  have hr := table_exp_noisy_split_reduction_charge d t input P δ hδ hdegree hP hnoise hbudget
  have ha := table_exp_noisy_split_assembly_charge d t input P δ hδ hdegree hP hnoise hbudget
  have hefee : child.previous.previous.previous.previous.charge+child.previous.previous.previous.extraCharge≤H+2^p.k*(E+Q) := by
    with_reducible exact he.2.2.2
  have hrfee : child.previous.previous.piCharge+child.previous.reductionCharge≤2^p.k*M := by
    with_reducible exact hr.2.2.2.2.2.2
  have hafee : child.assemblyCharge≤2^p.k*A := by
    with_reducible exact ha.2.2.2.2
  with_reducible
    exact selected_fee_sum_bound (2^p.k) H E Q M A
      child.previous.previous.previous.previous.charge child.previous.previous.previous.extraCharge
      child.previous.previous.piCharge child.previous.reductionCharge child.assemblyCharge hefee hrfee hafee

end
end QuantumAlgorithmResearch.QSPZeroMarginDeflation
