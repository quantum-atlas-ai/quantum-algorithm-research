import QuantumAlgorithmResearch.CouplingCPCharacterization.GraphNumberedFrame
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # The retry's uniform fibre is the original coherent fresh-label frame -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical

private theorem sum_quad_comm {A B C D M : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [AddCommMonoid M] (f : A → B → C → D → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc
    _ = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := by
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_comm

private theorem label_wire_injective (n q degree : ℕ) : Function.Injective (compilerLabelWire n q degree) := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  dsimp [compilerLabelWire] at hv
  omega

theorem graphEncode_labelFill (n q degree : ℕ) (x : SpinConfig n) (j : Fin (2 ^ q)) :
    labelFill (compilerLabelWire n q degree) (graphEncode n q degree x (fun _ => false)) j =
      graphEncode n q degree x (fun i => j.val.testBit i.val) := by
  funext w
  by_cases hw : w ∈ compilerOldLabelWires n q degree
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    rw [labelFill_on _ (label_wire_injective n q degree), graphEncode_label]
  · rw [labelFill_off _ _ _ w hw]
    have hc := congrFun (graphEncode_oldLabelCleared n q degree x (fun i => j.val.testBit i.val)) w
    simpa only [labelCleared, if_neg hw] using hc.symm

/-- The accepted numeric labels are exactly Fin n, at the actual emitter
addresses. This is a finite sum identity, not an executed enumeration. -/
theorem graphEncode_selectedFiber (n q degree : ℕ) (hq : n ≤ 2 ^ q) (x : SpinConfig n) :
    labelSelectedFiber (compilerLabelWire n q degree) (graphEncode n q degree x (fun _ => false)) n 1 =
      ∑ site : Fin n, Qatlib.Foundations.PureStateMath.Ket (graphEncode n q degree x (graphSiteLabel q site)) := by
  unfold labelSelectedFiber
  have ht (j : Fin (2 ^ q)) :
      (if (if j.val < n then (1 : Fin 2) else 0) = 1 then
        Qatlib.Foundations.PureStateMath.Ket (labelFill (compilerLabelWire n q degree) (graphEncode n q degree x (fun _ => false)) j) else 0) =
      if j.val < n then Qatlib.Foundations.PureStateMath.Ket (graphEncode n q degree x (fun i => j.val.testBit i.val)) else 0 := by
    by_cases hj : j.val < n <;> simp [hj, graphEncode_labelFill]
  simp_rw [ht]
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin n))
  · intro j _
    exact Finset.mem_univ _
  · intro j _ k _ h
    exact Fin.ext (congrArg (fun z : Fin n => z.val) h)
  · intro site _
    refine ⟨⟨site.val, site.isLt.trans_le hq⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact site.isLt
  · intro j _
    rfl

/-- Mathematical coherent fresh-label output. Every label pair has coefficient
1/n. This specifies the ideal target of the actual retry, not a free loader. -/
noncomputable def graphUniformLabelOperator {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (A : Matrix (ColouredConfig G) (ColouredConfig G) ℂ) :
    Operator (2 ^ compilerQubits n q degree) :=
  (n : ℂ)⁻¹ • ∑ l : Fin n, ∑ k : Fin n,
    graphEncodedOperator G q degree (graphSiteLabel q l) (graphSiteLabel q k) A

noncomputable def graphUniformRawFrame {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (Y : Matrix (ColouredConfig G × Fin r) (ColouredConfig G × Fin r) ℂ) :
    Matrix (Fin (2 ^ compilerQubits n q degree) × Fin r) (Fin (2 ^ compilerQubits n q degree) × Fin r) ℂ :=
  fun a b => graphUniformLabelOperator G q degree (fun x y => Y (x,a.2) (y,b.2)) a.1 b.1

theorem graphUniformRawFrame_numbered {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hq : n ≤ 2 ^ q)
    (Y : Matrix (ColouredConfig G × Fin r) (ColouredConfig G × Fin r) ℂ) :
    graphUniformRawFrame G q degree Y =
      labelUniformRawFrame (compilerLabelWire n q degree)
        (graphNumberedBasis G q degree (fun _ => false)) n (graphNumberedReference G Y) := by
  ext a b
  unfold graphUniformRawFrame graphUniformLabelOperator labelUniformRawFrame
  simp only [graphNumberedBasis, graphNumberedReference, Matrix.reindex_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply]
  simp_rw [graphEncode_selectedFiber n q degree hq, labelPair_sum, labelPair_ket]
  simp only [graphEncodedOperator, Finset.smul_sum, smul_smul]
  simp_rw [← Equiv.sum_comp (graphNumbering G).symm]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [mul_comm (n : ℂ)⁻¹]
  exact sum_quad_comm _

/-- The coherent output frame is precisely the original augmented lift's
encoding, with the actual old-label blocks and normalized law. -/
theorem graphUniform_original_operator {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q degree : ℕ) (hn : 0 < n) (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) :
    graphUniformLabelOperator G q degree (preRefreshGraphMap G A) =
      augmentedGraphEncodedOperator G q degree
        (General.weightedLift (augmentedGraphSource G hn) (augmentedGraphStationaryLaw G hn) A) := by
  unfold graphUniformLabelOperator augmentedGraphEncodedOperator graphEncodedOperator
  simp only [Fintype.sum_prod_type]
  simp_rw [preRefreshGraphMap_original, div_eq_mul_inv, mul_smul]
  simp only [Finset.smul_sum, smul_smul]
  simp_rw [mul_comm (n : ℂ)⁻¹]
  calc
    _ = ∑ x : ColouredConfig G, ∑ y : ColouredConfig G, ∑ l : Fin n, ∑ k : Fin n,
      (preRefreshGraphMap G A x y * (n : ℂ)⁻¹) •
        Matrix.single (bitVecEquiv _ (graphEncode n q degree x.val (graphSiteLabel q l)))
          (bitVecEquiv _ (graphEncode n q degree y.val (graphSiteLabel q k))) (1 : ℂ) := sum_quad_comm _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
