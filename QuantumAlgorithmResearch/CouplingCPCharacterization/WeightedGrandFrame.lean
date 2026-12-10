import QuantumAlgorithmResearch.CouplingCPCharacterization.LookupGrandWeights
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGPartialWord
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGWordTransport
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.OperatorErrors.OperatorError
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.ReferenceError.RefTraceError

/-! Original grand-source coefficient frames for weighted-complete partial
lists. The retained old input gives orthogonal error blocks, with no logical
dimension factor. The numerical coefficients are the unchanged actual finite
count formula; zero seeds and their positive finite approximations remain.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.WeightedGrandFrame
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker
variable {n κ s : ℕ} {S : CouplingSource (Fin n)}
section Primitive
variable (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : WeightedGrandSlots G s)
variable (D : GrandNumericalFields n κ)
variable (hp : ∀ r, 0 < (D.probability r).2) (hd : ∀ x a, 0 < (D.ratio x a).2)
variable (C ep er : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
variable (hC : ∀ x a, π.prob x/π.prob a ≤ C)
variable (hpe : ∀ r, |D.probabilityValue r-G.probability r| ≤ ep)
variable (hre : ∀ x a, |D.ratioValue x a-π.prob x/π.prob a| ≤ er)
variable (scale : ℕ) (hscale : 0 < scale)
variable (hsmall : ((κ*s : ℕ) : ℝ)*(C*ep+er+ep*er+1/(scale : ℝ)) < 1)
include hp hd hC0 hep her hC hpe hre hscale hsmall

/-- Primitive classical probability/ratio accuracy derives both isometries
and the full rectangular error; neither a correct-output certificate nor an
unweighted complete list for zero seeds is an input. -/
theorem primitive_frame_endpoint :
    let W := FiniteWeights.columnFrame (fun a i =>
      (Real.sqrt (LookupGrandWeights.normalizedSlot P.lookup D scale a i) : ℂ))
    let V := FiniteWeights.columnFrame (fun a i =>
      (Real.sqrt (WeightedGrandSlots.originalSlotWeight G π P a i) : ℂ))
    W.conjTranspose*W=1 ∧ V.conjTranspose*V=1 ∧
      ‖W-V‖ ≤ Real.sqrt (2*((κ*s : ℕ) : ℝ)*(C*ep+er+ep*er+1/(scale : ℝ))) := by
  dsimp only
  have hc (a : Fin n) := LookupGrandWeights.normalized_counts_endpoint G π P D hp hd
    scale hscale (C*ep+er+ep*er)
    (LookupGrandWeights.slotValue_error_of_primitive G π P D hp hd C ep er hC0 hep her
      hC hpe hre) hsmall a
  refine ⟨?_,?_,?_⟩
  · exact FiniteWeights.sqrtFrame_isometry _ (fun a i => (hc a).2.2.1 i)
      (fun a => (hc a).2.1)
  · exact FiniteWeights.sqrtFrame_isometry _
      (WeightedGrandSlots.originalSlotWeight_nonneg G π P)
      (WeightedGrandSlots.originalSlotWeight_sum G π P)
  · exact FiniteWeights.sqrtFrame_error_le _ _ _ (by positivity) (fun a => (hc a).2.2.2)

/-- Arbitrary finite reference, including the empty reference, with the same
bound and all retained coefficient-frame rows. -/
theorem primitive_reference_error {Ref : Type} [Fintype Ref] [DecidableEq Ref] :
    let W := FiniteWeights.columnFrame (fun a i =>
      (Real.sqrt (LookupGrandWeights.normalizedSlot P.lookup D scale a i) : ℂ))
    let V := FiniteWeights.columnFrame (fun a i =>
      (Real.sqrt (WeightedGrandSlots.originalSlotWeight G π P a i) : ℂ))
    ‖(W-V) ⊗ₖ (1 : Matrix Ref Ref ℂ)‖ ≤
      Real.sqrt (2*((κ*s : ℕ) : ℝ)*(C*ep+er+ep*er+1/(scale : ℝ))) := by
  dsimp only
  have he := (primitive_frame_endpoint G π P D hp hd C ep er hC0 hep her hC hpe hre
    scale hscale hsmall).2.2
  calc
    _ ≤ ‖FiniteWeights.columnFrame (fun a i =>
          (Real.sqrt (LookupGrandWeights.normalizedSlot P.lookup D scale a i) : ℂ))-
        FiniteWeights.columnFrame (fun a i =>
          (Real.sqrt (WeightedGrandSlots.originalSlotWeight G π P a i) : ℂ))‖*
        ‖(1 : Matrix Ref Ref ℂ)‖ := Qatlib.Concepts.ReferenceError.RefTraceError.l2_norm_kronecker_le _ _
    _ ≤ ‖FiniteWeights.columnFrame (fun a i =>
          (Real.sqrt (LookupGrandWeights.normalizedSlot P.lookup D scale a i) : ℂ))-
        FiniteWeights.columnFrame (fun a i =>
          (Real.sqrt (WeightedGrandSlots.originalSlotWeight G π P a i) : ℂ))‖*1 :=
      mul_le_mul_of_nonneg_left Qatlib.Foundations.OperatorErrors.OperatorError.l2_norm_one_le (norm_nonneg _)
    _ ≤ _ := by simpa only [mul_one] using he

end Primitive

section Physical
open GrandDAGScan GrandDAGWord
variable {b J R L : ℕ}
variable (image : GrandDAGBlock (b+R) (Fin b)) (pre : Preimage b R J)

private theorem before_coefficients
    (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L) (bg : Reg L)
    (c : Fin n → (Fin κ × Fin (2^J)) → ℂ) (v : Reg L) (a : Fin n) :
    (before (n:=n) (κ:=κ) image pre e bg*FiniteWeights.columnFrame c) v a =
      ∑ r, ∑ j, (c a (r,j) • Qatlib.Foundations.PureStateMath.Ket (beforeBasis image pre e bg a (r,j))) v := by
  simp only [Matrix.mul_apply, before, FiniteWeights.columnFrame, Fintype.sum_prod_type,
    Pi.smul_apply, smul_eq_mul, Qatlib.Foundations.PureStateMath.Ket, mul_ite, mul_zero]
  rw [Finset.sum_eq_single a]
  · simp
  · intro old _ hoa
    simp [hoa]
  · intro h
    exact False.elim (h (Finset.mem_univ a))

variable (G : GrandRepresentation S κ) (π : StationaryLaw S)
variable (P : WeightedGrandSlots G (2^J))
variable (h : MatchesLookup G P.lookup image pre)
include h

omit h in
private noncomputable def coefficientStack
    (lookup : Fin n → Fin κ → Fin (2^J) → Option (Fin n))
    (c : Fin n → (Fin κ × Fin (2^J)) → ℂ) : Matrix (Fin n × Fin κ) (Fin n) ℂ :=
  fun p a => ∑ j, if lookup a p.2 j=some p.1 then c a (p.2,j) else 0

private theorem supported_frame_weighted
    (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L) (bg : Reg L)
    (c : Fin n → (Fin κ × Fin (2^J)) → ℂ)
    (hc : ∀ a i, P.lookup a i.1 i.2=none → c a i=0) :
    finiteCodeWordMatrix L (code image pre e)*before (n:=n) (κ:=κ) image pre e bg*
        FiniteWeights.columnFrame c =
      after (n:=n) (κ:=κ) image pre e bg*coefficientStack P.lookup c := by
  classical
  rw [Matrix.mul_assoc]
  ext v a
  change (finiteCodeWordMatrix L (code image pre e) *ᵥ
    (fun t => (before (n:=n) (κ:=κ) image pre e bg*FiniteWeights.columnFrame c) t a)) v = _
  simp_rw [before_coefficients image pre e bg c]
  simp only [← Finset.sum_apply]
  change (finiteCodeWordMatrix L (code image pre e) *ᵥ
    (∑ r, ∑ j, c a (r,j) • Qatlib.Foundations.PureStateMath.Ket (beforeBasis image pre e bg a (r,j)))) v = _
  rw [Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_sum, Matrix.mulVec_smul]
  have he (r : Fin κ) (j : Fin (2^J)) :
      c a (r,j) • (finiteCodeWordMatrix L (code image pre e) *ᵥ
        Qatlib.Foundations.PureStateMath.Ket (beforeBasis image pre e bg a (r,j))) =
      ∑ x, (if P.lookup a r j=some x then c a (r,j) else 0) •
        Qatlib.Foundations.PureStateMath.Ket (afterBasis image pre e bg x r) := by
    cases hj : P.lookup a r j with
    | none => simp [hc a (r,j) hj]
    | some x =>
      have hb := basis_source_partial image pre G P.toPartialGrandSlots h e bg a r j x hj
      have ha : finiteCodeWordMatrix L (code image pre e) *ᵥ
          Qatlib.Foundations.PureStateMath.Ket (beforeBasis image pre e bg a (r,j)) = Qatlib.Foundations.PureStateMath.Ket (afterBasis image pre e bg x r) := by
        simpa only [beforeBasis, afterBasis, ApplyGate] using hb
      rw [ha]
      simp
  simp_rw [he]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.mul_apply, after, coefficientStack, Fintype.sum_prod_type, Finset.mul_sum, Qatlib.Foundations.PureStateMath.Ket]
  conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- The unchanged actual copy/scanner word carries the original weighted
coefficient frame to the same original grand Kraus stack. Completeness is
used only for positive seeds; zero seeds vanish before reindexing. -/
theorem original_frame_weighted
    (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L) (bg : Reg L) :
    finiteCodeWordMatrix L (code image pre e)*before (n:=n) (κ:=κ) image pre e bg*
        FiniteWeights.columnFrame (fun a i =>
          (Real.sqrt (WeightedGrandSlots.originalSlotWeight G π P a i) : ℂ)) =
      after (n:=n) (κ:=κ) image pre e bg*grandKrausStack G π := by
  classical
  let c := fun a i => (Real.sqrt (WeightedGrandSlots.originalSlotWeight G π P a i) : ℂ)
  have hs := supported_frame_weighted image pre G P h e bg c
    (by intro a i hi; simp [c, WeightedGrandSlots.originalSlotWeight, hi])
  have hk : coefficientStack P.lookup c=grandKrausStack G π := by
    ext p a
    obtain ⟨x,r⟩ := p
    change (∑ j, if P.lookup a r j=some x then c a (r,j) else 0)=seedKraus G π r x a
    by_cases hp : 0 < G.probability r
    · by_cases hx : G.image r x=a
      · obtain ⟨j,hj⟩ := P.complete_pos r hp x
        rw [hx] at hj
        rw [Finset.sum_eq_single j]
        · simp only [hj, if_true]
          exact WeightedGrandSlots.originalSlotWeight_sqrt G π P a r j x hj
        · intro k _ hkj
          rw [if_neg]
          intro hh
          exact hkj (P.nodup a r k j x hh hj)
        · intro hh
          exact False.elim (hh (Finset.mem_univ j))
      · have hn (j : Fin (2^J)) : P.lookup a r j≠some x := fun hj => hx (P.sound a r j x hj)
        simp [hn, seedKraus, hx]
    · have hz : G.probability r=0 := le_antisymm (le_of_not_gt hp) (G.nonneg r)
      have hc0 (j : Fin (2^J)) : c a (r,j)=0 := by
        cases hj : P.lookup a r j <;> simp [c, WeightedGrandSlots.originalSlotWeight, hj, hz]
      have hk0 : seedKraus G π r x a=0 := congrFun (congrFun (seedKraus_zero G π r hz) x) a
      rw [hk0]
      exact Finset.sum_eq_zero (fun j _ => by simp only [hc0 j, ite_self])
  simpa only [hk] using hs

/-- Primitive coefficient error through the same full physical cleanup word,
to the original Kraus stack. The background is fixed and all physical output
rows and arbitrary finite reference systems are retained. -/
theorem cleanup_reference_error {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L) (bg : Reg L)
    (D : GrandNumericalFields n κ)
    (hp : ∀ r, 0 < (D.probability r).2) (hd : ∀ x a, 0 < (D.ratio x a).2)
    (C ep er : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
    (hC : ∀ x a, π.prob x/π.prob a ≤ C)
    (hpe : ∀ r, |D.probabilityValue r-G.probability r| ≤ ep)
    (hre : ∀ x a, |D.ratioValue x a-π.prob x/π.prob a| ≤ er)
    (scale : ℕ) (hscale : 0 < scale)
    (hsmall : ((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/(scale : ℝ)) < 1) :
    let W := FiniteWeights.columnFrame (fun a i =>
      (Real.sqrt (LookupGrandWeights.normalizedSlot P.lookup D scale a i) : ℂ))
    ‖((finiteCodeWordMatrix L (code image pre e)*before (n:=n) (κ:=κ) image pre e bg*W-
        after (n:=n) (κ:=κ) image pre e bg*grandKrausStack G π) ⊗ₖ
        (1 : Matrix Ref Ref ℂ))‖ ≤
      Real.sqrt (2*((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/(scale : ℝ))) := by
  dsimp only
  let M := inputImage (n:=n) (κ:=κ) image pre e bg
  let W := FiniteWeights.columnFrame (fun a i =>
    (Real.sqrt (LookupGrandWeights.normalizedSlot P.lookup D scale a i) : ℂ))
  let V := FiniteWeights.columnFrame (fun a i =>
    (Real.sqrt (WeightedGrandSlots.originalSlotWeight G π P a i) : ℂ))
  have hM : M.conjTranspose*M=1 := inputImage_gram image pre e bg h.state_capacity h.seed_capacity
  have hn : ‖M‖ ≤ 1 := by
    have hh : ‖M‖*‖M‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self,hM]
      exact Qatlib.Foundations.OperatorErrors.OperatorError.l2_norm_one_le
    nlinarith [norm_nonneg M]
  have hnR : ‖M ⊗ₖ (1 : Matrix Ref Ref ℂ)‖ ≤ 1 := by
    calc
      _ ≤ ‖M‖*‖(1 : Matrix Ref Ref ℂ)‖ := Qatlib.Concepts.ReferenceError.RefTraceError.l2_norm_kronecker_le _ _
      _ ≤ 1*1 := mul_le_mul hn Qatlib.Foundations.OperatorErrors.OperatorError.l2_norm_one_le (norm_nonneg _) (by norm_num)
      _ = 1 := one_mul 1
  have hv : M*V=after (n:=n) (κ:=κ) image pre e bg*grandKrausStack G π :=
    original_frame_weighted image pre G π P h e bg
  have hf : ((M*W-after (n:=n) (κ:=κ) image pre e bg*grandKrausStack G π) ⊗ₖ
        (1 : Matrix Ref Ref ℂ)) =
      (M ⊗ₖ (1 : Matrix Ref Ref ℂ))*((W-V) ⊗ₖ (1 : Matrix Ref Ref ℂ)) := by
    rw [← hv,← Matrix.mul_sub,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  change ‖((M*W-after (n:=n) (κ:=κ) image pre e bg*grandKrausStack G π) ⊗ₖ
    (1 : Matrix Ref Ref ℂ))‖ ≤ _
  rw [hf]
  have he := primitive_reference_error (Ref:=Ref) G π P D hp hd C ep er hC0 hep her hC hpe hre
    scale hscale hsmall
  calc
    _ ≤ ‖M ⊗ₖ (1 : Matrix Ref Ref ℂ)‖*‖(W-V) ⊗ₖ (1 : Matrix Ref Ref ℂ)‖ :=
      Matrix.l2_opNorm_mul _ _
    _ ≤ 1*Real.sqrt (2*((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/(scale : ℝ))) :=
      mul_le_mul hnR he (norm_nonneg _) (by norm_num)
    _ = _ := one_mul _

end Physical

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.WeightedGrandFrame
