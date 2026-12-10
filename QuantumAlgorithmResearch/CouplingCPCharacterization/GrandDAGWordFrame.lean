import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGWordExecution
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandCleanupFinite
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring

/-! Actual word, physical banks and supported source frames. The outside
background is fixed for the channel identities: an input-dependent background
that is later discarded could reveal the old input. No weight-tree execution
or final observed/reset/discard program is identified by this module. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix GrandDAGScan
open scoped BigOperators Matrix.Norms.L2Operator Kronecker
namespace GrandDAGWord
variable {n κ b J R L : ℕ} {S : CouplingSource (Fin n)}
variable (image : GrandDAGBlock (b+R) (Fin b)) (pre : Preimage b R J)

theorem state_read {Kp Ks : ℕ} (e : Wires b J R Kp Ks ↪ Fin L) (bg : Reg L)
    (a : Reg b) (j : Reg J) (r : Reg R) (x : Reg b) (i : Wires b J R Kp Ks) :
    state e bg a j r x (e i) = values a j r x i := e.injective.extend_apply _ _ _

noncomputable def beforeBasis (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L)
    (bg : Reg L) (a : Fin n) (i : Fin κ × Fin (2^J)) : Reg L :=
  state e bg (bits b a.val) (bits J i.2.val) (bits R i.1.val) (fun _ => false)

noncomputable def afterBasis (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L)
    (bg : Reg L) (x : Fin n) (r : Fin κ) : Reg L :=
  state e bg (fun _ => false) (fun _ => false) (bits R r.val) (bits b x.val)

private theorem bits_fin_injective {N w : ℕ} (hN : N ≤ 2^w) (x y : Fin N)
    (h : bits w x.val = bits w y.val) : x=y := by
  apply grandEncode_injective w hN
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simpa only [grandEncode, bits, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    using congrFun h ⟨i,hi⟩

theorem before_injective (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L)
    (bg : Reg L) (hN : n ≤ 2^b) (hκ : κ ≤ 2^R) :
    Function.Injective (fun p : Fin n × (Fin κ × Fin (2^J)) => beforeBasis image pre e bg p.1 p.2) := by
  intro p q hpq
  have ha : bits b p.1.val = bits b q.1.val := by
    funext i
    simpa only [beforeBasis, state_read, values, Sum.elim_inl] using
      congrFun hpq (e (.inl (.inl (.inl i))))
  have hj : bits J p.2.2.val = bits J q.2.2.val := by
    funext i
    simpa only [beforeBasis, state_read, values, Sum.elim_inl, Sum.elim_inr] using
      congrFun hpq (e (.inl (.inl (.inr i))))
  have hr : bits R p.2.1.val = bits R q.2.1.val := by
    funext i
    simpa only [beforeBasis, state_read, values, Sum.elim_inl, Sum.elim_inr] using
      congrFun hpq (e (.inl (.inr (.inl i))))
  exact Prod.ext (bits_fin_injective hN _ _ ha)
    (Prod.ext (bits_fin_injective hκ _ _ hr) (bits_fin_injective le_rfl _ _ hj))

theorem after_injective (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L)
    (bg : Reg L) (hN : n ≤ 2^b) (hκ : κ ≤ 2^R) :
    Function.Injective (fun p : Fin n × Fin κ => afterBasis image pre e bg p.1 p.2) := by
  intro p q hpq
  have hx : bits b p.1.val = bits b q.1.val := by
    funext i
    simpa only [afterBasis, state_read, values, Sum.elim_inl, Sum.elim_inr] using
      congrFun hpq (e (.inl (.inr (.inr i))))
  have hr : bits R p.2.val = bits R q.2.val := by
    funext i
    simpa only [afterBasis, state_read, values, Sum.elim_inl, Sum.elim_inr] using
      congrFun hpq (e (.inl (.inr (.inl i))))
  exact Prod.ext (bits_fin_injective hN _ _ hx) (bits_fin_injective hκ _ _ hr)

noncomputable def before (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L) (bg : Reg L) :
    Matrix (Reg L) (Fin n × (Fin κ × Fin (2^J))) ℂ :=
  fun v p => if v=beforeBasis image pre e bg p.1 p.2 then 1 else 0

noncomputable def after (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L) (bg : Reg L) :
    Matrix (Reg L) (Fin n × Fin κ) ℂ :=
  fun v p => if v=afterBasis image pre e bg p.1 p.2 then 1 else 0

private theorem address_gram {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (f : A → B) (hf : Function.Injective f) :
    let E : Matrix B A ℂ := fun b a => if b=f a then 1 else 0
    E.conjTranspose*E=1 := by
  dsimp only
  ext a b
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hf.eq_iff, Matrix.one_apply, eq_comm]

theorem before_gram (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L)
    (bg : Reg L) (hN : n ≤ 2^b) (hκ : κ ≤ 2^R) :
    (before (n:=n) (κ:=κ) image pre e bg).conjTranspose*before (n:=n) (κ:=κ) image pre e bg=1 :=
  address_gram _ (before_injective image pre e bg hN hκ)

theorem after_gram (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L)
    (bg : Reg L) (hN : n ≤ 2^b) (hκ : κ ≤ 2^R) :
    (after (n:=n) (κ:=κ) image pre e bg).conjTranspose*after (n:=n) (κ:=κ) image pre e bg=1 :=
  address_gram _ (after_injective image pre e bg hN hκ)

private theorem before_coefficients (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L)
    (bg : Reg L) (c : Fin n → (Fin κ × Fin (2^J)) → ℂ) (v : Reg L) (a : Fin n) :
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

variable (G : GrandRepresentation S κ) (P : GrandSlots G (2^J))
variable (h : Matches G P image pre)
include h

/-- The SAME executed word carries every supported coefficient frame to its
derived clean Kraus stack. Support, not normalization, is the only coefficient
premise; no action or output certificate is supplied. -/
theorem supported_frame (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L)
    (bg : Reg L) (c : Fin n → (Fin κ × Fin (2^J)) → ℂ)
    (hc : ∀ a i, P.lookup a i.1 i.2 = none → c a i=0) :
    finiteCodeWordMatrix L (code image pre e)*before (n:=n) (κ:=κ) image pre e bg*FiniteWeights.columnFrame c =
      after (n:=n) (κ:=κ) image pre e bg*grandCoefficientStack G P c := by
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
      ∑ x, (if P.lookup a r j=some x then c a (r,j) else 0) • Qatlib.Foundations.PureStateMath.Ket (afterBasis image pre e bg x r) := by
    cases hj : P.lookup a r j with
    | none => simp [hc a (r,j) hj]
    | some x =>
      rw [show finiteCodeWordMatrix L (code image pre e) *ᵥ Qatlib.Foundations.PureStateMath.Ket (beforeBasis image pre e bg a (r,j)) =
        Qatlib.Foundations.PureStateMath.Ket (afterBasis image pre e bg x r) from basis_source image pre G P h e bg a r j x hj]
      simp
  simp_rw [he]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.mul_apply, after, grandCoefficientStack, Fintype.sum_prod_type,
    Finset.mul_sum, Qatlib.Foundations.PureStateMath.Ket]
  conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem original_frame (π : StationaryLaw S)
    (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L) (bg : Reg L) :
    finiteCodeWordMatrix L (code image pre e)*before (n:=n) (κ:=κ) image pre e bg*originalGrandFrame G π P =
      after (n:=n) (κ:=κ) image pre e bg*grandKrausStack G π := by
  have hs := supported_frame image pre G P h e bg
    (fun a i => (Real.sqrt (originalSlotWeight G π P a i) : ℂ))
    (by intro a i hi; simp [originalSlotWeight, hi])
  have hk : grandCoefficientStack G P (fun a i => (Real.sqrt (originalSlotWeight G π P a i) : ℂ)) =
      grandKrausStack G π := by
    classical
    ext p a
    obtain ⟨x,r⟩ := p
    by_cases hx : G.image r x=a
    · obtain ⟨j,hj,_⟩ := P.complete r x
      rw [hx] at hj
      rw [grandCoefficientStack, Finset.sum_eq_single j]
      · simp only [hj, grandKrausStack]
        exact originalSlotWeight_sqrt G π P a r j x hj
      · intro k _ hkj
        rw [if_neg]
        intro hh
        exact hkj (GrandSlots.unique G P a r k j x hh hj)
      · intro hh
        exact False.elim (hh (Finset.mem_univ j))
    · have hn (j : Fin (2^J)) : P.lookup a r j ≠ some x := fun hj => hx (P.sound a r j x hj)
      simp [grandCoefficientStack, hn, grandKrausStack, seedKraus, hx]
  simpa only [hk, originalGrandFrame] using hs

theorem finite_frame (D : GrandNumericalFields n κ) (scale : ℕ)
    (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L) (bg : Reg L) :
    finiteCodeWordMatrix L (code image pre e)*before (n:=n) (κ:=κ) image pre e bg*finiteGrandFrame G P D scale =
      after (n:=n) (κ:=κ) image pre e bg*grandFiniteKrausStack G P D scale := by
  exact supported_frame image pre G P h e bg _
    (by intro a i hi; simp [normalizedSlot_invalid G P D scale a i hi])

/-- The same executed word and decoder yield the finite channel under the
existing primitive count-accuracy/smallness contract. Support cleanup itself
above has no smallness or normalization premise, including at zero mass. -/
theorem finite_decoded (π : StationaryLaw S) (D : GrandNumericalFields n κ)
    (hp : ∀ r, 0 < (D.probability r).2) (hd : ∀ x a, 0 < (D.ratio x a).2)
    (scale : ℕ) (hscale : 0 < scale) (alpha : ℝ) (halpha : 0 ≤ alpha)
    (ha : ∀ a i, |GrandNumericalFields.slotValue G P D a i-originalSlotWeight G π P a i| ≤ alpha)
    (hsmall : ((κ*2^J : ℕ) : ℝ)*(alpha+1/(scale : ℝ)) < 1)
    (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L) (bg : Reg L) :
    let K := grandFiniteKraus G P D scale
    Qatlib.Concepts.ChannelTheory.Stinespring.KrausComplete K ∧
      Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive (Qatlib.Concepts.ChannelTheory.Stinespring.krausMap K) ∧
      Qatlib.Concepts.AdaptiveCP.BranchTrace.TracePreserving (Qatlib.Concepts.ChannelTheory.Stinespring.krausMap K) ∧
      Qatlib.Concepts.ChannelTheory.Stinespring.StinespringDilation
        (Qatlib.Concepts.ChannelTheory.Stinespring.krausMap K) κ
        ((after (n:=n) (κ:=κ) image pre e bg).conjTranspose*
          (finiteCodeWordMatrix L (code image pre e)*before (n:=n) (κ:=κ) image pre e bg*
            finiteGrandFrame G P D scale)) := by
  dsimp only
  rw [finite_frame image pre G P h D scale e bg, ← Matrix.mul_assoc,
    after_gram image pre e bg h.state_capacity h.seed_capacity, Matrix.one_mul]
  exact grand_finite_channel_endpoint G π P D hp hd scale hscale alpha halpha ha hsmall
    b J R h.state_capacity h.seed_capacity le_rfl

/-- Decoding the derived clean embedding recovers exactly the original source
stack, so its complete raw/reference dilation is the SAME weightedMap. -/
theorem original_decoded (π : StationaryLaw S)
    (e : Wires b J R pre.nodes (block image pre).nodes ↪ Fin L) (bg : Reg L) :
    Qatlib.Concepts.ChannelTheory.Stinespring.StinespringDilation (weightedMap S π) κ
      ((after (n:=n) (κ:=κ) image pre e bg).conjTranspose*
        (finiteCodeWordMatrix L (code image pre e)*before (n:=n) (κ:=κ) image pre e bg*originalGrandFrame G π P)) := by
  rw [original_frame image pre G P h π e bg, ← Matrix.mul_assoc,
    after_gram image pre e bg h.state_capacity h.seed_capacity, Matrix.one_mul]
  exact grandOriginalClean_stinespring G π P
end GrandDAGWord
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
