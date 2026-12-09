import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandCleanupTransport
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelStructureKraus
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelStructureStinespring
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring

/-! The finite count family after the constructed cleanup. Invalid coefficients
are proved zero, so old/rank registers vanish exactly in this mathematical
return-value model, including approximate positive weights on zero seeds. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker
variable {n κ s : ℕ} {S : CouplingSource (Fin n)}
variable (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : GrandSlots G s)

private theorem before_coefficients (c : Fin n → (Fin κ × Fin s) → ℂ)
    (b J R : ℕ) (v : GrandRegisters b J R) (a : Fin n) :
    (grandBeforeEmbedding (n:=n) (κ:=κ) (s:=s) b J R*FiniteWeights.columnFrame c) v a =
      ∑ r, ∑ j, (c a (r,j) • Qatlib.Foundations.PureStateMath.Ket (grandBeforeBasis b J R a (r,j))) v := by
  simp only [Matrix.mul_apply, grandBeforeEmbedding, FiniteWeights.columnFrame,
    Fintype.sum_prod_type, Pi.smul_apply, smul_eq_mul, Qatlib.Foundations.PureStateMath.Ket, mul_ite, mul_zero]
  rw [Finset.sum_eq_single a]
  · simp
  · intro old _ hoa
    simp [hoa]
  · intro h
    exact False.elim (h (Finset.mem_univ a))

noncomputable def grandCoefficientStack (c : Fin n → (Fin κ × Fin s) → ℂ) :
    Matrix (Fin n × Fin κ) (Fin n) ℂ :=
  fun p a => ∑ j, if P.lookup a p.2 j = some p.1 then c a (p.2,j) else 0

/-- Any explicitly supported coefficient family receives the same coherent
copy/clear action. This is not an input quantum-output certificate. -/
theorem grand_supported_coefficients_cleanup (c : Fin n → (Fin κ × Fin s) → ℂ)
    (hc : ∀ a i, P.lookup a i.1 i.2 = none → c a i = 0)
    (b J R : ℕ) (hN : n ≤ 2^b) (hκ : κ ≤ 2^R) (hs : s ≤ 2^J) :
    grandCleanupMatrix G P b J R*grandBeforeEmbedding (n:=n) (κ:=κ) (s:=s) b J R*
        FiniteWeights.columnFrame c =
      grandAfterEmbedding (n:=n) (κ:=κ) b J R*grandCoefficientStack G P c := by
  classical
  rw [Matrix.mul_assoc]
  ext v a
  change (grandCleanupMatrix G P b J R *ᵥ
    (fun t => (grandBeforeEmbedding (n:=n) (κ:=κ) (s:=s) b J R*FiniteWeights.columnFrame c) t a)) v = _
  simp_rw [before_coefficients c]
  simp only [← Finset.sum_apply]
  change (grandCleanupMatrix G P b J R *ᵥ
    (∑ r, ∑ j, c a (r,j) • Qatlib.Foundations.PureStateMath.Ket (grandBeforeBasis b J R a (r,j)))) v = _
  rw [Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_sum, Matrix.mulVec_smul]
  have he (r : Fin κ) (j : Fin s) :
      c a (r,j) • (grandCleanupMatrix G P b J R *ᵥ Qatlib.Foundations.PureStateMath.Ket (grandBeforeBasis b J R a (r,j))) =
      ∑ x, (if P.lookup a r j = some x then c a (r,j) else 0) • Qatlib.Foundations.PureStateMath.Ket (grandAfterBasis b J R x r) := by
    cases hj : P.lookup a r j with
    | none => simp [hc a (r,j) hj]
    | some x =>
      rw [show grandCleanupMatrix G P b J R *ᵥ Qatlib.Foundations.PureStateMath.Ket (grandBeforeBasis b J R a (r,j)) =
        Qatlib.Foundations.PureStateMath.Ket (grandAfterBasis b J R x r) from grandCleanupMatrix_encoded G P b J R hN hκ hs a r j x hj]
      simp
  simp_rw [he]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.mul_apply, grandAfterEmbedding, grandCoefficientStack,
    Fintype.sum_prod_type, Finset.mul_sum, Qatlib.Foundations.PureStateMath.Ket]
  conv_lhs =>
    arg 2
    ext r
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem normalizedSlot_invalid (D : GrandNumericalFields n κ) (scale : ℕ)
    (a : Fin n) (i : Fin κ × Fin s) (hi : P.lookup a i.1 i.2 = none) :
    GrandNumericalFields.normalizedSlot G P D scale a i = 0 := by
  dsimp only [GrandNumericalFields.normalizedSlot]
  rw [slotCount_invalid G P D scale a i hi]
  simp

noncomputable def grandFiniteKrausStack (D : GrandNumericalFields n κ) (scale : ℕ) :
    Matrix (Fin n × Fin κ) (Fin n) ℂ :=
  grandCoefficientStack G P (fun a i =>
    (Real.sqrt (GrandNumericalFields.normalizedSlot G P D scale a i) : ℂ))

theorem grand_cleanup_finite_matrix (D : GrandNumericalFields n κ) (scale b J R : ℕ)
    (hN : n ≤ 2^b) (hκ : κ ≤ 2^R) (hs : s ≤ 2^J) :
    grandCleanupMatrix G P b J R*grandBeforeEmbedding (n:=n) (κ:=κ) (s:=s) b J R*
        finiteGrandFrame G P D scale =
      grandAfterEmbedding (n:=n) (κ:=κ) b J R*grandFiniteKrausStack G P D scale := by
  exact grand_supported_coefficients_cleanup G P _
    (by intro a i hi; simp [normalizedSlot_invalid G P D scale a i hi]) b J R hN hκ hs
/-- The stack Gram is derived from the supported cleanup and the three
permutation factors. No output-normalization premise is supplied. -/
theorem grandFiniteKrausStack_gram (D : GrandNumericalFields n κ) (scale b J R : ℕ)
    (hN : n ≤ 2^b) (hκ : κ ≤ 2^R) (hs : s ≤ 2^J) :
    (grandFiniteKrausStack G P D scale).conjTranspose*grandFiniteKrausStack G P D scale =
      (finiteGrandFrame G P D scale).conjTranspose*finiteGrandFrame G P D scale := by
  have hU : (grandCleanupMatrix G P b J R).conjTranspose*grandCleanupMatrix G P b J R = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (grandCleanupMatrix_unitary G P b J R)
  have hB := grandBeforeEmbedding_isometry b J R hN hκ hs
  have hC := grandAfterEmbedding_isometry b J R hN hκ
  have he := grand_cleanup_finite_matrix G P D scale b J R hN hκ hs
  calc
    _ = (grandAfterEmbedding (n:=n) (κ:=κ) b J R*grandFiniteKrausStack G P D scale).conjTranspose*
        (grandAfterEmbedding (n:=n) (κ:=κ) b J R*grandFiniteKrausStack G P D scale) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (grandAfterEmbedding (n:=n) (κ:=κ) b J R).conjTranspose, hC,
        Matrix.one_mul]
    _ = (grandCleanupMatrix G P b J R*grandBeforeEmbedding (n:=n) (κ:=κ) (s:=s) b J R*
        finiteGrandFrame G P D scale).conjTranspose*
        (grandCleanupMatrix G P b J R*grandBeforeEmbedding (n:=n) (κ:=κ) (s:=s) b J R*
        finiteGrandFrame G P D scale) := by rw [he]
    _ = _ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (grandCleanupMatrix G P b J R).conjTranspose, hU, Matrix.one_mul]
      rw [← Matrix.mul_assoc (grandBeforeEmbedding (n:=n) (κ:=κ) (s:=s) b J R).conjTranspose,
        hB, Matrix.one_mul]

noncomputable def grandFiniteKraus (D : GrandNumericalFields n κ) (scale : ℕ)
    (r : Fin κ) : Matrix (Fin n) (Fin n) ℂ :=
  fun x a => grandFiniteKrausStack G P D scale (x,r) a

private theorem stack_complete (V : Matrix (Fin n × Fin κ) (Fin n) ℂ)
    (hV : V.conjTranspose*V = 1) :
    Qatlib.Concepts.ChannelTheory.Stinespring.KrausComplete (fun r x a => V (x,r) a) := by
  classical
  unfold Qatlib.Concepts.ChannelTheory.Stinespring.KrausComplete
  ext a z
  have h := congrFun (congrFun hV a) z
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type] at h
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  change (∑ r : Fin κ, ∑ x : Fin n, star (V (x,r) a)*V (x,r) z) = _
  rw [Finset.sum_comm]
  exact h

set_option maxHeartbeats 500000 in
/-- Actual normalized finite masses give a complete Kraus family after the
same cleanup. The numerical small-error condition rules out zero total mass. -/
theorem grand_finite_channel_endpoint
    (D : GrandNumericalFields n κ) (hp : ∀ r, 0 < (D.probability r).2)
    (hd : ∀ x a, 0 < (D.ratio x a).2)
    (scale : ℕ) (hscale : 0 < scale) (alpha : ℝ) (halpha : 0 ≤ alpha)
    (ha : ∀ a i, |GrandNumericalFields.slotValue G P D a i-originalSlotWeight G π P a i| ≤ alpha)
    (hsmall : ((κ*s : ℕ) : ℝ)*(alpha+1/(scale : ℝ)) < 1)
    (b J R : ℕ) (hN : n ≤ 2^b) (hκ : κ ≤ 2^R) (hs : s ≤ 2^J) :
    let K := grandFiniteKraus G P D scale
    Qatlib.Concepts.ChannelTheory.Stinespring.KrausComplete K ∧
      Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive (Qatlib.Concepts.ChannelTheory.Stinespring.krausMap K) ∧
      Qatlib.Concepts.AdaptiveCP.BranchTrace.TracePreserving (Qatlib.Concepts.ChannelTheory.Stinespring.krausMap K) ∧
      Qatlib.Concepts.ChannelTheory.Stinespring.StinespringDilation
        (Qatlib.Concepts.ChannelTheory.Stinespring.krausMap K) κ (grandFiniteKrausStack G P D scale) := by
  classical
  dsimp only
  have hF := (grand_coefficient_frame_endpoint G π P D hp hd scale hscale alpha halpha ha hsmall).1
  have hStack : (grandFiniteKrausStack G P D scale).conjTranspose*
      grandFiniteKrausStack G P D scale = 1 :=
    (grandFiniteKrausStack_gram G P D scale b J R hN hκ hs).trans hF
  have hK : Qatlib.Concepts.ChannelTheory.Stinespring.KrausComplete (grandFiniteKraus G P D scale) :=
    stack_complete _ hStack
  have hForm := Qatlib.Concepts.ChannelTheory.Stinespring.krausForm_krausMap (grandFiniteKraus G P D scale)
  have hSt := Qatlib.Concepts.ChannelTheory.Stinespring.stinespring_of_kraus _ hForm hK
  have hEta : (fun p a => grandFiniteKraus G P D scale p.2 p.1 a) =
      grandFiniteKrausStack G P D scale := by
    funext p a
    rcases p with ⟨x,r⟩
    rfl
  rw [hEta] at hSt
  exact ⟨hK, Qatlib.Concepts.ChannelTheory.Stinespring.completelyPositive_of_krausForm hForm,
    Qatlib.Concepts.ChannelTheory.Stinespring.tracePreserving_of_krausComplete hForm hK, hSt⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General
