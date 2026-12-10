import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandCleanupAction
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ChannelTheory.Stinespring

/-! Encoded clean-input and clean-output embeddings for the constructed XOR
cleanup. All Gram identities are derived from explicit finite bit capacities.
This does not yet identify the Python DAG gate list with the permutation. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker
variable {n κ s : ℕ} {S : CouplingSource (Fin n)}
variable (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : GrandSlots G s)

noncomputable def grandKrausStack : Matrix (Fin n × Fin κ) (Fin n) ℂ :=
  fun p a => seedKraus G π p.2 p.1 a

theorem grandEncode_injective (b : ℕ) {N : ℕ} (hN : N ≤ 2^b) :
    Function.Injective (@grandEncode b N) := by
  intro x y h
  have hd := congrArg (grandDecode N) h
  exact Option.some.inj (by simpa only [grandDecode_encode b hN] using hd)

theorem grandBeforeBasis_injective (b J R : ℕ) (hN : n ≤ 2^b)
    (hκ : κ ≤ 2^R) (hs : s ≤ 2^J) :
    Function.Injective (fun p : Fin n × (Fin κ × Fin s) => grandBeforeBasis b J R p.1 p.2) := by
  intro x y h
  have ha := grandEncode_injective b hN (congrArg (fun v => v.1.1) h)
  have hj := grandEncode_injective J hs (congrArg (fun v => v.1.2) h)
  have hr := grandEncode_injective R hκ (congrArg (fun v => v.2.1) h)
  exact Prod.ext ha (Prod.ext hr hj)

theorem grandAfterBasis_injective (b J R : ℕ) (hN : n ≤ 2^b) (hκ : κ ≤ 2^R) :
    Function.Injective (fun p : Fin n × Fin κ => grandAfterBasis b J R p.1 p.2) := by
  intro x y h
  have hx := grandEncode_injective b hN (congrArg (fun v => v.2.2) h)
  have hr := grandEncode_injective R hκ (congrArg (fun v => v.2.1) h)
  exact Prod.ext hx hr

noncomputable def grandBeforeEmbedding (b J R : ℕ) :
    Matrix (GrandRegisters b J R) (Fin n × (Fin κ × Fin s)) ℂ :=
  fun v p => if v = grandBeforeBasis b J R p.1 p.2 then 1 else 0
noncomputable def grandAfterEmbedding (b J R : ℕ) :
    Matrix (GrandRegisters b J R) (Fin n × Fin κ) ℂ :=
  fun v p => if v = grandAfterBasis b J R p.1 p.2 then 1 else 0

private theorem address_gram {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (f : A → B) (hf : Function.Injective f) :
    let E : Matrix B A ℂ := fun b a => if b=f a then 1 else 0
    E.conjTranspose*E = 1 := by
  dsimp only
  ext a b
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hf.eq_iff, Matrix.one_apply, eq_comm]

theorem grandBeforeEmbedding_isometry (b J R : ℕ) (hN : n ≤ 2^b)
    (hκ : κ ≤ 2^R) (hs : s ≤ 2^J) :
    (grandBeforeEmbedding (n:=n) (κ:=κ) (s:=s) b J R).conjTranspose*
      grandBeforeEmbedding (n:=n) (κ:=κ) (s:=s) b J R = 1 :=
  address_gram _ (grandBeforeBasis_injective b J R hN hκ hs)

theorem grandAfterEmbedding_isometry (b J R : ℕ) (hN : n ≤ 2^b) (hκ : κ ≤ 2^R) :
    (grandAfterEmbedding (n:=n) (κ:=κ) b J R).conjTranspose*grandAfterEmbedding (n:=n) (κ:=κ) b J R = 1 :=
  address_gram _ (grandAfterBasis_injective b J R hN hκ)

private theorem before_original (b J R : ℕ) (v : GrandRegisters b J R) (a : Fin n) :
    (grandBeforeEmbedding (n:=n) (κ:=κ) (s:=s) b J R*originalGrandFrame G π P) v a =
      grandOriginalEncoded G π P b J R a v := by
  simp only [Matrix.mul_apply, grandBeforeEmbedding, originalGrandFrame,
    FiniteWeights.columnFrame, Fintype.sum_prod_type, grandOriginalEncoded,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Qatlib.Foundations.PureStateMath.Ket]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_eq_single a]
  · simp
  · intro old _ hoa
    simp [hoa]
  · intro h
    exact False.elim (h (Finset.mem_univ a))

private theorem after_original (b J R : ℕ) (v : GrandRegisters b J R) (a : Fin n) :
    (grandAfterEmbedding (n:=n) (κ:=κ) b J R*grandKrausStack G π) v a =
      grandOriginalClean G π b J R a v := by
  simp only [Matrix.mul_apply, grandAfterEmbedding, grandKrausStack, Fintype.sum_prod_type,
    grandOriginalClean, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Qatlib.Foundations.PureStateMath.Ket]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp_all

/-- Constructed encoded cleanup equals the original Kraus stack, with every old
input/rank bit zero in the derived after embedding. -/
theorem grand_cleanup_original_matrix (b J R : ℕ)
    (hN : n ≤ 2^b) (hκ : κ ≤ 2^R) (hs : s ≤ 2^J) :
    grandCleanupMatrix G P b J R*grandBeforeEmbedding (n:=n) (κ:=κ) (s:=s) b J R*originalGrandFrame G π P =
      grandAfterEmbedding (n:=n) (κ:=κ) b J R*grandKrausStack G π := by
  rw [Matrix.mul_assoc]
  ext v a
  change (grandCleanupMatrix G P b J R *ᵥ
    (fun t => (grandBeforeEmbedding (n:=n) (κ:=κ) (s:=s) b J R*originalGrandFrame G π P) t a)) v = _
  simp_rw [before_original G π P]
  rw [after_original G π]
  exact congrFun (grandOriginalEncoded_cleanup G π P b J R hN hκ hs a) v

/-- The cleanup matrix and both embeddings are constructed, and the recovered
logical output has the full raw-reference dilation identity for weightedMap. -/
theorem grand_cleanup_source_endpoint (b J R : ℕ)
    (hN : n ≤ 2^b) (hκ : κ ≤ 2^R) (hs : s ≤ 2^J) :
    let U := grandCleanupMatrix G P b J R
    let B := grandBeforeEmbedding (n:=n) (κ:=κ) (s:=s) b J R
    let C := grandAfterEmbedding (n:=n) (κ:=κ) b J R
    let V := grandKrausStack G π
    U ∈ Matrix.unitaryGroup (GrandRegisters b J R) ℂ ∧
      B.conjTranspose*B = 1 ∧ C.conjTranspose*C = 1 ∧
      U*B*originalGrandFrame G π P = C*V ∧
      Qatlib.Concepts.ChannelTheory.Stinespring.StinespringDilation (weightedMap S π) κ V :=
  ⟨grandCleanupMatrix_unitary G P b J R, grandBeforeEmbedding_isometry b J R hN hκ hs,
    grandAfterEmbedding_isometry b J R hN hκ,
    grand_cleanup_original_matrix G π P b J R hN hκ hs, grandOriginalClean_stinespring G π P⟩
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
