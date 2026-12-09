import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandCleanupFrame
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! Actual bank addresses: old at 0, rank at b, seed at b+J, output at O.
The gap and all other wires retain an arbitrary background. These are explicit
coordinate embeddings, not an identification with emitted Boolean gate lists. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Matrix
open scoped BigOperators

def grandPhysicalBasis (b J R O L : ℕ) (background : Reg L)
    (v : GrandRegisters b J R) : Reg L := fun w =>
  if w.val < b then v.1.1.getLsbD w.val
  else if w.val < b+J then v.1.2.getLsbD (w.val-b)
  else if w.val < b+J+R then v.2.1.getLsbD (w.val-(b+J))
  else if O ≤ w.val ∧ w.val < O+b then v.2.2.getLsbD (w.val-O)
  else background w

private theorem physical_old (b J R O L : ℕ) (_hO : b+J+R ≤ O) (hL : O+b ≤ L)
    (background : Reg L) (v : GrandRegisters b J R) (i : ℕ) (hi : i < b) :
    grandPhysicalBasis b J R O L background v ⟨i,by omega⟩ = v.1.1.getLsbD i := by
  simp [grandPhysicalBasis, hi]
private theorem physical_rank (b J R O L : ℕ) (hO : b+J+R ≤ O) (hL : O+b ≤ L)
    (background : Reg L) (v : GrandRegisters b J R) (i : ℕ) (hi : i < J) :
    grandPhysicalBasis b J R O L background v ⟨b+i,by omega⟩ = v.1.2.getLsbD i := by
  have h0 : ¬b+i < b := by omega
  have h1 : b+i < b+J := by omega
  simp [grandPhysicalBasis, h0, h1]
private theorem physical_seed (b J R O L : ℕ) (hO : b+J+R ≤ O) (hL : O+b ≤ L)
    (background : Reg L) (v : GrandRegisters b J R) (i : ℕ) (hi : i < R) :
    grandPhysicalBasis b J R O L background v ⟨b+J+i,by omega⟩ = v.2.1.getLsbD i := by
  have h0 : ¬b+J+i < b := by omega
  have h1 : ¬b+J+i < b+J := by omega
  have h2 : b+J+i < b+J+R := by omega
  simp [grandPhysicalBasis, h0, h1, h2]
private theorem physical_output (b J R O L : ℕ) (hO : b+J+R ≤ O) (hL : O+b ≤ L)
    (background : Reg L) (v : GrandRegisters b J R) (i : ℕ) (hi : i < b) :
    grandPhysicalBasis b J R O L background v ⟨O+i,by omega⟩ = v.2.2.getLsbD i := by
  have h0 : ¬O+i < b := by omega
  have h1 : ¬O+i < b+J := by omega
  have h2 : ¬O+i < b+J+R := by omega
  have h3 : O ≤ O+i ∧ O+i < O+b := by omega
  simp [grandPhysicalBasis, h0, h1, h2, h3]

theorem grandPhysicalBasis_injective (b J R O L : ℕ)
    (hO : b+J+R ≤ O) (hL : O+b ≤ L) (background : Reg L) :
    Function.Injective (grandPhysicalBasis b J R O L background) := by
  intro v u h
  apply Prod.ext
  · apply Prod.ext
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have he := congrFun h ⟨i,by omega⟩
      exact (physical_old b J R O L hO hL background v i hi).symm.trans
        (he.trans (physical_old b J R O L hO hL background u i hi))
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have he := congrFun h ⟨b+i,by omega⟩
      exact (physical_rank b J R O L hO hL background v i hi).symm.trans
        (he.trans (physical_rank b J R O L hO hL background u i hi))
  · apply Prod.ext
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have he := congrFun h ⟨b+J+i,by omega⟩
      exact (physical_seed b J R O L hO hL background v i hi).symm.trans
        (he.trans (physical_seed b J R O L hO hL background u i hi))
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have he := congrFun h ⟨O+i,by omega⟩
      exact (physical_output b J R O L hO hL background v i hi).symm.trans
        (he.trans (physical_output b J R O L hO hL background u i hi))

/-- Selector failures or any other outside background are preserved as values;
no assumption that these wires are zero is made. -/
theorem grandPhysicalBasis_outside (b J R O L : ℕ) (background : Reg L)
    (v : GrandRegisters b J R) (w : Fin L) (hprefix : b+J+R ≤ w.val)
    (hout : w.val < O ∨ O+b ≤ w.val) :
    grandPhysicalBasis b J R O L background v w = background w := by
  have h0 : ¬w.val < b := by omega
  have h1 : ¬w.val < b+J := by omega
  have h2 : ¬w.val < b+J+R := by omega
  have h3 : ¬(O ≤ w.val ∧ w.val < O+b) := by omega
  simp [grandPhysicalBasis, h0, h1, h2, h3]

noncomputable def grandPhysicalEmbedding (b J R O L : ℕ) (background : Reg L) :
    Matrix (Reg L) (GrandRegisters b J R) ℂ :=
  fun v u => if v = grandPhysicalBasis b J R O L background u then 1 else 0

theorem grandPhysicalEmbedding_isometry (b J R O L : ℕ)
    (hO : b+J+R ≤ O) (hL : O+b ≤ L) (background : Reg L) :
    (grandPhysicalEmbedding b J R O L background).conjTranspose*
      grandPhysicalEmbedding b J R O L background = 1 := by
  have hi := grandPhysicalBasis_injective b J R O L hO hL background
  ext v u
  simp [grandPhysicalEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply,
    hi.eq_iff, Matrix.one_apply, eq_comm]

variable {n κ s : ℕ} {S : CouplingSource (Fin n)}
variable (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : GrandSlots G s)

/-- Physical coordinate consequence of the constructed cleanup identity, allowing
an arbitrary output-bank gap and an arbitrary fixed outside background. -/
theorem grand_physical_original_cleanup (b J R O L : ℕ) (background : Reg L)
    (hO : b+J+R ≤ O) (hL : O+b ≤ L) (hN : n ≤ 2^b) (hκ : κ ≤ 2^R) (hs : s ≤ 2^J) :
    (grandPhysicalEmbedding b J R O L background).conjTranspose*
      grandPhysicalEmbedding b J R O L background = 1 ∧
    grandPhysicalEmbedding b J R O L background*
      (grandCleanupMatrix G P b J R*grandBeforeEmbedding (n:=n) (κ:=κ) (s:=s) b J R*
        originalGrandFrame G π P) =
    grandPhysicalEmbedding b J R O L background*
      (grandAfterEmbedding (n:=n) (κ:=κ) b J R*grandKrausStack G π) := by
  refine ⟨grandPhysicalEmbedding_isometry b J R O L hO hL background, ?_⟩
  rw [grand_cleanup_original_matrix G π P b J R hN hκ hs]
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
