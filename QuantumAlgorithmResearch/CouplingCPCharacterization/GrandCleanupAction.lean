import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandCleanupRegisters
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelStructureStinespring
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ChannelTheory.Stinespring

/-! Constructed XOR-shear permutation, its exact phase-one basis action and
same-source coherent output. This is a return-value/basis permutation model;
identification with the emitted Boolean DAG gate lists remains separate. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Matrix
open scoped BigOperators
variable {n κ s : ℕ} {S : CouplingSource (Fin n)}
variable (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : GrandSlots G s)

noncomputable instance grandRegistersFintype (b J R : ℕ) : Fintype (GrandRegisters b J R) :=
  Fintype.ofEquiv
    ((Fin (2 ^ b) × Fin (2 ^ J)) × (Fin (2 ^ R) × Fin (2 ^ b)))
    (Equiv.prodCongr
      (Equiv.prodCongr (BitVec.equivFin (m := b)).symm.toEquiv
        (BitVec.equivFin (m := J)).symm.toEquiv)
      (Equiv.prodCongr (BitVec.equivFin (m := R)).symm.toEquiv
        (BitVec.equivFin (m := b)).symm.toEquiv))

include G P
noncomputable def grandCleanupMatrix (b J R : ℕ) :
    Matrix (GrandRegisters b J R) (GrandRegisters b J R) ℂ :=
  by
    classical
    exact permMatrix (grandClearJ G P b J R) * permMatrix (grandClearA G b J R) *
      permMatrix (grandCopyX G P b J R)
theorem grandCleanupMatrix_unitary (b J R : ℕ) :
    grandCleanupMatrix G P b J R ∈ Matrix.unitaryGroup (GrandRegisters b J R) ℂ := by
  classical
  exact mul_mem (mul_mem (permMatrix_unitary (grandClearJ_involutive G P b J R))
    (permMatrix_unitary (grandClearA_involutive G b J R)))
    (permMatrix_unitary (grandCopyX_involutive G P b J R))

theorem grandCleanupMatrix_basis (b J R : ℕ) (v : GrandRegisters b J R) :
    ApplyGate (grandCleanupMatrix G P b J R) (Qatlib.Foundations.PureStateMath.Ket v) = Qatlib.Foundations.PureStateMath.Ket (grandCleanup G P b J R v) := by
  classical
  rw [grandCleanupMatrix, applyGate_mul, applyGate_mul,
    applyGate_permMatrix_ket (grandCopyX_involutive G P b J R),
    applyGate_permMatrix_ket (grandClearA_involutive G b J R),
    applyGate_permMatrix_ket (grandClearJ_involutive G P b J R)]
  rfl

def grandBeforeBasis (b J R : ℕ) (a : Fin n) (i : Fin κ × Fin s) : GrandRegisters b J R :=
  ((grandEncode b a,grandEncode J i.2),(grandEncode R i.1,0))
def grandAfterBasis (b J R : ℕ) (x : Fin n) (r : Fin κ) : GrandRegisters b J R :=
  ((0,0),(grandEncode R r,grandEncode b x))

theorem grandCleanupMatrix_encoded (b J R : ℕ) (hN : n ≤ 2^b) (hκ : κ ≤ 2^R) (hs : s ≤ 2^J)
    (a : Fin n) (r : Fin κ) (j : Fin s) (x : Fin n) (hj : P.lookup a r j = some x) :
    ApplyGate (grandCleanupMatrix G P b J R) (Qatlib.Foundations.PureStateMath.Ket (grandBeforeBasis b J R a (r,j))) =
      Qatlib.Foundations.PureStateMath.Ket (grandAfterBasis b J R x r) := by
  classical
  rw [grandCleanupMatrix_basis]
  exact congrArg Qatlib.Foundations.PureStateMath.Ket (grandCleanup_encoded G P b J R hN hκ hs a r j x hj)

private theorem slot_sum {V : Type*} [AddCommMonoid V]
    (a : Fin n) (r : Fin κ) (w : Fin n → V) :
    (∑ j, (P.lookup a r j).elim 0 w) = ∑ x, if G.image r x = a then w x else 0 := by
  classical
  have he (j : Fin s) : (P.lookup a r j).elim 0 w =
      ∑ x, if P.lookup a r j = some x then w x else 0 := by
    cases P.lookup a r j with
    | none => simp
    | some x => simp
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : G.image r x = a
  · obtain ⟨j,hj,_⟩ := P.complete r x
    rw [hx] at hj
    rw [if_pos hx, Finset.sum_eq_single j]
    · simp [hj]
    · intro k _ hkj
      rw [if_neg]
      intro hk
      exact hkj (GrandSlots.unique G P a r k j x hk hj)
    · intro h
      exact False.elim (h (Finset.mem_univ j))
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro hj
    exact hx (P.sound a r j x hj)

noncomputable def grandOriginalEncoded (b J R : ℕ) (a : Fin n) :
    Qatlib.Foundations.PureStateMath.QState (GrandRegisters b J R) :=
  ∑ r, ∑ j, (Real.sqrt (originalSlotWeight G π P a (r,j)) : ℂ) •
    Qatlib.Foundations.PureStateMath.Ket (grandBeforeBasis b J R a (r,j))

noncomputable def grandOriginalClean (b J R : ℕ) (a : Fin n) :
    Qatlib.Foundations.PureStateMath.QState (GrandRegisters b J R) :=
  ∑ r, ∑ x, seedKraus G π r x a • Qatlib.Foundations.PureStateMath.Ket (grandAfterBasis b J R x r)

/-- The original source's complete coherent column: no record of a or j remains.
The cleanup permutation is constructed above, not supplied as a certificate. -/
theorem grandOriginalEncoded_cleanup (b J R : ℕ)
    (hN : n ≤ 2^b) (hκ : κ ≤ 2^R) (hs : s ≤ 2^J) (a : Fin n) :
    ApplyGate (grandCleanupMatrix G P b J R) (grandOriginalEncoded G π P b J R a) =
      grandOriginalClean G π b J R a := by
  classical
  unfold grandOriginalEncoded ApplyGate
  rw [Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_sum, Matrix.mulVec_smul]
  unfold grandOriginalClean
  apply Finset.sum_congr rfl
  intro r _
  have he (j : Fin s) :
      (Real.sqrt (originalSlotWeight G π P a (r,j)) : ℂ) •
        (grandCleanupMatrix G P b J R *ᵥ Qatlib.Foundations.PureStateMath.Ket (grandBeforeBasis b J R a (r,j))) =
      (P.lookup a r j).elim 0 (fun x => seedKraus G π r x a • Qatlib.Foundations.PureStateMath.Ket (grandAfterBasis b J R x r)) := by
    cases hj : P.lookup a r j with
    | none => simp [originalSlotWeight, hj]
    | some x =>
      rw [originalSlotWeight_sqrt G π P a r j x hj]
      rw [show grandCleanupMatrix G P b J R *ᵥ Qatlib.Foundations.PureStateMath.Ket (grandBeforeBasis b J R a (r,j)) =
          Qatlib.Foundations.PureStateMath.Ket (grandAfterBasis b J R x r) from grandCleanupMatrix_encoded G P b J R hN hκ hs a r j x hj]
      simp
  simp_rw [he]
  rw [slot_sum G P]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : G.image r x = a
  · simp [hx]
  · simp [hx, seedKraus]

/-- The clean logical joint frame is a dilation of the SAME original weighted map,
for every raw finite-reference matrix, with explicit system/seed row ordering. -/
theorem grandOriginalClean_stinespring :
    Qatlib.Concepts.ChannelTheory.Stinespring.StinespringDilation (weightedMap S π) κ
      (fun p a => seedKraus G π p.2 p.1 a) :=
  Qatlib.Concepts.ChannelTheory.Stinespring.stinespring_of_kraus (seedKraus G π)
    (seedKraus_form G π) (seedKraus_complete G π)
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
