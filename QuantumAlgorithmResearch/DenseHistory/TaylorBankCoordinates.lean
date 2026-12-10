import QuantumAlgorithmResearch.DenseHistory.TaylorPhysicalBankSwap
import Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
import Qatlib.Concepts.BlockEncoding.LinearCombination
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Complete physical-register coordinates for the Taylor bank. The actual toFun
reads the prefix, every bank bit and every data bit. No register is discarded.
The inverse is assembled from register concatenation and finProdFinEquiv, and
works without positivity assumptions on offset, K, a or n.

The actual three-CNOT-per-bit word is identified with a transported semantic
swap matrix and then used to route arbitrary freshLift bodies. Relabeling here
is a proof of the actual word's matrix, not an additional free physical gate.
No controlled-oracle implementation or SELECT correctness is asserted.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorBankCoordinates

open Matrix Qatlib
open TaylorFiniteInstructions TaylorFreshRouting TaylorPhysicalBankSwap

/-- Row-major bank bits, using the actual Fin-product bijection also underlying
the physical address proof. Empty banks and zero-bit slots are included. -/
def bankRegEquiv (K a : ℕ) : Reg (K*a) ≃ (Fin K → Reg a) where
  toFun x s b := x (finProdFinEquiv (s,b))
  invFun f i := f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  left_inv x := by
    funext i
    change x (finProdFinEquiv (finProdFinEquiv.symm i)) = x i
    rw [Equiv.apply_symm_apply]
  right_inv f := by
    funext s b
    change f (finProdFinEquiv.symm (finProdFinEquiv (s,b))).1
      (finProdFinEquiv.symm (finProdFinEquiv (s,b))).2 = f s b
    rw [Equiv.symm_apply_apply]

/-- First split off data, then split prefix from bank, then curry bank bits.
This order avoids any cast between two associations of the physical width. -/
private def splitEquiv (offset K a n : ℕ) :
    Reg (wireCount offset K a n) ≃ Reg offset × ((Fin K → Reg a) × Reg n) :=
  (regAppendEquiv (offset+K*a) n).trans
    ((Equiv.prodCongr (regAppendEquiv offset (K*a)) (Equiv.refl (Reg n))).trans
      ((Equiv.prodAssoc (Reg offset) (Reg (K*a)) (Reg n)).trans
        (Equiv.prodCongr (Equiv.refl (Reg offset))
          (Equiv.prodCongr (bankRegEquiv K a) (Equiv.refl (Reg n))))))

private theorem splitEquiv_apply (offset K a n : ℕ)
    (x : Reg (wireCount offset K a n)) :
    splitEquiv offset K a n x =
      (readPrefix offset K a n x, readBankData offset K a n x) := by
  apply Prod.ext
  · funext i
    change (regAppendEquiv offset (K*a)
      (regAppendEquiv (offset+K*a) n x).1).1 i = x (prefixWire offset K a n i)
    rw [regAppendEquiv_apply_fst, regAppendEquiv_apply_fst]
    rfl
  · apply Prod.ext
    · funext s b
      change (regAppendEquiv offset (K*a)
        (regAppendEquiv (offset+K*a) n x).1).2 (finProdFinEquiv (s,b)) =
          x (bankWire offset K a n s b)
      rw [regAppendEquiv_apply_snd, regAppendEquiv_apply_fst]
      apply congrArg x
      apply Fin.ext
      change offset+(b.val+a*s.val) = offset+s.val*a+b.val
      rw [Nat.mul_comm a s.val]
      omega
    · funext i
      change (regAppendEquiv (offset+K*a) n x).2 i = x (dataWire offset K a n i)
      rw [regAppendEquiv_apply_snd]
      rfl

/-- The real full reader, with both inverse laws proved from the finite splits.
The prefix is retained; readBankData alone is not used as an equivalence. -/
def fullReadEquiv (offset K a n : ℕ) :
    Reg (wireCount offset K a n) ≃ Reg offset × ((Fin K → Reg a) × Reg n) where
  toFun x := (readPrefix offset K a n x, readBankData offset K a n x)
  invFun := (splitEquiv offset K a n).symm
  left_inv x := by
    simpa only [splitEquiv_apply] using (splitEquiv offset K a n).symm_apply_apply x
  right_inv y := by
    simpa only [splitEquiv_apply] using (splitEquiv offset K a n).apply_symm_apply y

@[simp] theorem fullReadEquiv_apply (offset K a n : ℕ)
    (x : Reg (wireCount offset K a n)) :
    fullReadEquiv offset K a n x =
      (readPrefix offset K a n x, readBankData offset K a n x) := rfl

theorem fullReadEquiv_physicalBankSwap (offset K a n : ℕ) (p j : Fin K)
    (x : Reg (wireCount offset K a n)) :
    fullReadEquiv offset K a n (physicalBankSwap offset K a n p j x) =
      ((fullReadEquiv offset K a n x).1,
        bankSwapLabel p j (fullReadEquiv offset K a n x).2) := by
  change (readPrefix offset K a n (physicalBankSwap offset K a n p j x),
    readBankData offset K a n (physicalBankSwap offset K a n p j x)) =
      (readPrefix offset K a n x, bankSwapLabel p j (readBankData offset K a n x))
  rw [physicalBankSwap_prefix, physicalBankSwap_readBankData]

/-- Matrix of the same finite CNOT word whose length was bounded by 3*a. -/
noncomputable def wordMatrix (offset K a n : ℕ) (p j : Fin K) :
    Matrix (Reg (wireCount offset K a n)) (Reg (wireCount offset K a n)) ℂ :=
  reflectionProgramMatrix ((bankSwapInstructions offset K a n p j).map interpret)

/-- Whole-register matrix identity from the actual basis semantics. All prefix
and bank/data amplitudes are covered, including dirty and entangled states. -/
theorem wordMatrix_eq_relabel (offset K a n : ℕ) (p j : Fin K) :
    wordMatrix offset K a n p j =
      relabelGate (fullReadEquiv offset K a n).symm
        (TensorGate (1 : Matrix (Reg offset) (Reg offset) ℂ)
          (bankSwapMatrix (B := Reg a) (I := Reg n) p j)) := by
  let e := fullReadEquiv offset K a n
  ext x y
  have hb := congrFun (bankSwapInstructions_basis offset K a n p j y) x
  rw [run_reflectionCompile] at hb
  change (wordMatrix offset K a n p j *ᵥ Qatlib.Foundations.PureStateMath.Ket y) x =
    Qatlib.Foundations.PureStateMath.Ket (physicalBankSwap offset K a n p j y) x at hb
  rw [mulVec_ket_apply] at hb
  rw [hb]
  have hs : e (physicalBankSwap offset K a n p j y) =
      ((e y).1, bankSwapLabel p j (e y).2) :=
    fullReadEquiv_physicalBankSwap offset K a n p j y
  have he : x = physicalBankSwap offset K a n p j y ↔
      (e x).1 = (e y).1 ∧ (e x).2 = bankSwapLabel p j (e y).2 := by
    constructor
    · intro h
      subst x
      have h₁ := congrArg Prod.fst hs
      have h₂ := congrArg Prod.snd hs
      exact ⟨h₁, h₂⟩
    · rintro ⟨h₁,h₂⟩
      apply e.injective
      rw [hs]
      exact Prod.ext h₁ h₂
  change (if x = physicalBankSwap offset K a n p j y then (1 : ℂ) else 0) =
    (if (e x).1 = (e y).1 then (1 : ℂ) else 0) *
      (if (e x).2 = bankSwapLabel p j (e y).2 then (1 : ℂ) else 0)
  simp only [he]
  by_cases h₁ : (e x).1 = (e y).1 <;>
    by_cases h₂ : (e x).2 = bankSwapLabel p j (e y).2 <;> simp [h₁,h₂]

theorem wordMatrix_unitary (offset K a n : ℕ) (p j : Fin K) :
    wordMatrix offset K a n p j ∈ Matrix.unitaryGroup (Reg (wireCount offset K a n)) ℂ :=
  reflectionProgramMatrix_unitary _ (bankSwapInstructions_legal offset K a n p j)

theorem wordMatrix_adjoint (offset K a n : ℕ) (p j : Fin K) :
    (wordMatrix offset K a n p j)ᴴ = wordMatrix offset K a n p j := by
  simp only [wordMatrix_eq_relabel]
  change relabelGate (fullReadEquiv offset K a n).symm
    ((TensorGate (1 : Matrix (Reg offset) (Reg offset) ℂ)
      (bankSwapMatrix (B := Reg a) (I := Reg n) p j))ᴴ) = _
  rw [tensorGate_conjTranspose, Matrix.conjTranspose_one, bankSwapMatrix_adjoint]

/-- Semantic local body in the same physical coordinates. The supplied V is
not represented as a free instruction; no oracle-access cost is asserted here. -/
noncomputable def physicalFreshLift (offset K a n : ℕ) (s : Fin K)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ) :
    Matrix (Reg (wireCount offset K a n)) (Reg (wireCount offset K a n)) ℂ :=
  relabelGate (fullReadEquiv offset K a n).symm
    (TensorGate (1 : Matrix (Reg offset) (Reg offset) ℂ) (freshLift s V))

/-- The actual physical word routes a fixed-port body to the desired slot.
This is exact on the whole workspace, for every matrix V. -/
theorem wordMatrix_freshLift (offset K a n : ℕ) (p j : Fin K)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ) :
    wordMatrix offset K a n p j * physicalFreshLift offset K a n p V *
      wordMatrix offset K a n p j = physicalFreshLift offset K a n j V := by
  simp only [wordMatrix_eq_relabel, physicalFreshLift,
    ← Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul, tensorGate_mul, Matrix.one_mul,
    bankSwapMatrix_freshLift]

theorem wordMatrix_adjoint_freshLift (offset K a n : ℕ) (p j : Fin K)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ) :
    (wordMatrix offset K a n p j)ᴴ * physicalFreshLift offset K a n p V *
      wordMatrix offset K a n p j = physicalFreshLift offset K a n j V := by
  rw [wordMatrix_adjoint]
  exact wordMatrix_freshLift offset K a n p j V

/-- The inverse routing is the actual finite reversed-adjoint word, with the
same interpretation as the conjugate transpose used in the routing equation. -/
theorem wordAdjointMatrix_freshLift (offset K a n : ℕ) (p j : Fin K)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ) :
    reflectionProgramMatrix ((wordAdjoint (bankSwapInstructions offset K a n p j)).map interpret) *
      physicalFreshLift offset K a n p V * wordMatrix offset K a n p j =
      physicalFreshLift offset K a n j V := by
  rw [interpret_wordAdjoint, reflectionAdjoint_matrix _
    (bankSwapInstructions_legal offset K a n p j)]
  exact wordMatrix_adjoint_freshLift offset K a n p j V

/-- Forward and literal inverse are both charged as their CNOT lists. -/
theorem routing_roundtrip_length (offset K a n : ℕ) (p j : Fin K) :
    (bankSwapInstructions offset K a n p j).length +
      (wordAdjoint (bankSwapInstructions offset K a n p j)).length ≤ 6*a := by
  rw [wordAdjoint_length]
  have h := bankSwapInstructions_length offset K a n p j
  omega

theorem wordMatrix_route_state (offset K a n : ℕ) (p j : Fin K)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (wireCount offset K a n))) :
    ApplyGate (wordMatrix offset K a n p j)
      (ApplyGate (physicalFreshLift offset K a n p V)
        (ApplyGate (wordMatrix offset K a n p j) ψ)) =
      ApplyGate (physicalFreshLift offset K a n j V) ψ := by
  calc
    _ = ApplyGate (wordMatrix offset K a n p j * physicalFreshLift offset K a n p V *
        wordMatrix offset K a n p j) ψ := by simp only [applyGate_mul]
    _ = _ := by rw [wordMatrix_freshLift]

end QuantumAlgorithmResearch.DenseHistory.TaylorBankCoordinates
