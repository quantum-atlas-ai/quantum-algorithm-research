module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.ProjectedLCU
public import Mathlib.Data.BitVec
public import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

The walk acts on the original signed seed and its selector. Both projectors
and the inverse select operation have explicit amplitude semantics.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.LCUWalk

open scoped BigOperators ComplexConjugate
open ProjectedLCU

noncomputable section

/-- The full selector-seed amplitude register includes all spare labels. -/
abbrev Joint (S : Type*) := Fin 8 → S → ℂ

def jointPrepare {S : Type*} (x y : ℝ) (f : Joint S) : Joint S :=
  fun j s => prepare x y (fun i => f i s) j

theorem jointPrepare_inverse {S : Type*} (x y : ℝ) (hs : |x|+|y| ≤ 3) :
    Function.Involutive (jointPrepare (S := S) x y) := by
  intro f
  funext j s
  exact congrFun (prepare_involution x y hs (fun i => f i s)) j

def unselect {S : Type*} (perm : Equiv.Perm S) (x y : ℝ) (f : Joint S) (j : Fin 8) (s : S) : ℂ :=
  match j.val with
  | 0 => f j (perm.symm s)
  | 1 => -realSign x * f j s
  | 2 => realSign y * Complex.I * f j s
  | 4 => -f j s
  | _ => f j s

private theorem realSign_sq (x : ℝ) : realSign x*realSign x = 1 := by
  by_cases h : 0 ≤ x <;> simp [realSign, h]

theorem unselect_select {S : Type*} (perm : Equiv.Perm S) (x y : ℝ) (f : Joint S) :
    unselect perm x y (select perm x y f) = f := by
  funext j s
  fin_cases j <;> simp only [unselect, select]
  · rw [Equiv.apply_symm_apply]
  · rw [← mul_assoc, neg_mul_neg, realSign_sq, one_mul]
  · have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have h := realSign_sq y
    change realSign y * Complex.I * (-realSign y * Complex.I * f 2 s) = f 2 s
    linear_combination -(Complex.I*Complex.I*f 2 s)*h - f 2 s*hi
  · rw [neg_neg]

theorem select_unselect {S : Type*} (perm : Equiv.Perm S) (x y : ℝ) (f : Joint S) :
    select perm x y (unselect perm x y f) = f := by
  funext j s
  fin_cases j <;> simp only [unselect, select]
  · rw [Equiv.symm_apply_apply]
  · rw [← mul_assoc, neg_mul_neg, realSign_sq, one_mul]
  · have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have h := realSign_sq y
    change -realSign y * Complex.I * (realSign y * Complex.I * f 2 s) = f 2 s
    linear_combination -(Complex.I*Complex.I*f 2 s)*h - f 2 s*hi
  · rw [neg_neg]

/-- The padded LCU is executed as a full operator, then read or reflected. -/
def lcu {S : Type*} (perm : Equiv.Perm S) (x y : ℝ) (f : Joint S) : Joint S :=
  jointPrepare x y (select perm x y (jointPrepare x y f))

def lcuInverse {S : Type*} (perm : Equiv.Perm S) (x y : ℝ) (f : Joint S) : Joint S :=
  jointPrepare x y (unselect perm x y (jointPrepare x y f))

theorem lcu_leftInverse {S : Type*} (perm : Equiv.Perm S) (x y : ℝ) (hs : |x|+|y| ≤ 3) :
    Function.LeftInverse (lcuInverse perm x y) (lcu perm x y) := by
  intro f
  rw [lcu, lcuInverse, jointPrepare_inverse x y hs _, unselect_select,
    jointPrepare_inverse x y hs _]

theorem lcu_rightInverse {S : Type*} (perm : Equiv.Perm S) (x y : ℝ) (hs : |x|+|y| ≤ 3) :
    Function.RightInverse (lcuInverse perm x y) (lcu perm x y) := by
  intro f
  rw [lcu, lcuInverse, jointPrepare_inverse x y hs _, select_unselect,
    jointPrepare_inverse x y hs _]

/-- Embed the original signed input state at selector label zero. -/
def zeroSeed {S : Type*} (f : S → ℂ) : Joint S :=
  fun j s => coordinate 0 j * f s

theorem prepare_mul (x y : ℝ) (f : Fin 8 → ℂ) (z : ℂ) (j : Fin 8) :
    prepare x y (fun i => f i*z) j = prepare x y f j*z := by
  have ho : overlap (mirror x y) (fun i => f i*z) = overlap (mirror x y) f*z := by
    simp only [overlap, mul_assoc, Finset.sum_mul]
  rw [prepare, ho, prepare]
  ring

theorem projection_lcu {S : Type*} (perm : Equiv.Perm S) (x y : ℝ)
    (f : S → ℂ) (s : S) : lcu perm x y (zeroSeed f) 0 s = compressed perm x y f s := by
  have hp : jointPrepare x y (zeroSeed f) =
      fun j s => prepare x y (coordinate 0) j * f s := by
    funext j s
    exact prepare_mul x y (coordinate 0) (f s) j
  rw [lcu, hp]
  rfl

/-- Adjoint of the signed seed embedding as a finite sum of amplitudes. -/
def adjointSeed {V A : Type*} [Fintype A] (α : ℂ) (f : Seed V A → ℂ) (v : V) : ℂ :=
  ∑ label : A × (Bool × Bool), conj (α*sign label.2.2)*f (v,label)

theorem adjointSeed_embedding {V A : Type*} [Fintype A] (α : ℂ)
    (hα : (Fintype.card (A × (Bool × Bool)) : ℝ)*Complex.normSq α = 1)
    (f : V → ℂ) : adjointSeed (A := A) α (embedding α f) = f := by
  funext v
  have hsign (b : Bool) : Complex.normSq (sign b) = 1 := by cases b <;> simp [sign]
  have h (u : A × (Bool × Bool)) :
      conj (α*sign u.2.2)*embedding α f (v,u) = (Complex.normSq α : ℂ)*f v := by
    rw [embedding]
    change conj (α*sign u.2.2)*((α*sign u.2.2)*f v) = _
    rw [← mul_assoc, ← Complex.normSq_eq_conj_mul_self, map_mul, hsign, mul_one]
  rw [adjointSeed, Finset.sum_congr rfl (fun u _ => h u)]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  have hα' : (Fintype.card (A × (Bool × Bool)) : ℂ)*(Complex.normSq α : ℂ) = 1 := by
    exact_mod_cast hα
  rw [hα', one_mul]

def inputProject {V A : Type*} [Fintype A] (α : ℂ) (f : Joint (Seed V A)) :
    Joint (Seed V A) :=
  zeroSeed (embedding α (adjointSeed α (f 0)))

def outputReflect {S : Type*} (f : Joint S) : Joint S :=
  fun j s => if j = 0 then f j s else -f j s

def inputReflect {V A : Type*} [Fintype A] (α : ℂ) (f : Joint (Seed V A)) :
    Joint (Seed V A) :=
  fun j s => f j s - 2*inputProject α f j s

/-- One double reflection on the actual encoded seed space. -/
def walk {V A : Type*} [Fintype A] (perm : Equiv.Perm (Seed V A)) (x y : ℝ) (α : ℂ)
    (f : Joint (Seed V A)) : Joint (Seed V A) :=
  lcuInverse perm x y (outputReflect (lcu perm x y (inputReflect α f)))

/-- The actual raw XOR substitution preserves the original seed and scratch
    semantics for both transport directions inside the walk. -/
theorem raw_transport_actions {n L width : ℕ}
    (defect : MGGVertex n → MGGSlot × Fin L → Bool)
    (encode : Seed (MGGVertex n) (MGGSlot × Fin L) ≃ DeviceXor.Register width)
    (s : Seed (MGGVertex n) (MGGSlot × Fin L)) :
    let p := DeviceXor.encodedMargulis defect encode
    let zero : DeviceXor.Register width := fun _ => false
    DeviceXor.execute p DeviceXor.forward (encode s,zero) =
      (encode (margulisTransport n L defect s),zero) ∧
    DeviceXor.execute p DeviceXor.backward (encode s,zero) =
      (encode ((margulisTransport n L defect).symm s),zero) := by
  dsimp only
  refine ⟨DeviceXor.encoded_margulis_forward defect encode s, ?_⟩
  rw [DeviceXor.execute_backward]
  simp [DeviceXor.encodedMargulis]

/-- Mixed-radix address of a physical seed. The address works also when the
    grid size or the assignment count is not a power of two. -/
def seedFin (n L : ℕ) : Seed (MGGVertex n) (MGGSlot × Fin L) ≃
    Fin (n*n * ((2*(2*4)*L)*(2*2))) :=
  (Equiv.prodCongr finProdFinEquiv
    ((Equiv.prodCongr
      ((Equiv.prodCongr
        ((Equiv.prodCongr finTwoEquiv.symm
          ((Equiv.prodCongr finTwoEquiv.symm (Equiv.refl (Fin 4))).trans finProdFinEquiv)).trans
          finProdFinEquiv) (Equiv.refl (Fin L))).trans finProdFinEquiv)
      ((Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans finProdFinEquiv)).trans
      finProdFinEquiv)).trans finProdFinEquiv

/-- The padded binary width depends only on the two public sizes. -/
def seedWidth (n L : ℕ) : ℕ := Nat.clog 2 (n*n * ((2*(2*4)*L)*(2*2)))

def bitAddress (b : ℕ) : BitVec b ↪ DeviceXor.Register b where
  toFun w i := w.getLsbD i.val
  inj' := by
    intro w v h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    exact congrFun h ⟨i,hi⟩

def seedEncode (n L : ℕ) :
    Seed (MGGVertex n) (MGGSlot × Fin L) ↪ DeviceXor.Register (seedWidth n L) :=
  (seedFin n L).toEmbedding.trans <|
    (Fin.castLEEmb (Nat.le_pow_clog (by decide : 1 < 2) _)).trans <|
      (BitVec.equivFin.toEquiv.symm.toEmbedding.trans (bitAddress _))

/-- Pad the genuine permutation by the identity on unused bit strings. -/
def paddedTransport {n L : ℕ} (defect : MGGVertex n → MGGSlot × Fin L → Bool) :
    Equiv.Perm (DeviceXor.Register (seedWidth n L)) :=
  (margulisTransport n L defect).viaFintypeEmbedding (seedEncode n L)

theorem padded_raw_transport {n L : ℕ} (defect : MGGVertex n → MGGSlot × Fin L → Bool)
    (s : Seed (MGGVertex n) (MGGSlot × Fin L)) :
    let p := paddedTransport defect
    let zero : DeviceXor.Register (seedWidth n L) := fun _ => false
    DeviceXor.execute p DeviceXor.forward (seedEncode n L s,zero) =
      (seedEncode n L (margulisTransport n L defect s),zero) ∧
    DeviceXor.execute p DeviceXor.backward (seedEncode n L s,zero) =
      (seedEncode n L ((margulisTransport n L defect).symm s),zero) := by
  dsimp only
  rw [DeviceXor.execute_forward, DeviceXor.execute_backward]
  have h (z : Seed (MGGVertex n) (MGGSlot × Fin L)) :
      paddedTransport defect (seedEncode n L z) = seedEncode n L (margulisTransport n L defect z) :=
    Equiv.Perm.viaFintypeEmbedding_apply_image _ _ _
  refine ⟨congrArg (fun v => (v,fun _ => false)) (h s), ?_⟩
  have hi : (paddedTransport defect).symm (seedEncode n L s) =
      seedEncode n L ((margulisTransport n L defect).symm s) := by
    apply (paddedTransport defect).injective
    rw [Equiv.apply_symm_apply, h, Equiv.apply_symm_apply]
  rw [hi]

end

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.LCUWalk
