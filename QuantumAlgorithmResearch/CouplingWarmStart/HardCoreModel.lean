import QuantumAlgorithmResearch.CouplingWarmStart.HardCoreRaw
import QuantumAlgorithmResearch.CouplingWarmStart.LocalSource
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelHelpers
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath

/-!
# Legal hard-core bit configurations and the actual local decomposition

Frozen contract `SW-HC-MODEL`: `HCConfig G` is the subtype of the original
`Fin n -> Bool` functions satisfying `hcLegal`. The update is exactly the
restriction of `hcRawUpdate`, not a newly chosen chain. A selected vertex's
bit is cleared to form a context. Free contexts retain an independent local
bit; blocked legal configurations necessarily have that bit false.

The explicit equivalence `localSplit` and its inverse only manipulate that
single bit and test the actual neighborhood. They prove the conjugacy with
`localClassicalUpdate` on every legal configuration. The coin convention is
public: `boolEquivFin2 false = 0` and `boolEquivFin2 true = 1`, so `Fin 2` coin
one is the particle-insertion coin. No independent-set enumeration, ranking
oracle, stationary-law table, or exponential preprocessing is used here.
This module does not claim stationary weights, contraction, or circuit cost.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QuantumAlgorithmResearch.CouplingWarmStart

variable {n : ℕ}

/-- The actual legal n-bit configurations, not an index into an enumerated table. -/
abbrev HCConfig (G : SimpleGraph (Fin n)) := {x : Fin n → Bool // hcLegal G x}

@[simp] theorem hcCoinLabel_false : boolEquivFin2 false = (0 : Fin 2) := rfl
@[simp] theorem hcCoinLabel_true : boolEquivFin2 true = (1 : Fin 2) := rfl
@[simp] theorem hcCoinBit_zero : boolEquivFin2.symm (0 : Fin 2) = false := rfl
@[simp] theorem hcCoinBit_one : boolEquivFin2.symm (1 : Fin 2) = true := rfl

/-- The empty independent set is a genuine legal starting configuration. -/
theorem hcLegal_zero (G : SimpleGraph (Fin n)) : hcLegal G (fun _ => false) := by
  simp [hcLegal]

/-- Clearing a vertex preserves legality without any neighborhood condition. -/
theorem hcLegal_clear (G : SimpleGraph (Fin n)) (v : Fin n) (x : Fin n → Bool)
    (hx : hcLegal G x) : hcLegal G (Function.update x v false) := by
  intro a u hau ha
  by_cases hav : a = v
  · subst a
    simp at ha
  · by_cases huv : u = v
    · subst u
      simp
    · have ha' : x a = true := by simpa [Function.update_of_ne hav] using ha
      simpa [Function.update_of_ne huv] using hx a u hau ha'

/-- Setting a free vertex to either Boolean value preserves legality. -/
theorem hcLegal_set_of_free (G : SimpleGraph (Fin n)) (v : Fin n)
    (x : Fin n → Bool) (hx : hcLegal G x) (hf : hcFree G v x) (b : Bool) :
    hcLegal G (Function.update x v b) := by
  intro a u hau ha
  by_cases hav : a = v
  · subst a
    simpa [Function.update_of_ne hau.ne'] using hf u hau
  · by_cases huv : u = v
    · subst u
      have ha' : x a = true := by simpa [Function.update_of_ne hav] using ha
      have hz := hf a hau.symm
      simp [ha'] at hz
    · have ha' : x a = true := by simpa [Function.update_of_ne hav] using ha
      simpa [Function.update_of_ne huv] using hx a u hau ha'

/-- The selected vertex is not its own neighbor, so its bit cannot affect freeness. -/
theorem hcFree_update_iff (G : SimpleGraph (Fin n)) (v : Fin n)
    (x : Fin n → Bool) (b : Bool) :
    hcFree G v (Function.update x v b) ↔ hcFree G v x := by
  constructor <;> intro hf u hu
  · simpa [Function.update_of_ne hu.ne'] using hf u hu
  · simpa [Function.update_of_ne hu.ne'] using hf u hu

/-- A blocked vertex in a legal configuration must already be empty. -/
theorem hcLegal_blocked_value (G : SimpleGraph (Fin n)) (v : Fin n)
    (x : Fin n → Bool) (hx : hcLegal G x) (hf : ¬ hcFree G v x) : x v = false := by
  cases hb : x v with
  | false => rfl
  | true => exact (hf (fun u hu => hx v u hu hb)).elim

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The original raw shared-coin update always stays in the legal state space. -/
theorem hcRawUpdate_legal (v : Fin n) (b : Bool) (x : Fin n → Bool)
    (hx : hcLegal G x) : hcLegal G (hcRawUpdate G v b x) := by
  by_cases hf : hcFree G v x
  · simpa [hcRawUpdate, hcFreeBit, hf] using hcLegal_set_of_free G v x hx hf b
  · simpa [hcRawUpdate, hcFreeBit, hf] using hcLegal_clear G v x hx

/-- The literal empty-set start used by the actual classical preheating program. -/
def hcEmpty : HCConfig G := ⟨fun _ => false, hcLegal_zero G⟩

/-- Clear just the selected bit, retaining the proof of legality. -/
def hcErase (v : Fin n) (x : HCConfig G) : HCConfig G :=
  ⟨Function.update x.val v false, hcLegal_clear G v x.val x.property⟩

/-- Restrict the original raw update to its proved invariant legal state space. -/
def hcUpdate (v : Fin n) (b : Bool) (x : HCConfig G) : HCConfig G :=
  ⟨hcRawUpdate G v b x.val, hcRawUpdate_legal G v b x.val x.property⟩

omit [DecidableRel G.Adj] in
@[simp] theorem hcErase_val (v : Fin n) (x : HCConfig G) :
    (hcErase G v x).val = Function.update x.val v false := rfl

@[simp] theorem hcUpdate_val (v : Fin n) (b : Bool) (x : HCConfig G) :
    (hcUpdate G v b x).val = hcRawUpdate G v b x.val := rfl

omit [DecidableRel G.Adj] in
@[simp] theorem hcErase_selected (v : Fin n) (x : HCConfig G) :
    (hcErase G v x).val v = false := by simp [hcErase]

omit [DecidableRel G.Adj] in
@[simp] theorem hcErase_free_iff (v : Fin n) (x : HCConfig G) :
    hcFree G v (hcErase G v x).val ↔ hcFree G v x.val := hcFree_update_iff G v x.val false

omit [DecidableRel G.Adj] in
/-- Restoring the old selected bit after clearing recovers the complete configuration. -/
theorem hcErase_restore (v : Fin n) (x : HCConfig G) :
    Function.update (hcErase G v x).val v (x.val v) = x.val := by
  simp [hcErase]

omit [DecidableRel G.Adj] in
@[simp] theorem hcErase_of_empty_selected (v : Fin n) (x : HCConfig G)
    (hv : x.val v = false) : hcErase G v x = x := by
  apply Subtype.ext
  simp [hcErase, ← hv]

/-- A free context is a legal bit string with the selected bit cleared. -/
abbrev HCFreeContext (v : Fin n) :=
  {x : HCConfig G // x.val v = false ∧ hcFree G v x.val}

/-- A blocked context retains only its mandatory zero selected bit. -/
abbrev HCBlockedContext (v : Fin n) :=
  {x : HCConfig G // x.val v = false ∧ ¬ hcFree G v x.val}

/-- Split the actual legal string by a coherent mathematical free/blocked label. -/
def hcSplit (v : Fin n) (x : HCConfig G) :
    Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState (HCFreeContext G v) (HCBlockedContext G v) :=
  if hf : hcFree G v x.val then
    Sum.inl (⟨hcErase G v x, hcErase_selected G v x, (hcErase_free_iff G v x).2 hf⟩,
      boolEquivFin2 (x.val v))
  else Sum.inr ⟨x, hcLegal_blocked_value G v x.val x.property hf, hf⟩

/-- Reconstruct a legal string by setting only the selected free bit. -/
def hcJoin (v : Fin n) : Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState (HCFreeContext G v) (HCBlockedContext G v) → HCConfig G
  | Sum.inl (z, a) =>
      ⟨Function.update z.val.val v (boolEquivFin2.symm a),
        hcLegal_set_of_free G v z.val.val z.val.property z.property.2 (boolEquivFin2.symm a)⟩
  | Sum.inr z => z.val

theorem hcJoin_hcSplit (v : Fin n) (x : HCConfig G) : hcJoin G v (hcSplit G v x) = x := by
  by_cases hf : hcFree G v x.val
  · simp only [hcSplit, dif_pos hf, hcJoin]
    apply Subtype.ext
    simp [hcErase]
  · simp [hcSplit, hf, hcJoin]

theorem hcSplit_hcJoin (v : Fin n)
    (s : Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState (HCFreeContext G v) (HCBlockedContext G v)) :
    hcSplit G v (hcJoin G v s) = s := by
  rcases s with ⟨z, a⟩ | z
  · have hf : hcFree G v (hcJoin G v (Sum.inl (z, a))).val :=
      (hcFree_update_iff G v z.val.val (boolEquivFin2.symm a)).2 z.property.2
    rw [hcSplit, dif_pos hf]
    apply congrArg Sum.inl
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      simp only [hcErase, hcJoin, Function.update_idem]
      exact (Function.update_eq_self_iff).2 z.property.1.symm
    · simp [hcJoin]
  · have hf : ¬ hcFree G v (hcJoin G v (Sum.inr z)).val := z.property.2
    rw [hcSplit, dif_neg hf]
    apply congrArg Sum.inr
    apply Subtype.ext
    rfl

/-- The actual legal state space is exactly free contexts with one bit, plus blocked contexts. -/
def localSplit (v : Fin n) :
    HCConfig G ≃ Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState (HCFreeContext G v) (HCBlockedContext G v) where
  toFun := hcSplit G v
  invFun := hcJoin G v
  left_inv := hcJoin_hcSplit G v
  right_inv := hcSplit_hcJoin G v

@[simp] theorem localSplit_symm_free_val (v : Fin n) (z : HCFreeContext G v) (a : Fin 2) :
    ((localSplit G v).symm (Sum.inl (z, a))).val =
      Function.update z.val.val v (boolEquivFin2.symm a) := rfl

@[simp] theorem localSplit_symm_blocked_val (v : Fin n) (z : HCBlockedContext G v) :
    ((localSplit G v).symm (Sum.inr z)).val = z.val.val := rfl

/-- The actual shared coin changes only the free local bit under reconstruction. -/
theorem hcUpdate_hcJoin (v : Fin n) (b : Fin 2)
    (s : Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState (HCFreeContext G v) (HCBlockedContext G v)) :
    hcUpdate G v (boolEquivFin2.symm b) (hcJoin G v s) =
      hcJoin G v (localClassicalUpdate b s) := by
  rcases s with ⟨z, a⟩ | z
  · have hf : hcFree G v (Function.update z.val.val v (boolEquivFin2.symm a)) :=
      (hcFree_update_iff G v z.val.val (boolEquivFin2.symm a)).2 z.property.2
    apply Subtype.ext
    simp [hcUpdate, hcJoin, hcRawUpdate, hcFreeBit, hf, localClassicalUpdate]
  · apply Subtype.ext
    simp [hcUpdate, hcJoin, hcRawUpdate, hcFreeBit, z.property.2, localClassicalUpdate,
      ← z.property.1]

/-- Exact conjugacy with the same local source update, for every legal configuration. -/
theorem localSplit_conjugates_hcUpdate (v : Fin n) (b : Fin 2) (x : HCConfig G) :
    localSplit G v (hcUpdate G v (boolEquivFin2.symm b) x) =
      localClassicalUpdate b (localSplit G v x) := by
  have h := hcUpdate_hcJoin G v b (hcSplit G v x)
  rw [hcJoin_hcSplit] at h
  change hcSplit G v (hcUpdate G v (boolEquivFin2.symm b) x) =
    localClassicalUpdate b (hcSplit G v x)
  rw [h, hcSplit_hcJoin]

end QuantumAlgorithmResearch.CouplingWarmStart
