import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGSourceCleanup
import Mathlib.Logic.Equiv.Fin.Basic
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath

/-! Shared physical banks and disjoint node work for actual copy-x followed by
the source scanner. Logical copy inputs are a/r/j; physical banks are a/j/r/x.
The constructed embeddings, not a quantum action certificate, fix that order. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace GrandDAGWord
variable {b J R Kp Ks L : ℕ}

abbrev Banks (b J R : ℕ) := (Fin b ⊕ Fin J) ⊕ (Fin R ⊕ Fin b)
abbrev Wires (b J R Kp Ks : ℕ) := Banks b J R ⊕ (Fin Kp ⊕ Fin Ks)
abbrev CopyParts (b J R Kp : ℕ) := (((Fin b ⊕ Fin R) ⊕ Fin J) ⊕ Fin Kp) ⊕ Fin b
abbrev ClearParts (b J R Ks : ℕ) := ((Fin b ⊕ Fin R) ⊕ Fin Ks) ⊕ (Fin b ⊕ Fin J)

def copyParts (b J R Kp : ℕ) : Fin (b+R+J+Kp+b) ≃ CopyParts b J R Kp :=
  let a := finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl (Fin J)))
  let c := finSumFinEquiv.symm.trans (Equiv.sumCongr a (Equiv.refl (Fin Kp)))
  finSumFinEquiv.symm.trans (Equiv.sumCongr c (Equiv.refl (Fin b)))

def clearParts (b J R Ks : ℕ) : Fin (b+R+Ks+(b+J)) ≃ ClearParts b J R Ks :=
  let a := finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl (Fin Ks)))
  finSumFinEquiv.symm.trans (Equiv.sumCongr a finSumFinEquiv.symm)

def copyTag : CopyParts b J R Kp ↪ Wires b J R Kp Ks where
  toFun := fun p => match p with
    | .inl (.inl (.inl (.inl a))) => .inl (.inl (.inl a))
    | .inl (.inl (.inl (.inr r))) => .inl (.inr (.inl r))
    | .inl (.inl (.inr j)) => .inl (.inl (.inr j))
    | .inl (.inr w) => .inr (.inl w)
    | .inr x => .inl (.inr (.inr x))
  inj' := by
    intro x y h
    rcases x with (((a|r)|j)|w)|x <;> rcases y with (((a'|r')|j')|w')|x' <;> simp_all

def clearTag : ClearParts b J R Ks ↪ Wires b J R Kp Ks where
  toFun := fun p => match p with
    | .inl (.inl (.inl x)) => .inl (.inr (.inr x))
    | .inl (.inl (.inr r)) => .inl (.inr (.inl r))
    | .inl (.inr w) => .inr (.inr w)
    | .inr (.inl a) => .inl (.inl (.inl a))
    | .inr (.inr j) => .inl (.inl (.inr j))
  inj' := by
    intro x y h
    rcases x with ((x|r)|w)|(a|j) <;> rcases y with ((x'|r')|w')|(a'|j') <;> simp_all

def copyWire (b J R Kp Ks : ℕ) : Fin (b+R+J+Kp+b) ↪ Wires b J R Kp Ks :=
  (copyParts b J R Kp).toEmbedding.trans copyTag
def clearWire (b J R Kp Ks : ℕ) : Fin (b+R+Ks+(b+J)) ↪ Wires b J R Kp Ks :=
  (clearParts b J R Ks).toEmbedding.trans clearTag

/-- Computable compact layout a/j/r/x/copyWork/clearWork, also usable as the
domain of any larger physical injection with arbitrary gaps and spectators. -/
def canonical (b J R Kp Ks : ℕ) :
    Wires b J R Kp Ks ≃ Fin ((b+J+(R+b))+(Kp+Ks)) :=
  (Equiv.sumCongr
    ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv)
    finSumFinEquiv).trans finSumFinEquiv

def values (a : Reg b) (j : Reg J) (r : Reg R) (x : Reg b) : Wires b J R Kp Ks → Bool :=
  Sum.elim (Sum.elim (Sum.elim a j) (Sum.elim r x)) (fun _ => false)

noncomputable def state (e : Wires b J R Kp Ks ↪ Fin L) (bg : Reg L)
    (a : Reg b) (j : Reg J) (r : Reg R) (x : Reg b) : Reg L :=
  Function.extend e (values a j r x) bg

def copyInput (a : Reg b) (j : Reg J) (r : Reg R) : Reg (b+R+J) :=
  Fin.addCases (Fin.addCases a r) j

private theorem input_pack {m n o : ℕ} (x : Reg m) (y : Reg o) :
    booleanDAGInput m n o x y = Fin.addCases (Fin.addCases x (fun _ => false)) y := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · refine Fin.addCases (fun t => ?_) (fun t => ?_) k
    · have h : t.val < m := t.isLt
      simp [booleanDAGInput, h]
    · have h0 : ¬ m+t.val < m := by omega
      have h1 : m+t.val < m+n := by omega
      simp [booleanDAGInput, h0, h1]
  · have h0 : ¬ m+n+k.val < m := by omega
    have h1 : ¬ m+n+k.val < m+n := by omega
    simp [booleanDAGInput, h0, h1]

theorem copy_view (a : Reg b) (j : Reg J) (r : Reg R) (x : Reg b)
    (i : Fin (b+R+J+Kp+b)) :
    values (Kp:=Kp) (Ks:=Ks) a j r x (copyWire b J R Kp Ks i) =
      booleanDAGInput (b+R+J) Kp b (copyInput a j r) x i := by
  obtain ⟨p,rfl⟩ := (copyParts b J R Kp).symm.surjective i
  rcases p with (((a'|r')|j')|w)|x' <;>
    simp [copyWire, copyParts, copyTag, values, input_pack, copyInput]

theorem clear_view (a : Reg b) (j : Reg J) (r : Reg R) (x : Reg b)
    (i : Fin (b+R+Ks+(b+J))) :
    values (Kp:=Kp) (Ks:=Ks) a j r x (clearWire b J R Kp Ks i) =
      booleanDAGInput (b+R) Ks (b+J) (Fin.addCases x r) (Fin.addCases a j) i := by
  obtain ⟨p,rfl⟩ := (clearParts b J R Ks).symm.surjective i
  rcases p with ((x'|r')|w)|(a'|j') <;>
    simp [clearWire, clearParts, clearTag, values, input_pack]

private theorem extend_replace {A W : Type} (f : A ↪ W) (e : W ↪ Fin L)
    (bg : Reg L) (v w : W → Bool) (z : A → Bool)
    (hin : ∀ i, z i = w (f i))
    (hout : ∀ t, (¬∃ i, f i=t) → w t = v t) :
    Function.extend (f.trans e) z (Function.extend e v bg) = Function.extend e w bg := by
  classical
  funext t
  by_cases ht : ∃ u, e u=t
  · obtain ⟨u,rfl⟩ := ht
    by_cases hu : ∃ i, f i=u
    · obtain ⟨i,rfl⟩ := hu
      change Function.extend (f.trans e) z (Function.extend e v bg) ((f.trans e) i) = _
      rw [(f.trans e).injective.extend_apply, e.injective.extend_apply]
      exact hin i
    · have hnot : ¬∃ i, (f.trans e) i = e u := by
        rintro ⟨i,hi⟩
        exact hu ⟨i,e.injective hi⟩
      rw [Function.extend_apply' _ _ _ hnot, e.injective.extend_apply, e.injective.extend_apply]
      exact (hout u hu).symm
  · have hnot : ¬∃ i, (f.trans e) i=t := by
      rintro ⟨i,hi⟩
      exact ht ⟨f i,hi⟩
    rw [Function.extend_apply' _ _ _ hnot, Function.extend_apply' _ _ _ ht,
      Function.extend_apply' _ _ _ ht]

theorem copy_extend (e : Wires b J R Kp Ks ↪ Fin L) (bg : Reg L)
    (a : Reg b) (j : Reg J) (r : Reg R) (x₀ x₁ : Reg b) :
    wireContextExtend ((copyWire b J R Kp Ks).trans e) (state e bg a j r x₀)
      (booleanDAGInput (b+R+J) Kp b (copyInput a j r) x₁) = state e bg a j r x₁ := by
  apply extend_replace
  · intro i
    exact (copy_view a j r x₁ i).symm
  · intro t ht
    rcases t with ((a'|j')|(r'|x'))|(w|s)
    · exact False.elim (ht ⟨(copyParts b J R Kp).symm (.inl (.inl (.inl (.inl a')))), by simp [copyWire, copyTag]⟩)
    · exact False.elim (ht ⟨(copyParts b J R Kp).symm (.inl (.inl (.inr j'))), by simp [copyWire, copyTag]⟩)
    · exact False.elim (ht ⟨(copyParts b J R Kp).symm (.inl (.inl (.inl (.inr r')))), by simp [copyWire, copyTag]⟩)
    · exact False.elim (ht ⟨(copyParts b J R Kp).symm (.inr x'), by simp [copyWire, copyTag]⟩)
    · exact False.elim (ht ⟨(copyParts b J R Kp).symm (.inl (.inr w)), by simp [copyWire, copyTag]⟩)
    · rfl

theorem clear_extend (e : Wires b J R Kp Ks ↪ Fin L) (bg : Reg L)
    (a₀ a₁ : Reg b) (j₀ j₁ : Reg J) (r : Reg R) (x : Reg b) :
    wireContextExtend ((clearWire b J R Kp Ks).trans e) (state e bg a₀ j₀ r x)
      (booleanDAGInput (b+R) Ks (b+J) (Fin.addCases x r) (Fin.addCases a₁ j₁)) =
        state e bg a₁ j₁ r x := by
  apply extend_replace
  · intro i
    exact (clear_view a₁ j₁ r x i).symm
  · intro t ht
    rcases t with ((a'|j')|(r'|x'))|(w|s)
    · exact False.elim (ht ⟨(clearParts b J R Ks).symm (.inr (.inl a')), by simp [clearWire, clearTag]⟩)
    · exact False.elim (ht ⟨(clearParts b J R Ks).symm (.inr (.inr j')), by simp [clearWire, clearTag]⟩)
    · exact False.elim (ht ⟨(clearParts b J R Ks).symm (.inl (.inl (.inr r'))), by simp [clearWire, clearTag]⟩)
    · exact False.elim (ht ⟨(clearParts b J R Ks).symm (.inl (.inl (.inl x'))), by simp [clearWire, clearTag]⟩)
    · rfl
    · exact False.elim (ht ⟨(clearParts b J R Ks).symm (.inl (.inr s)), by simp [clearWire, clearTag]⟩)
end GrandDAGWord
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
