import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeEmbeddingNorm
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeSwapTransport
import Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel

/-! Exact operator embedding on an arbitrary selected subregister. Every
unselected coordinate is retained as an identity spectator, with no zero-state
or product-state restriction. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.TriangleSpectralBound
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {K P : Type*} [Fintype K] [Fintype P] [DecidableEq K] [DecidableEq P]

def splitSelectedWires (w : K ↪ P) :
    (P → Fin 2) ≃ (K → Fin 2) × ({p : P // p ∉ Set.range w} → Fin 2) where
  toFun x := (x ∘ w, fun p => x p)
  invFun x p := if h : p ∈ Set.range w then x.1 (Classical.choose h) else x.2 ⟨p,h⟩
  left_inv x := by
    funext p
    dsimp only
    split_ifs with h
    · exact congrArg x (Classical.choose_spec h)
    · rfl
  right_inv x := by
    apply Prod.ext
    · funext k
      dsimp only [Function.comp_apply]
      have h : w k ∈ Set.range w := ⟨k,rfl⟩
      rw [dif_pos h]
      exact congrArg x.1 (w.injective (Classical.choose_spec h))
    · funext p
      dsimp only
      rw [dif_neg p.property]

def embedSelected (w : K ↪ P) (A : Matrix (K → Fin 2) (K → Fin 2) ℂ) :
    Matrix (P → Fin 2) (P → Fin 2) ℂ :=
  relabelGate (splitSelectedWires w).symm (TensorGate A 1)

omit [DecidableEq K] in
theorem embedSelected_apply (w : K ↪ P) (A : Matrix (K → Fin 2) (K → Fin 2) ℂ)
    (x y : P → Fin 2) :
    embedSelected w A x y =
      if (∀ p : P, p ∉ Set.range w → x p=y p) then A (x ∘ w) (y ∘ w) else 0 := by
  have he : (fun p : {p : P // p ∉ Set.range w} => x p)=
      (fun p : {p : P // p ∉ Set.range w} => y p) ↔
      ∀ p : P, p ∉ Set.range w → x p=y p := by
    constructor
    · intro h p hp
      exact congrFun h ⟨p,hp⟩
    · intro h
      funext p
      exact h p p.property
  simp only [embedSelected,relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,
    Equiv.symm_symm,splitSelectedWires,Equiv.coe_fn_mk,tensorGate_apply,Matrix.one_apply,he]
  split_ifs <;> simp

theorem embedSelected_mul (w : K ↪ P)
    (A B : Matrix (K → Fin 2) (K → Fin 2) ℂ) :
    embedSelected w (A*B)=embedSelected w A*embedSelected w B := by
  unfold embedSelected
  rw [← CircuitRelabel.relabelGate_mul,tensorGate_mul,Matrix.one_mul]

theorem embedSelected_one (w : K ↪ P) :
    embedSelected w (1 : Matrix (K → Fin 2) (K → Fin 2) ℂ)=1 := by
  rw [embedSelected,tensorGate_one,CircuitRelabel.relabelGate_one]

theorem embedSelected_conjTranspose (w : K ↪ P)
    (A : Matrix (K → Fin 2) (K → Fin 2) ℂ) :
    embedSelected w Aᴴ=(embedSelected w A)ᴴ := by
  unfold embedSelected
  have hs : (relabelGate (splitSelectedWires w).symm (TensorGate A 1))ᴴ=
      relabelGate (splitSelectedWires w).symm (TensorGate A 1)ᴴ := rfl
  rw [hs,tensorGate_conjTranspose,Matrix.conjTranspose_one]

theorem embedSelected_unitary (w : K ↪ P)
    (A : Matrix (K → Fin 2) (K → Fin 2) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (K → Fin 2) ℂ) :
    embedSelected w A ∈ Matrix.unitaryGroup (P → Fin 2) ℂ := by
  rw [embedSelected,relabelGate_mem_unitaryGroup]
  exact tensorGate_unitary hA (Submonoid.one_mem _)

theorem embedSelected_norm_error (w : K ↪ P)
    (A B : Matrix (K → Fin 2) (K → Fin 2) ℂ) :
    ‖embedSelected w A-embedSelected w B‖=‖A-B‖ := by
  rw [embedSelected,embedSelected,l2_norm_relabelGate_sub]
  exact (l2_tensor_ancilla_error (J := {p : P // p ∉ Set.range w} → Fin 2) A B).1

omit [Fintype P] [DecidableEq P] in
private theorem selected_perm_inv_apply (π : Equiv.Perm P) (p : P) : π⁻¹ (π p)=p := by
  change (π⁻¹*π) p=p
  rw [inv_mul_cancel]
  rfl

omit [Fintype P] [DecidableEq P] in
private theorem selected_perm_apply_inv (π : Equiv.Perm P) (p : P) : π (π⁻¹ p)=p := by
  change (π*π⁻¹) p=p
  rw [mul_inv_cancel]
  rfl

private theorem selected_perm_left_apply (π : Equiv.Perm P)
    (M : Matrix (P → Fin 2) (P → Fin 2) ℂ) (x y : P → Fin 2) :
    (qubitPermMatrix π*M) x y=M (x ∘ π) y := by
  simp only [Matrix.mul_apply,qubitPermMatrix,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]

private theorem selected_perm_inverse_right_apply (π : Equiv.Perm P)
    (M : Matrix (P → Fin 2) (P → Fin 2) ℂ) (x y : P → Fin 2) :
    (M*qubitPermMatrix π⁻¹) x y=M x (y ∘ π) := by
  have he (z : P → Fin 2) : z ∘ (π⁻¹ : Equiv.Perm P)=y ↔ z=y ∘ π := by
    constructor
    · intro h
      funext p
      have hi := congrFun h (π p)
      simpa only [Function.comp_apply,selected_perm_inv_apply] using hi
    · intro h
      subst z
      funext p
      simp only [Function.comp_apply,selected_perm_apply_inv]
  simp only [Matrix.mul_apply,qubitPermMatrix,he,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

omit [DecidableEq K] in
/-- Covariance for every local matrix, including arbitrary full phases and
arbitrary spectator states. Original wire w k is transported to π (w k). -/
theorem qubitPermutation_selected_transport (π : Equiv.Perm P) (w : K ↪ P)
    (A : Matrix (K → Fin 2) (K → Fin 2) ℂ) :
    qubitPermMatrix π*embedSelected w A*qubitPermMatrix π⁻¹=
      embedSelected (w.trans π.toEmbedding) A := by
  ext x y
  rw [selected_perm_inverse_right_apply,selected_perm_left_apply,embedSelected_apply,
    embedSelected_apply]
  have he : (∀ p : P, p ∉ Set.range w → x (π p)=y (π p)) ↔
      (∀ p : P, p ∉ Set.range (w.trans π.toEmbedding) → x p=y p) := by
    constructor
    · intro h p hp
      have hn : π⁻¹ p ∉ Set.range w := by
        rintro ⟨k,hk⟩
        apply hp
        refine ⟨k,?_⟩
        change π (w k)=p
        rw [hk,selected_perm_apply_inv]
      simpa only [selected_perm_apply_inv] using h (π⁻¹ p) hn
    · intro h p hp
      apply h (π p)
      rintro ⟨k,hk⟩
      apply hp
      exact ⟨k,π.injective hk⟩
  by_cases hl : ∀ p : P, p ∉ Set.range w → (x ∘ π) p=(y ∘ π) p
  · have hr : ∀ p : P, p ∉ Set.range (w.trans π.toEmbedding) → x p=y p := he.mp hl
    rw [if_pos hl,if_pos hr]
    rfl
  · have hr : ¬(∀ p : P, p ∉ Set.range (w.trans π.toEmbedding) → x p=y p) :=
      fun hr => hl (he.mpr hr)
    rw [if_neg hl,if_neg hr]

#print axioms splitSelectedWires
#print axioms embedSelected
#print axioms embedSelected_apply
#print axioms embedSelected_mul
#print axioms embedSelected_one
#print axioms embedSelected_conjTranspose
#print axioms embedSelected_unitary
#print axioms embedSelected_norm_error
#print axioms qubitPermutation_selected_transport
end TrotterLongRangeResearch
