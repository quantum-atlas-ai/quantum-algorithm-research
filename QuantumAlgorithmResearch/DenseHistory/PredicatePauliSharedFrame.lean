import QuantumAlgorithmResearch.DenseHistory.PredicatePauliEvolution
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.MixturePaths
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
One actual predicate-controlled Pauli word in a fixed shared layout:
[P work, n original data, k passive clock, predicate flag, controller AND].
P bounds only the original auxiliary-plus-OAA demand. The final two real
wires are outside that pool and have the same addresses for every item.

The finite producer renames the complete existing guarded word. Source,
clock, flag and AND addresses all participate in one injective finite map.
The initial-point and rectangular-frame transports are proved from the
actual source zero frame and the actual two-zero controller frame. Unused
shared work starts at zero; data and all passive clock bits remain arbitrary.

The complete existing predicate error is transported by the true context
isometry, including any flag and source-work leakage. No approximate reset,
mask proof, predicate implementation, or executed free permutation is added.
This bounded module does not compose a sequence, build an ideal clock flow,
or extend to a purifier.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PredicatePauliSharedFrame

open Matrix TaylorFiniteInstructions
open TaylorInstructionEmbedding FiniteKnownControlWord PauliFiniteZeroFrame
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator

/-- A computable reader for the actual outer-first / AND-last physical wires. -/
def controlWires (G : ℕ) : Fin (G+2) ≃ Fin G ⊕ Fin 2 where
  toFun i := if h0 : i.val=0 then Sum.inr 0 else
    if hl : i.val=G+1 then Sum.inr 1 else Sum.inl ⟨i.val-1,by omega⟩
  invFun := Sum.elim (fun i => i.succ.castSucc)
    (fun t => if t=0 then 0 else Fin.last (G+1))
  left_inv i := by
    dsimp
    split_ifs with h0 hl
    · apply Fin.ext
      change 0=i.val
      omega
    · apply Fin.ext
      change G+1=i.val
      omega
    · apply Fin.ext
      change i.val-1+1=i.val
      omega
  right_inv z := by
    cases z with
    | inl i =>
      simp only [Sum.elim_inl,Fin.val_castSucc,Fin.val_succ]
      simp [Nat.ne_of_lt i.isLt]
    | inr t => fin_cases t <;> simp [Fin.last]

@[simp] theorem controlWires_old (G : ℕ) (i : Fin G) :
    controlWires G (oldWire i)=Sum.inl i := by
  change controlWires G i.succ.castSucc=Sum.inl i
  simp [controlWires,Nat.ne_of_lt i.isLt]

@[simp] theorem controlWires_symm_old (G : ℕ) (i : Fin G) :
    (controlWires G).symm (Sum.inl i)=oldWire i := rfl

@[simp] theorem controlWires_outer (G : ℕ) :
    controlWires G (outer G)=Sum.inr 0 := by
  change controlWires G (Fin.castSucc (0 : Fin (G+1)))=Sum.inr 0
  simp [controlWires]

@[simp] theorem controlWires_work (G : ℕ) :
    controlWires G (work G)=Sum.inr 1 := by simp [controlWires,work]

/-- Extend a genuine source injection by the identity on every passive bit. -/
def appendEmbedding {a A : ℕ} (k : ℕ) (e : Fin a ↪ Fin A) : Fin (a+k) ↪ Fin (A+k) :=
  ((finSumFinEquiv : Fin a ⊕ Fin k ≃ Fin (a+k)).symm.toEmbedding.trans
    (e.sumMap (Function.Embedding.refl (Fin k)))).trans
      (finSumFinEquiv : Fin A ⊕ Fin k ≃ Fin (A+k)).toEmbedding

@[simp] theorem appendEmbedding_left {a A : ℕ} (k : ℕ) (e : Fin a ↪ Fin A) (i : Fin a) :
    appendEmbedding k e (Fin.castAdd k i)=Fin.castAdd k (e i) := by
  change finSumFinEquiv (Sum.map e (Function.Embedding.refl (Fin k))
    (finSumFinEquiv.symm (Fin.castAdd k i)))=_
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

@[simp] theorem appendEmbedding_right {a A : ℕ} (k : ℕ) (e : Fin a ↪ Fin A) (i : Fin k) :
    appendEmbedding k e (Fin.natAdd a i)=Fin.natAdd A i := by
  change finSumFinEquiv (Sum.map e (Function.Embedding.refl (Fin k))
    (finSumFinEquiv.symm (Fin.natAdd a i)))=_
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- The entire guarded word is placed at once, with both control wires at
the fixed global suffix. The constructor reads finite addresses only. -/
def placement (m n w k P : ℕ) (hP : m+w ≤ P) :
    Fin (m+n+w+k+2) ↪ Fin (P+n+k+2) :=
  ((controlWires (m+n+w+k)).toEmbedding.trans
    ((appendEmbedding k (PauliFiniteSharedFrame.placement m n w P hP)).sumMap
      (Function.Embedding.refl (Fin 2)))).trans
        (finSumFinEquiv : Fin (P+n+k) ⊕ Fin 2 ≃ Fin (P+n+k+2)).toEmbedding

def sourceWire (m n w k : ℕ) (i : Fin (m+n+w)) : Fin (m+n+w+k+2) :=
  oldWire (Fin.castAdd k i)

def clockWire (m n w k : ℕ) (j : Fin k) : Fin (m+n+w+k+2) :=
  oldWire (Fin.natAdd (m+n+w) j)

theorem placement_old (m n w k P : ℕ) (hP : m+w ≤ P) (i : Fin (m+n+w+k)) :
    placement m n w k P hP (oldWire i)=
      Fin.castAdd 2 (appendEmbedding k (PauliFiniteSharedFrame.placement m n w P hP) i) := by
  change finSumFinEquiv
    (Sum.map (appendEmbedding k (PauliFiniteSharedFrame.placement m n w P hP))
      (Function.Embedding.refl (Fin 2)) (controlWires (m+n+w+k) (oldWire i)))=_
  rw [controlWires_old]
  rfl

theorem placement_source (m n w k P : ℕ) (hP : m+w ≤ P) (i : Fin (m+n+w)) :
    placement m n w k P hP (sourceWire m n w k i)=
      Fin.castAdd 2 (Fin.castAdd k (PauliFiniteSharedFrame.placement m n w P hP i)) := by
  rw [sourceWire,placement_old,appendEmbedding_left]

theorem placement_clock (m n w k P : ℕ) (hP : m+w ≤ P) (j : Fin k) :
    placement m n w k P hP (clockWire m n w k j)=
      Fin.castAdd 2 (Fin.natAdd (P+n) j) := by
  rw [clockWire,placement_old,appendEmbedding_right]

theorem placement_tail (m n w k P : ℕ) (hP : m+w ≤ P) (t : Fin 2) :
    placement m n w k P hP ((controlWires (m+n+w+k)).symm (Sum.inr t))=
      Fin.natAdd (P+n+k) t := by
  change finSumFinEquiv
    (Sum.map (appendEmbedding k (PauliFiniteSharedFrame.placement m n w P hP))
      (Function.Embedding.refl (Fin 2))
      (controlWires (m+n+w+k) ((controlWires (m+n+w+k)).symm (Sum.inr t))))=_
  rw [Equiv.apply_symm_apply]
  rfl

theorem placement_outer (m n w k P : ℕ) (hP : m+w ≤ P) :
    placement m n w k P hP (outer (m+n+w+k))=Fin.natAdd (P+n+k) (0 : Fin 2) := by
  have hh := placement_tail m n w k P hP 0
  simpa [controlWires,outer] using hh

theorem placement_work (m n w k P : ℕ) (hP : m+w ≤ P) :
    placement m n w k P hP (work (m+n+w+k))=Fin.natAdd (P+n+k) (1 : Fin 2) := by
  have hh := placement_tail m n w k P hP 1
  simpa [controlWires,work] using hh

/-- Generic local point of the actual predicate consumer. -/
noncomputable def localPoint (m n w k : ℕ) (d : Reg n) (c : Reg k) : Reg (m+n+w+k+2) :=
  FinitePredicateControl.inputPoint (m+n+w) k
    ((regAppendEquiv (m+n+w) k).symm (zeroPoint m n w d,c))

/-- A single canonical global point, independent of any local packet. -/
def globalPoint (P n k : ℕ) (d : Reg n) (c : Reg k) : Reg (P+n+k+2) :=
  (regAppendEquiv (P+n+k) 2).symm
    ((regAppendEquiv (P+n) k).symm (zeroPoint P n 0 d,c),ZeroStr 2)

theorem globalPoint_prefix (P n k : ℕ) (d : Reg n) (c : Reg k) (i : Fin (P+n)) :
    globalPoint P n k d c (Fin.castAdd 2 (Fin.castAdd k i))=zeroPoint P n 0 d i := by
  change (regAppendEquiv (P+n) k
    (regAppendEquiv (P+n+k) 2 (globalPoint P n k d c)).1).1 i=_
  simp only [globalPoint,Equiv.apply_symm_apply]

theorem globalPoint_clock (P n k : ℕ) (d : Reg n) (c : Reg k) (j : Fin k) :
    globalPoint P n k d c (Fin.castAdd 2 (Fin.natAdd (P+n) j))=c j := by
  change (regAppendEquiv (P+n) k
    (regAppendEquiv (P+n+k) 2 (globalPoint P n k d c)).1).2 j=_
  simp only [globalPoint,Equiv.apply_symm_apply]

theorem globalPoint_tail (P n k : ℕ) (d : Reg n) (c : Reg k) (t : Fin 2) :
    globalPoint P n k d c (Fin.natAdd (P+n+k) t)=false := by
  change (regAppendEquiv (P+n+k) 2 (globalPoint P n k d c)).2 t=false
  simp only [globalPoint,Equiv.apply_symm_apply,ZeroStr]

theorem globalPoint_data (P n k : ℕ) (d : Reg n) (c : Reg k) (i : Fin n) :
    globalPoint P n k d c (Fin.castAdd 2 (Fin.castAdd k (dataEmbedding P n 0 i)))=d i := by
  rw [globalPoint_prefix,zeroPoint_data]

/-- Every shared work bit, including all bits unused by this item, starts zero. -/
theorem globalPoint_work (P n k : ℕ) (d : Reg n) (c : Reg k) (i : Fin P) :
    globalPoint P n k d c (Fin.castAdd 2 (Fin.castAdd k (Fin.castAdd n i)))=false := by
  rw [globalPoint_prefix]
  exact zeroPoint_before_range P n 0 d _ i.isLt

theorem globalPoint_before (P n k : ℕ) (d : Reg n) (c : Reg k)
    (r : Fin (P+n+k+2)) (hr : r.val < P) : globalPoint P n k d c r=false := by
  let i : Fin P := ⟨r.val,hr⟩
  have he : Fin.castAdd 2 (Fin.castAdd k (Fin.castAdd n i))=r := Fin.ext rfl
  rw [← he,globalPoint_work]

theorem localPoint_source (m n w k : ℕ) (d : Reg n) (c : Reg k) (i : Fin (m+n+w)) :
    localPoint m n w k d c (sourceWire m n w k i)=zeroPoint m n w d i := by
  rw [localPoint,sourceWire,FinitePredicateControl.inputPoint_old]
  change (regAppendEquiv (m+n+w) k
    ((regAppendEquiv (m+n+w) k).symm (zeroPoint m n w d,c))).1 i=_
  rw [Equiv.apply_symm_apply]

theorem localPoint_clock (m n w k : ℕ) (d : Reg n) (c : Reg k) (j : Fin k) :
    localPoint m n w k d c (clockWire m n w k j)=c j := by
  rw [localPoint,clockWire,FinitePredicateControl.inputPoint_old]
  change (regAppendEquiv (m+n+w) k
    ((regAppendEquiv (m+n+w) k).symm (zeroPoint m n w d,c))).2 j=_
  rw [Equiv.apply_symm_apply]

theorem localPoint_tail (m n w k : ℕ) (d : Reg n) (c : Reg k) (t : Fin 2) :
    localPoint m n w k d c ((controlWires (m+n+w+k)).symm (Sum.inr t))=false := by
  fin_cases t
  · change localPoint m n w k d c (outer (m+n+w+k))=false
    exact FinitePredicateControl.inputPoint_outer _ _ _
  · change localPoint m n w k d c (work (m+n+w+k))=false
    exact FinitePredicateControl.inputPoint_work _ _ _

theorem point_read (m n w k P : ℕ) (hP : m+w ≤ P) (d : Reg n) (c : Reg k)
    (i : Fin (m+n+w+k+2)) :
    globalPoint P n k d c (placement m n w k P hP i)=localPoint m n w k d c i := by
  have hh : ∀ z : Fin (m+n+w+k) ⊕ Fin 2,
      globalPoint P n k d c (placement m n w k P hP ((controlWires _).symm z))=
        localPoint m n w k d c ((controlWires _).symm z) := by
    intro z
    cases z with
    | inr t => rw [placement_tail,globalPoint_tail,localPoint_tail]
    | inl j =>
      refine Fin.addCases (fun a : Fin (m+n+w) => ?_) (fun b : Fin k => ?_) j
      · change globalPoint P n k d c (placement m n w k P hP (sourceWire m n w k a))=
          localPoint m n w k d c (sourceWire m n w k a)
        rw [placement_source,globalPoint_prefix,localPoint_source]
        exact PauliFiniteSharedFrame.point_read m n w P hP d a
      · change globalPoint P n k d c (placement m n w k P hP (clockWire m n w k b))=
          localPoint m n w k d c (clockWire m n w k b)
        rw [placement_clock,globalPoint_clock,localPoint_clock]
  simpa only [Equiv.symm_apply_apply] using hh (controlWires (m+n+w+k) i)

theorem outside_before (m n w k P : ℕ) (hP : m+w ≤ P) (r : Fin (P+n+k+2))
    (hr : ¬∃ i,placement m n w k P hP i=r) : r.val < P := by
  revert hr
  refine Fin.addCases (fun z : Fin (P+n+k) => ?_) (fun t : Fin 2 => ?_) r
  · intro hz
    revert hz
    refine Fin.addCases (fun y : Fin (P+n) => ?_) (fun j : Fin k => ?_) z
    · intro hy
      apply PauliFiniteSharedFrame.outside_before m n w P hP y
      rintro ⟨i,hi⟩
      apply hy
      refine ⟨sourceWire m n w k i,?_⟩
      rw [placement_source,hi]
    · intro hj
      exact False.elim (hj ⟨clockWire m n w k j,placement_clock m n w k P hP j⟩)
  · intro ht
    exact False.elim (ht ⟨(controlWires _).symm (Sum.inr t),placement_tail m n w k P hP t⟩)

/-- Complete point transport, including every unused shared work coordinate. -/
theorem point_transport (m n w k P : ℕ) (hP : m+w ≤ P) (d : Reg n) (c : Reg k) :
    wireContextExtend (placement m n w k P hP) (ZeroStr (P+n+k+2))
      (localPoint m n w k d c)=globalPoint P n k d c := by
  funext r
  by_cases hr : ∃ i,placement m n w k P hP i=r
  · obtain ⟨i,rfl⟩ := hr
    rw [(wire_context_extend _ _ (placement m n w k P hP) (ZeroStr _)).1]
    exact (point_read m n w k P hP d c i).symm
  · rw [(wire_context_extend _ _ (placement m n w k P hP) (ZeroStr _)).2.1 _ r hr,
      globalPoint_before P n k d c r (outside_before m n w k P hP r hr)]
    rfl

noncomputable def localFrame (m n w k : ℕ) :
    Matrix (Reg (m+n+w+k+2)) (Reg n × Reg k) ℂ :=
  fun x p => Qatlib.Foundations.PureStateMath.Ket (localPoint m n w k p.1 p.2) x

noncomputable def globalFrame (P n k : ℕ) :
    Matrix (Reg (P+n+k+2)) (Reg n × Reg k) ℂ :=
  fun x p => Qatlib.Foundations.PureStateMath.Ket (globalPoint P n k p.1 p.2) x

theorem localFrame_ket (m n w k : ℕ) (p : Reg n × Reg k) :
    localFrame m n w k *ᵥ Qatlib.Foundations.PureStateMath.Ket p=Qatlib.Foundations.PureStateMath.Ket (localPoint m n w k p.1 p.2) := by
  funext x
  simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,localFrame]

theorem globalFrame_ket (P n k : ℕ) (p : Reg n × Reg k) :
    globalFrame P n k *ᵥ Qatlib.Foundations.PureStateMath.Ket p=Qatlib.Foundations.PureStateMath.Ket (globalPoint P n k p.1 p.2) := by
  funext x
  simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,globalFrame]

theorem globalFrame_isometry (P n k : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (globalFrame P n k) := by
  have hinj : Function.Injective (fun p : Reg n × Reg k => globalPoint P n k p.1 p.2) := by
    intro p q he
    apply Prod.ext
    · funext i
      have hh := congrFun he (Fin.castAdd 2 (Fin.castAdd k (dataEmbedding P n 0 i)))
      simpa only [globalPoint_data] using hh
    · funext j
      have hh := congrFun he (Fin.castAdd 2 (Fin.natAdd (P+n) j))
      simpa only [globalPoint_clock] using hh
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry
  ext p q
  by_cases hpq : p=q
  · subst q
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,globalFrame,Qatlib.Foundations.PureStateMath.Ket]
  · have hn : globalPoint P n k p.1 p.2 ≠ globalPoint P n k q.1 q.2 := fun he => hpq (hinj he)
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,globalFrame,Qatlib.Foundations.PureStateMath.Ket,Ne.symm hn,hpq]

noncomputable def contextFrame (m n w k P : ℕ) (hP : m+w ≤ P) :
    Matrix (Reg (P+n+k+2)) (Reg (m+n+w+k+2)) ℂ :=
  fun y x => Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (placement m n w k P hP) (ZeroStr _) x) y

theorem contextFrame_mulVec (m n w k P : ℕ) (hP : m+w ≤ P)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (m+n+w+k+2))) :
    contextFrame m n w k P hP *ᵥ ψ=wireContextEmbed (placement m n w k P hP) (ZeroStr _) ψ := by
  funext y
  simp [contextFrame,Matrix.mulVec,dotProduct,wireContextEmbed,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,mul_comm]

theorem contextFrame_norm (m n w k P : ℕ) (hP : m+w ≤ P)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (m+n+w+k+2))) :
    ‖toEuclidean_fromVec (contextFrame m n w k P hP *ᵥ ψ)‖=‖toEuclidean_fromVec ψ‖ := by
  rw [contextFrame_mulVec]
  exact TaylorPreparationPlacement.context_norm _ _ _

private theorem matrix_eq_of_kets {O I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix O I ℂ) (h : ∀ p,A *ᵥ Qatlib.Foundations.PureStateMath.Ket p=B *ᵥ Qatlib.Foundations.PureStateMath.Ket p) : A=B := by
  ext x p
  have hh := congrFun (h p) x
  simpa [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using hh

theorem frame_transport (m n w k P : ℕ) (hP : m+w ≤ P) :
    contextFrame m n w k P hP * localFrame m n w k=globalFrame P n k := by
  apply matrix_eq_of_kets
  intro p
  rw [← Matrix.mulVec_mulVec,localFrame_ket,contextFrame_mulVec,wire_context_ket,
    point_transport,globalFrame_ket]

noncomputable def sourceEnvironmentFrame (m n w k : ℕ) :
    Matrix (Reg (m+n+w+k)) (Reg n × Reg k) ℂ :=
  PauliFiniteEnvironmentEvolution.rowRelabel (regAppendEquiv (m+n+w) k).symm
    (zeroFrame m n w ⊗ₖ (1 : Matrix (Reg k) (Reg k) ℂ))

private theorem matrix_ket_entry {O I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix O I ℂ) (x : O) (y : I) : (A *ᵥ Qatlib.Foundations.PureStateMath.Ket y) x=A x y := by
  simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

theorem sourceEnvironmentFrame_ket (m n w k : ℕ) (d : Reg n) (c : Reg k) :
    sourceEnvironmentFrame m n w k *ᵥ Qatlib.Foundations.PureStateMath.Ket (d,c)=
      Qatlib.Foundations.PureStateMath.Ket ((regAppendEquiv (m+n+w) k).symm (zeroPoint m n w d,c)) := by
  funext x
  rw [matrix_ket_entry]
  have he : x=(regAppendEquiv (m+n+w) k).symm (zeroPoint m n w d,c) ↔
      (regAppendEquiv (m+n+w) k x).1=zeroPoint m n w d ∧
        (regAppendEquiv (m+n+w) k x).2=c := by
    constructor
    · rintro rfl
      simp
    · intro hh
      apply (regAppendEquiv (m+n+w) k).injective
      simpa only [Equiv.apply_symm_apply] using Prod.ext hh.1 hh.2
  change zeroFrame m n w (regAppendEquiv (m+n+w) k x).1 d *
    (1 : Matrix (Reg k) (Reg k) ℂ) (regAppendEquiv (m+n+w) k x).2 c = _
  simp only [zeroFrame,Matrix.of_apply,Qatlib.Foundations.PureStateMath.Ket,Matrix.one_apply,he]
  split_ifs <;> simp_all

abbrev aux (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) :=
  PauliFiniteSharedFrame.pauliAux n R hRn T s h J

abbrev oaa (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) :=
  PauliFiniteSharedFrame.pauliWork n R hRn T s h J

theorem sourceWidth_eq (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) :
    PredicatePauliEvolution.sourceWidth n R hRn T s h J=
      aux n R hRn T s h J+n+oaa n R hRn T s h J := rfl

/-- This is derived from the actual composed frame, not supplied as an input. -/
theorem actualFrame_ket (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s k : ℕ)
    (h J : ℕ → ℚ) (d : Reg n) (c : Reg k) :
    PredicatePauliEvolution.initialFrame n R hRn T s k h J *ᵥ Qatlib.Foundations.PureStateMath.Ket (d,c)=
      Qatlib.Foundations.PureStateMath.Ket (localPoint (aux n R hRn T s h J) n (oaa n R hRn T s h J) k d c) := by
  have he : PauliFiniteEnvironmentEvolution.environmentFrame n R hRn T s k h J=
      sourceEnvironmentFrame (aux n R hRn T s h J) n (oaa n R hRn T s h J) k :=
    PredicatePauliEvolution.environmentFrame_zero n R hRn T s k h J
  rw [PredicatePauliEvolution.initialFrame,← Matrix.mulVec_mulVec,he]
  erw [sourceEnvironmentFrame_ket]
  exact FinitePredicateControl.inputFrame_ket _ _ _

theorem actualFrame_eq (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s k : ℕ) (h J : ℕ → ℚ) :
    PredicatePauliEvolution.initialFrame n R hRn T s k h J=
      localFrame (aux n R hRn T s h J) n (oaa n R hRn T s h J) k := by
  apply matrix_eq_of_kets
  intro p
  rcases p with ⟨d,c⟩
  rw [actualFrame_ket]
  erw [localFrame_ket]

theorem actualFrame_transport (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s k : ℕ)
    (h J : ℕ → ℚ) (P : ℕ)
    (hP : aux n R hRn T s h J+oaa n R hRn T s h J ≤ P) :
    let F : Matrix (Reg (aux n R hRn T s h J+n+oaa n R hRn T s h J+k+2))
        (Reg n × Reg k) ℂ := PredicatePauliEvolution.initialFrame n R hRn T s k h J
    contextFrame (aux n R hRn T s h J) n (oaa n R hRn T s h J) k P hP *
      F=globalFrame P n k := by
  dsimp only
  rw [actualFrame_eq,frame_transport]

/-- Actual complete finite guarded word, with every physical wire renamed. -/
def instructions (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s b : ℕ) (h J : ℕ → ℚ)
    (P : ℕ) (hP : aux n R hRn T s h J+oaa n R hRn T s h J ≤ P)
    {k : ℕ} (g : FinitePredicateControl.Guard k) : List (Instruction (P+n+k+2)) :=
  renameWord (placement (aux n R hRn T s h J) n (oaa n R hRn T s h J) k P hP)
    (PredicatePauliEvolution.instructions n R hRn T s b h J g)

def inverseInstructions (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s b : ℕ) (h J : ℕ → ℚ)
    (P : ℕ) (hP : aux n R hRn T s h J+oaa n R hRn T s h J ≤ P)
    {k : ℕ} (g : FinitePredicateControl.Guard k) : List (Instruction (P+n+k+2)) :=
  wordAdjoint (instructions n R hRn T s b h J P hP g)

theorem length_eq (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s b : ℕ) (h J : ℕ → ℚ)
    (P : ℕ) (hP : aux n R hRn T s h J+oaa n R hRn T s h J ≤ P)
    {k : ℕ} (g : FinitePredicateControl.Guard k) :
    (instructions n R hRn T s b h J P hP g).length=
      (PredicatePauliEvolution.instructions n R hRn T s b h J g).length :=
  renameWord_length _ _

/-- Strong actual context law on all local states, including dirty work.
Only physical legality is required by the already proved context program. -/
theorem context_intertwining (m n w k P : ℕ) (hP : m+w ≤ P)
    (word : List (Instruction (m+n+w+k+2))) (hw : reflectionLegal (word.map interpret)) :
    matrix (renameWord (placement m n w k P hP) word) * contextFrame m n w k P hP=
      contextFrame m n w k P hP * matrix word := by
  ext y x
  have hh := context_program (placement m n w k P hP) (ZeroStr _) word hw (Qatlib.Foundations.PureStateMath.Ket x)
  rw [run_reflectionCompile,run_reflectionCompile,
    ← contextFrame_mulVec,← contextFrame_mulVec] at hh
  simpa [matrix,ApplyGate,Matrix.mul_apply,Matrix.mulVec_mulVec,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using congrFun hh y

theorem resources (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s b : ℕ) (h J : ℕ → ℚ)
    (P : ℕ) (hP : aux n R hRn T s h J+oaa n R hRn T s h J ≤ P)
    {k : ℕ} (g : FinitePredicateControl.Guard k) :
    reflectionLegal ((instructions n R hRn T s b h J P hP g).map interpret) ∧
      QueryCount (reflectionCompile ((instructions n R hRn T s b h J P hP g).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions n R hRn T s b h J P hP g).map interpret)) ≤
        31 * adjointGateCount (TaylorQueryInstructions.compile
          (PauliFiniteInputEvolution.instructions n R hRn T s h J)) + 2*g.computeCost := by
  have hr := renameWord_resources
    (placement (aux n R hRn T s h J) n (oaa n R hRn T s h J) k P hP)
    (PredicatePauliEvolution.instructions n R hRn T s b h J g)
    (PredicatePauliEvolution.resources n R hRn T s b h J g).1
  have hc := (PredicatePauliEvolution.resources n R hRn T s b h J g).2.2
  rw [gateCount_reflectionCompile,List.length_map] at hc
  exact ⟨hr.1,hr.2.1,hr.2.2.le.trans hc⟩

theorem instructions_unitary (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s b : ℕ)
    (h J : ℕ → ℚ) (P : ℕ)
    (hP : aux n R hRn T s h J+oaa n R hRn T s h J ≤ P)
    {k : ℕ} (g : FinitePredicateControl.Guard k) :
    matrix (instructions n R hRn T s b h J P hP g) ∈ Matrix.unitaryGroup (Reg (P+n+k+2)) ℂ :=
  reflectionProgramMatrix_unitary _ (resources n R hRn T s b h J P hP g).1

/-- The same complete original-cut predicate error on arbitrary data/clock
entanglement. Both control wires and every work wire remain in the residual. -/
theorem output_error (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s b : ℕ) (h J : ℕ → ℚ)
    (P : ℕ) (hP : aux n R hRn T s h J+oaa n R hRn T s h J ≤ P)
    {k : ℕ} (g : FinitePredicateControl.Guard k) (Ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg k)) :
    ‖toEuclidean_fromVec
      (matrix (instructions n R hRn T s b h J P hP g) *ᵥ (globalFrame P n k *ᵥ Ψ)-
        globalFrame P n k *ᵥ (PredicatePauliEvolution.target n R T h J g *ᵥ Ψ))‖ ≤
      (1/(2 : ℝ)^s +
        4*(FiniteKnownControlWhole.rotationCount
          (FinitePredicateControl.prefixBody k
            (PredicatePauliEvolution.sourceWord n R hRn T s h J)) : ℝ)/(2 : ℝ)^b) *
        ‖toEuclidean_fromVec Ψ‖ := by
  let C := contextFrame (aux n R hRn T s h J) n (oaa n R hRn T s h J) k P hP
  let F : Matrix (Reg (aux n R hRn T s h J+n+oaa n R hRn T s h J+k+2))
      (Reg n × Reg k) ℂ := PredicatePauliEvolution.initialFrame n R hRn T s k h J
  let U := PredicatePauliEvolution.target n R T h J g
  let L : List (Instruction (aux n R hRn T s h J+n+oaa n R hRn T s h J+k+2)) :=
    PredicatePauliEvolution.instructions n R hRn T s b h J g
  have hf : C*F=globalFrame P n k := actualFrame_transport n R hRn T s k h J P hP
  have hi : matrix (instructions n R hRn T s b h J P hP g)*C=C*matrix L :=
    context_intertwining _ n _ k P hP L (PredicatePauliEvolution.resources n R hRn T s b h J g).1
  have hr : matrix (instructions n R hRn T s b h J P hP g)*globalFrame P n k-
      globalFrame P n k*U = C*(matrix L*F-F*U) := by
    calc
      _ = (matrix (instructions n R hRn T s b h J P hP g)*C)*F-C*(F*U) := by
        simp only [← hf,Matrix.mul_assoc]
      _ = _ := by rw [hi,Matrix.mul_sub]; simp only [Matrix.mul_assoc]
  have hv := congrArg (fun A => A*ᵥΨ) hr
  simp only [Matrix.sub_mulVec,← Matrix.mulVec_mulVec] at hv
  change ‖toEuclidean_fromVec
    (matrix (instructions n R hRn T s b h J P hP g)*ᵥ(globalFrame P n k*ᵥΨ)-
      globalFrame P n k*ᵥ(U*ᵥΨ))‖ ≤ _
  rw [hv,contextFrame_norm]
  exact PredicatePauliEvolution.original_output_error n R hRn T s b h J g Ψ

theorem inverse_resources (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s b : ℕ)
    (h J : ℕ → ℚ) (P : ℕ)
    (hP : aux n R hRn T s h J+oaa n R hRn T s h J ≤ P)
    {k : ℕ} (g : FinitePredicateControl.Guard k) :
    reflectionLegal ((inverseInstructions n R hRn T s b h J P hP g).map interpret) ∧
      (inverseInstructions n R hRn T s b h J P hP g).length=
        (instructions n R hRn T s b h J P hP g).length ∧
      QueryCount (reflectionCompile ((inverseInstructions n R hRn T s b h J P hP g).map interpret))=0 ∧
      GateCount (reflectionCompile ((inverseInstructions n R hRn T s b h J P hP g).map interpret)) ≤
        31 * adjointGateCount (TaylorQueryInstructions.compile
          (PauliFiniteInputEvolution.instructions n R hRn T s h J)) + 2*g.computeCost := by
  refine ⟨?_,wordAdjoint_length _,queryCount_reflectionCompile _,?_⟩
  · rw [inverseInstructions,interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (resources n R hRn T s b h J P hP g).1
  · rw [gateCount_reflectionCompile,List.length_map,inverseInstructions,wordAdjoint_length]
    have hh := (resources n R hRn T s b h J P hP g).2.2
    simpa only [gateCount_reflectionCompile,List.length_map] using hh

theorem inverse_matrix (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s b : ℕ)
    (h J : ℕ → ℚ) (P : ℕ)
    (hP : aux n R hRn T s h J+oaa n R hRn T s h J ≤ P)
    {k : ℕ} (g : FinitePredicateControl.Guard k) :
    matrix (inverseInstructions n R hRn T s b h J P hP g)=
      (matrix (instructions n R hRn T s b h J P hP g))ᴴ :=
  matrix_wordAdjoint _ (resources n R hRn T s b h J P hP g).1

end QuantumAlgorithmResearch.DenseHistory.PredicatePauliSharedFrame
