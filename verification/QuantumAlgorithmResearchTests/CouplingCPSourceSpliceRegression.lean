import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCountArray
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath

/-! The alternative block compiler preserves the complete original block.
Its private implementation is accessed only through the public equality;
these tests neither name a private symbol nor replace Frozen's splice.
Full-precision runtime generation belongs to the separate actual profile. -/
namespace Tests.CouplingCPSourceSplice
set_option autoImplicit false
set_option warningAsError true
open QuantumAlgorithmResearch.CouplingCPCharacterization
open General General.GrandDAGBlock General.GrandDAGCounts General.GrandDAGScan

-- Obtain the whole implementation witness from the real public equality,
-- then check all structural projections and both old/new value interfaces.
-- The dependent graph is packaged with its node count, rather than compared
-- merely through its Boolean output values.
example {m k : ℕ} {ι τ : Type} (g : GrandDAGBlock m ι) (h : GrandDAGBlock k τ)
    (args : Fin k → ι) :
    ∃ implementation : GrandDAGBlock m (ι ⊕ τ),
      g.splice h args=implementation ∧
      implementation.nodes=g.nodes+h.nodes ∧
      (⟨implementation.nodes,implementation.graph⟩ : Σ n, BooleanDAG m n)=
        ⟨g.nodes+h.nodes,booleanDAGSplice g.graph (g.out ∘ args) h.graph⟩ ∧
      (∀ i, (implementation.out i).val=
        Sum.elim (fun i => (g.out i).val)
          (fun j => (booleanSpliceSource (M:=m) (K:=g.nodes) (m:=k) (n:=h.nodes)
            (g.out ∘ args) (h.out j)).val) i) ∧
      (∀ x i, implementation.value x (.inl i)=g.value x i) ∧
      (∀ x j, implementation.value x (.inr j)=h.value (g.value x ∘ args) j) := by
  have hwhole := GrandDAGBlock.splice_compiler_eq g h args
  refine ⟨_,hwhole,?_⟩
  rw [← hwhole]
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · intro i
    cases i <;> rfl
  · exact fun x i => GrandDAGBlock.value_splice_left g h args x i
  · exact fun x j => GrandDAGBlock.value_splice_right g h args x j

def base : GrandDAGBlock 2 (Fin 3) where
  nodes := 2
  graph := ((Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil : BooleanDAG 2 0).snoc (.constant false)).snoc (.xor 0 1)
  out := fun i => if i.val=0 then 0 else if i.val=1 then 2 else 3

def gadget : GrandDAGBlock 2 (Fin 4) where
  nodes := 2
  graph := ((Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil : BooleanDAG 2 0).snoc (.neg 0)).snoc (.conj 1 2)
  out := fun i => if i.val=0 then 0 else if i.val=2 then 3 else 2

def arguments (i : Fin 2) : Fin 3 := if i.val=0 then 0 else 2

def literalGraph : BooleanDAG 2 4 :=
  let g0 : BooleanDAG 2 0 := .nil
  let g1 := g0.snoc (.constant false)
  let g2 := g1.snoc (.xor 0 1)
  let g3 := g2.snoc (.neg 0)
  g3.snoc (.conj 3 4)

-- The gadget simultaneously reads an original input and a fresh base node.
-- Two gadget outputs deliberately alias the same fresh node.
example : (base.splice gadget arguments).nodes=4 := rfl
example : (base.splice gadget arguments).graph=literalGraph := rfl
example : (base.splice gadget arguments).out (.inl 0)=0 := rfl
example : (base.splice gadget arguments).out (.inl 1)=2 := rfl
example : (base.splice gadget arguments).out (.inl 2)=3 := rfl
example : (base.splice gadget arguments).out (.inr 0)=0 := rfl
example : (base.splice gadget arguments).out (.inr 1)=4 := rfl
example : (base.splice gadget arguments).out (.inr 2)=5 := rfl
example : (base.splice gadget arguments).out (.inr 3)=4 := rfl

example (x : Reg 2) : (base.splice gadget arguments).value x (.inr 2)=
    ((x 0 ^^ x 1) && !(x 0)) := rfl

-- The existing complete source-array interface is unchanged. This theorem
-- reads actual primitive outputs under the original classical lookup match;
-- no correct-count or quantum-output certificate is introduced by the splice.
example {b B R J n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ) (P : GrandSlots G (2^J))
    (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B)))
    (hflag : ∀ a r j,
      pre.value (sourcePreInput (b:=b) (R:=R) (J:=J) a r j) 0=(P.lookup a r j).isSome)
    (hraw : ∀ a r j x, P.lookup a r j=some x → ∀ i,
      pre.value (sourcePreInput (b:=b) (R:=R) (J:=J) a r j) i.succ=bits b x.val i)
    (k : ℕ) (hB : 0<B) (a : Fin n) (q : Position R J) :
    booleanWordLSBValue (k+1)
      (fun i => (array κ pre prob ratio k hB).value (bits b a.val) (index q i))=
      if hr : q.1.val<κ then
        GrandNumericalFields.slotCount G P (fields n κ prob ratio) (2^k) a
          (⟨q.1.val,hr⟩,q.2)
      else 0 :=
  value_array_count G P pre prob ratio hflag hraw k hB a q

example {b B R J : ℕ} (κ : ℕ) (pre : Preimage b R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*b) (Fin (2*B)))
    (k : ℕ) (hB : 0<B) :
    (array κ pre prob ratio k hB).nodes=
      1+((positions R J).map (fun q => (slot κ pre prob ratio k hB q.1 q.2).nodes)).sum :=
  nodes_array κ pre prob ratio k hB

-- The unchanged full-n1 dimensions include every one of the k+1 bits;
-- these are compile-time metadata identities, not a full-array evaluation.
example : OutputWidth 1 1 17=72 := rfl
example : (index ((0,1) : Position 1 1) (0 : Fin 18)).val=18 := rfl
example : (index ((1,0) : Position 1 1) (0 : Fin 18)).val=36 := rfl
example : (index ((1,1) : Position 1 1) (17 : Fin 18)).val=71 := rfl

end Tests.CouplingCPSourceSplice
