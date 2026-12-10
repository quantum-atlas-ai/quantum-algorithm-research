import QuantumAlgorithmResearch.CouplingCPCharacterization.CountArrayOutputAddresses
import QuantumAlgorithmResearchTests.CouplingCPGrandBooleanData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Strict consumers for `GrandBooleanFiniteData` and `GrandDAGCountOutputData`:
literal type signatures, concrete finite-table native/lowered emission,
repeated output selectors, nonmonotone physical wire tables, count-array
output-address lowering, and axiom checks. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace Tests.CouplingCPFiniteData
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandBooleanFiniteData
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCounts
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCountOutputData
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanMass
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open Tests.CouplingCPGrandBooleanData

example {m n o L : ℕ} (d : Data m n o L) :
    d.code = nativeLower d.native :=
  code_eq_nativeLower d

example {m n o L : ℕ} (d : Data m n o L) (f : Fin o → Fin (m+n))
    (hout : ∀ i : Fin o, d.outputs.get ⟨i.val, by rw [d.outputs_length]; exact i.isLt⟩ = f i) :
    d.out = f :=
  out_eq d f hout

example {m n o L : ℕ} (d : Data m n o L) (e : Fin (m+n+o) ↪ Fin L)
    (hphys : ∀ i : Fin (m+n+o), d.physical.get ⟨i.val, by rw [d.physical_length]; exact i.isLt⟩ = e i) :
    d.embedding = e :=
  embedding_eq d e hphys

example {m n o L : ℕ} (d : Data m n o L) (f : Fin o → Fin (m+n))
    (e : Fin (m+n+o) ↪ Fin L)
    (hout : ∀ i : Fin o, d.outputs.get ⟨i.val, by rw [d.outputs_length]; exact i.isLt⟩ = f i)
    (hphys : ∀ i : Fin (m+n+o), d.physical.get ⟨i.val, by rw [d.physical_length]; exact i.isLt⟩ = e i) :
    d.native = grandBooleanNative d.graph f e :=
  native_eq_grandBooleanNative d f e hout hphys

example {m n o L : ℕ} (d : Data m n o L) (f : Fin o → Fin (m+n))
    (e : Fin (m+n+o) ↪ Fin L)
    (hout : ∀ i : Fin o, d.outputs.get ⟨i.val, by rw [d.outputs_length]; exact i.isLt⟩ = f i)
    (hphys : ∀ i : Fin (m+n+o), d.physical.get ⟨i.val, by rw [d.physical_length]; exact i.isLt⟩ = e i) :
    d.code = grandBooleanCode d.graph f e :=
  code_eq_grandBooleanCode d f e hout hphys

example {m n o L : ℕ} (g : BooleanDAG m n) (f : Fin o → Fin (m+n))
    (e : Fin (m+n+o) ↪ Fin L) :
    (reify g f e).outputs = List.ofFn f ∧
    (reify g f e).physical = List.ofFn (fun i => e i) ∧
    (reify g f e).out = f ∧
    (reify g f e).embedding = e ∧
    (reify g f e).native = grandBooleanNative g f e ∧
    (reify g f e).code = grandBooleanCode g f e :=
  ⟨reify_outputs g f e, reify_physical g f e, out_reify g f e,
    embedding_reify g f e, native_reify g f e, code_reify g f e⟩

example {m n o L : ℕ} (g : BooleanDAG m n) (values : List ℕ)
    (hlen : values.length = o) (hbound : ∀ a ∈ values, a < m+n)
    (e : Fin (m+n+o) ↪ Fin L) (i : Fin o) :
    (GrandBooleanFiniteData.fromValues g values hlen hbound e).out i =
      ⟨values.get ⟨i.val, by rw [hlen]; exact i.isLt⟩, hbound _ (List.get_mem ..)⟩ ∧
    (GrandBooleanFiniteData.fromValues g values hlen hbound e).embedding = e :=
  ⟨out_fromValues g values hlen hbound e i, embedding_fromValues g values hlen hbound e⟩

example {m B R J k L : ℕ} (κ : ℕ) (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (hB : 0 < B)
    (e : Fin (m + (array κ pre prob ratio k hB).nodes + OutputWidth R J k) ↪ Fin L) :
    (∀ a ∈ outputAddresses κ pre prob ratio k hB,
      a < m + (array κ pre prob ratio k hB).nodes) ∧
    (data κ pre prob ratio k hB e).out = (array κ pre prob ratio k hB).out ∧
    (data κ pre prob ratio k hB e).embedding = e ∧
    (data κ pre prob ratio k hB e).native =
      grandBooleanNative (array κ pre prob ratio k hB).graph
        (array κ pre prob ratio k hB).out e ∧
    (data κ pre prob ratio k hB e).code =
      grandBooleanCode (array κ pre prob ratio k hB).graph
        (array κ pre prob ratio k hB).out e :=
  ⟨addresses_lt κ pre prob ratio k hB,
    out_data κ pre prob ratio k hB e,
    embedding_data κ pre prob ratio k hB e,
    native_data κ pre prob ratio k hB e,
    code_data κ pre prob ratio k hB e⟩

example {m B J k p : ℕ} (κ : ℕ) (pre : GrandDAGScan.Preimage m (p + 1) J)
    (prob : GrandDAGBlock (p + 1) (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (hB : 0 < B) (b : ℕ) (hb : 0 < b) :
    (data κ pre prob ratio k hB
      (RegisteredScanCountFrame.countEmbedding (c := 2^J * (k + 1)) (p := p)
        (array κ pre prob ratio k hB) b hb)).code =
      RegisteredScanCountFrame.countLoad (c := 2^J * (k + 1)) (p := p)
        (array κ pre prob ratio k hB) b hb :=
  code_data_countLoad κ pre prob ratio k hB b hb

example {m B R J k p : ℕ} (κ : ℕ) (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b) :
    (scanData κ pre prob ratio k hB hcap b hb).out =
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap).out ∧
    (scanData κ pre prob ratio k hB hcap b hb).embedding =
      RegisteredScanCountFrame.countEmbedding
        (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb ∧
    (scanData κ pre prob ratio k hB hcap b hb).native =
      grandBooleanNative
        (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap).graph
        (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap).out
        (RegisteredScanCountFrame.countEmbedding
          (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb) ∧
    (scanData κ pre prob ratio k hB hcap b hb).code =
      RegisteredScanCountFrame.countLoad
        (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb :=
  ⟨out_scanData κ pre prob ratio k hB hcap b hb,
    embedding_scanData κ pre prob ratio k hB hcap b hb,
    native_scanData κ pre prob ratio k hB hcap b hb,
    code_scanData κ pre prob ratio k hB hcap b hb⟩

-- Concrete finite-data lowering on the actual shared Boolean DAG fixture.
private def actualFiniteData : Data 2 6 2 12 :=
  GrandBooleanFiniteData.fromValues actualDAG [6, 7] rfl (by decide) actualEmbedding

example : (reify actualDAG actualOut actualEmbedding).native = actualNative := by decide
example : actualFiniteData.native = actualNative := by decide
example : actualFiniteData.code = actualLowered := by decide

-- Repeated output selectors and nonmonotone physical addresses in an explicit Data record.
private def repeatedOutputData : Data 1 1 2 5 where
  graph := Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.neg ⟨0, by decide⟩)
  outputs := [⟨1, by decide⟩, ⟨1, by decide⟩]
  outputs_length := rfl
  physical := [⟨3, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨0, by decide⟩]
  physical_length := rfl
  physical_nodup := by decide

example : repeatedOutputData.native =
    [.x 1, .cx 3 1, .cx 1 4, .cx 1 0, .cx 3 1, .x 1] := by decide

example : repeatedOutputData.code =
    [.x 1, .cx 3 1, .cx 1 4, .cx 1 0, .cx 3 1, .x 1] := by decide

-- Concrete small count-array output-address table check.
private def onePre : GrandDAGScan.Preimage 1 0 0 :=
  ⟨1, Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.constant true), ![1, 0]⟩
private def oneProb : GrandDAGBlock 0 (Fin 2) :=
  ⟨1, Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.constant true), ![0, 0]⟩
private def oneRatio : GrandDAGBlock 2 (Fin 2) :=
  ⟨1, Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.constant true), ![2, 2]⟩

example : outputAddresses (B := 1) 1 onePre oneProb oneRatio 0 (by decide) =
    [(((array (B := 1) 1 onePre oneProb oneRatio 0 (by decide)).out 0).val)] := by
  rw [outputAddresses_eq]
  rfl

#print axioms Data.out
#print axioms Data.embedding
#print axioms Data.native
#print axioms Data.code
#print axioms code_eq_nativeLower
#print axioms out_eq
#print axioms embedding_eq
#print axioms native_eq_grandBooleanNative
#print axioms code_eq_grandBooleanCode
#print axioms Data.reify
#print axioms out_reify
#print axioms embedding_reify
#print axioms native_reify
#print axioms code_reify
#print axioms Data.fromValues
#print axioms out_fromValues
#print axioms embedding_fromValues
#print axioms addresses_lt
#print axioms GrandDAGCountOutputData.data
#print axioms out_data
#print axioms embedding_data
#print axioms native_data
#print axioms code_data
#print axioms code_data_countLoad
#print axioms GrandDAGCountOutputData.scanData
#print axioms out_scanData
#print axioms embedding_scanData
#print axioms native_scanData
#print axioms code_scanData

end Tests.CouplingCPFiniteData
