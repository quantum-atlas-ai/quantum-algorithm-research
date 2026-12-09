import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandBooleanFiniteData
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCountArray
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanCountFrame
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanSourceBank
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Consumer of the actual count-array address constructor.
The table constructor still pays for each actual slot and its output queries.
Only range/length proofs are erased; no original output callback is evaluated
when the finite output table is converted to typed addresses. Physical-table
reification remains separately paid. This is not a raw-byte validator or a
universal host-clock theorem. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCountOutputData
set_option autoImplicit false
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open GrandDAGCounts
open RegisteredScanMass

variable {m B R J k p L : ℕ}

theorem addresses_lt (κ : ℕ) (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) :
    ∀ a ∈ outputAddresses κ pre prob ratio k hB,
      a < m + (array κ pre prob ratio k hB).nodes := by
  intro a ha
  rw [outputAddresses_eq] at ha
  rcases List.mem_ofFn.mp ha with ⟨i, hi⟩
  subst a
  exact ((array κ pre prob ratio k hB).out i).isLt

abbrev fromValues {n o : ℕ} (g : BooleanDAG m n) (values : List ℕ)
    (hlen : values.length = o) (hbound : ∀ a ∈ values, a < m+n)
    (e : Fin (m+n+o) ↪ Fin L) : GrandBooleanFiniteData.Data m n o L :=
  GrandBooleanFiniteData.fromValues g values hlen hbound e

/-- Actual single-pass table consumer. The original `array.out` occurs only
in erased correctness/range proofs; all runtime outputs come from the table. -/
def data (κ : ℕ) (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B)
    (e : Fin (m + (array κ pre prob ratio k hB).nodes + OutputWidth R J k) ↪ Fin L) :
    GrandBooleanFiniteData.Data m (array κ pre prob ratio k hB).nodes (OutputWidth R J k) L :=
  GrandBooleanFiniteData.fromValues (array κ pre prob ratio k hB).graph
    (outputAddresses κ pre prob ratio k hB)
    (by rw [outputAddresses_eq, List.length_ofFn])
    (addresses_lt κ pre prob ratio k hB) e

theorem out_data (κ : ℕ) (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B)
    (e : Fin (m + (array κ pre prob ratio k hB).nodes + OutputWidth R J k) ↪ Fin L) :
    (data κ pre prob ratio k hB e).out =
      (array κ pre prob ratio k hB).out := by
  funext i
  apply Fin.ext
  simp [GrandBooleanFiniteData.Data.out, data,
    GrandBooleanFiniteData.Data.fromValues, outputAddresses_eq]

theorem embedding_data (κ : ℕ) (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B)
    (e : Fin (m + (array κ pre prob ratio k hB).nodes + OutputWidth R J k) ↪ Fin L) :
    (data κ pre prob ratio k hB e).embedding = e := by
  unfold data
  exact GrandBooleanFiniteData.embedding_fromValues _ _ _ _ e

theorem native_data (κ : ℕ) (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B)
    (e : Fin (m + (array κ pre prob ratio k hB).nodes + OutputWidth R J k) ↪ Fin L) :
    (data κ pre prob ratio k hB e).native =
      grandBooleanNative (array κ pre prob ratio k hB).graph
        (array κ pre prob ratio k hB).out e := by
  change grandBooleanNative _ (data κ pre prob ratio k hB e).out
    (data κ pre prob ratio k hB e).embedding = _
  rw [out_data, embedding_data]
  rfl

theorem code_data (κ : ℕ) (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B)
    (e : Fin (m + (array κ pre prob ratio k hB).nodes + OutputWidth R J k) ↪ Fin L) :
    (data κ pre prob ratio k hB e).code =
      grandBooleanCode (array κ pre prob ratio k hB).graph
        (array κ pre prob ratio k hB).out e := by
  change grandBooleanCode _ (data κ pre prob ratio k hB e).out
    (data κ pre prob ratio k hB e).embedding = _
  rw [out_data, embedding_data]
  rfl

/-- Direct specialization of `data` to `RegisteredScanCountFrame.countEmbedding`
when `R = p + 1` (so `OutputWidth (p + 1) J k = slots p * (2^J * (k + 1))`). -/
theorem code_data_countLoad (κ : ℕ) (pre : GrandDAGScan.Preimage m (p + 1) J)
    (prob : GrandDAGBlock (p + 1) (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) (b : ℕ) (hb : 0 < b) :
    (data κ pre prob ratio k hB
      (RegisteredScanCountFrame.countEmbedding (c := 2^J * (k + 1)) (p := p)
        (array κ pre prob ratio k hB) b hb)).code =
      RegisteredScanCountFrame.countLoad (c := 2^J * (k + 1)) (p := p)
        (array κ pre prob ratio k hB) b hb :=
  code_data κ pre prob ratio k hB _

/-- Positive-height scan-frame finite data constructed from `outputAddresses`
and `RegisteredScanCountFrame.countEmbedding` on `RegisteredScanSourceBank.leafArray`. -/
def scanData (κ : ℕ) (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b) :
    GrandBooleanFiniteData.Data m
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap).nodes
      (slots p * (k + 1))
      (RegisteredScanCountFrame.width
        (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb) :=
  GrandBooleanFiniteData.fromValues
    (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap).graph
    (outputAddresses κ pre prob ratio k hB)
    (by rw [outputAddresses_eq, List.length_ofFn, RegisteredScanSourceBank.output_width hcap])
    (addresses_lt κ pre prob ratio k hB)
    (RegisteredScanCountFrame.countEmbedding
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb)

theorem out_scanData (κ : ℕ) (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b) :
    (scanData κ pre prob ratio k hB hcap b hb).out =
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap).out := by
  funext i
  apply Fin.ext
  simp [GrandBooleanFiniteData.Data.out, scanData,
    GrandBooleanFiniteData.Data.fromValues, outputAddresses_eq,
    RegisteredScanSourceBank.leafArray, GrandDAGBlock.select]
  exact congrArg (fun j => ((array κ pre prob ratio k hB).out j).val) (Fin.ext rfl)

theorem embedding_scanData (κ : ℕ) (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b) :
    (scanData κ pre prob ratio k hB hcap b hb).embedding =
      RegisteredScanCountFrame.countEmbedding
        (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb := by
  unfold scanData
  exact GrandBooleanFiniteData.embedding_fromValues _ _ _ _ _

theorem native_scanData (κ : ℕ) (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b) :
    (scanData κ pre prob ratio k hB hcap b hb).native =
      grandBooleanNative
        (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap).graph
        (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap).out
        (RegisteredScanCountFrame.countEmbedding
          (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb) := by
  change grandBooleanNative _ (scanData κ pre prob ratio k hB hcap b hb).out
    (scanData κ pre prob ratio k hB hcap b hb).embedding = _
  rw [out_scanData, embedding_scanData]
  rfl

theorem code_scanData (κ : ℕ) (pre : GrandDAGScan.Preimage m R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b) :
    (scanData κ pre prob ratio k hB hcap b hb).code =
      RegisteredScanCountFrame.countLoad
        (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb := by
  change grandBooleanCode _ (scanData κ pre prob ratio k hB hcap b hb).out
    (scanData κ pre prob ratio k hB hcap b hb).embedding = _
  rw [out_scanData, embedding_scanData]
  rfl

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCountOutputData
