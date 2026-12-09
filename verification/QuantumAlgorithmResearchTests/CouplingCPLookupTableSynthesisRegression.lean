import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGLookupTableSynthesis
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Tests

open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGLookupTableSynthesis

#check @booleanWordLSBValue_bits
#check @booleanWordLSBValue_bits_of_lt
#check @wordSelector
#check @wordBlock
#check @wordTable
#check @wordBlock_nodes
#check @wordTable_nodes
#check @matches_wordTable
#check @wordBlock_value
#check @wordBlock_value_eq
#check @pairWordBits
#check @pairWordBlock
#check @pairWordTable
#check @pairWordBlock_nodes
#check @pairWordTable_nodes
#check @matches_pairWordTable
#check @decodePair_pairWordBits
#check @pairWordBlock_decodePair
#check @pairWordBlock_decodePair_of_lt

#check @permImageBlock
#check @permImageTable
#check @permImageBlock_nodes
#check @permImageTable_nodes
#check @matches_permImageTable
#check @permImageBlock_value
#check @permPreimageSelector
#check @permPreimageBlock
#check @permPreimageTable
#check @permPreimageBlock_nodes
#check @permPreimageTable_nodes
#check @matches_permPreimageTable
#check @permPreimageBlock_value_zero
#check @permPreimageBlock_value_succ
#check @matchesLookup_perm

#check @muxBlocks
#check @muxTables
#check @muxBlocks_nodes
#check @muxTables_nodes
#check @matches_muxTables
#check @muxBlocks_value
#check @updateReg
#check @zeroAbove
#check @synthByBitsBlock
#check @synthByBitsTable
#check @treeSynthNodes
#check @synthByBitsBlock_nodes
#check @synthByBitsTable_nodes
#check @treeSynthNodes_add_eq
#check @treeSynthNodes_le
#check @matches_synthByBitsTable
#check @synthByBitsBlock_value
#check @synthBlock
#check @synthTable
#check @synthBlock_nodes
#check @synthTable_nodes
#check @synthBlock_nodes_le
#check @synthTable_nodes_le
#check @matches_synthTable
#check @synthBlock_value
#check @synthBlock_value_apply
#check @synthTable_value
#check @synthTable_descriptorBitBound_le

#check @decodeReg
#check @decodeReg_bits
#check @imageSpec
#check @synthImageBlock
#check @synthImageTable
#check @preimageSpec
#check @synthPreimageBlock
#check @synthPreimageTable
#check @probSpec
#check @synthProbBlock
#check @synthProbTable
#check @ratioSpec
#check @synthRatioBlock
#check @synthRatioTable
#check @matches_synthImageTable
#check @matches_synthPreimageTable
#check @matches_synthProbTable
#check @matches_synthRatioTable
#check @matchesLookup_synth
#check @fields_synthProb_synthRatio
#check @universal_source_table_synthesis

example :
    ∀ (b v : ℕ), v < 2 ^ b →
      booleanWordLSBValue b (GrandDAGScan.bits b v) = v :=
  @booleanWordLSBValue_bits_of_lt

example :
    ∀ (m o : ℕ) (w : Reg o),
      General.Matches (WireEnum.fin o) (wordTable m o w) (wordBlock m o w) :=
  @matches_wordTable

example :
    ∀ (m o : ℕ) (w : Reg o) (x : Reg m),
      (wordBlock m o w).value x = w :=
  @wordBlock_value_eq

example :
    ∀ (m B num den : ℕ),
      General.Matches (WireEnum.fin (2 * B))
        (pairWordTable m B num den) (pairWordBlock m B num den) :=
  @matches_pairWordTable

example :
    ∀ (m B num den : ℕ), num < 2 ^ B → den < 2 ^ B → ∀ (x : Reg m),
      GrandDAGCounts.decodePair ((pairWordBlock m B num den).value x) = (num, den) :=
  @pairWordBlock_decodePair_of_lt

example :
    ∀ (m R : ℕ) (σ : Equiv.Perm (Fin m)),
      General.Matches (WireEnum.fin m) (permImageTable m R σ) (permImageBlock m R σ) :=
  @matches_permImageTable

example :
    ∀ (m R J : ℕ) (σ : Equiv.Perm (Fin m)),
      General.Matches (WireEnum.fin (m + 1))
        (permPreimageTable m R J σ) (permPreimageBlock m R J σ) :=
  @matches_permPreimageTable

example :
    ∀ {n κ m R J : ℕ} {S : CouplingSource (Fin n)}
      (G : GrandRepresentation S κ)
      (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
      (σ : Equiv.Perm (Fin m)),
      n ≤ 2 ^ m → κ ≤ 2 ^ R →
      (∀ (r : Fin κ) (x : Fin n) (i : Fin m),
        GrandDAGScan.bits m (G.image r x).val i = GrandDAGScan.bits m x.val (σ i)) →
      (∀ (a : Fin n) (r : Fin κ) (j : Fin (2 ^ J)),
        (lookup a r j).isSome = true) →
      (∀ (a : Fin n) (r : Fin κ) (j : Fin (2 ^ J)) (x : Fin n),
        lookup a r j = some x → ∀ i : Fin m,
          GrandDAGScan.bits m x.val i = GrandDAGScan.bits m a.val (σ.symm i)) →
      GrandDAGScan.MatchesLookup G lookup
        (permImageBlock m R σ) (permPreimageBlock m R J σ) :=
  @matchesLookup_perm

example :
    ∀ {m o : ℕ} (c : Fin m)
      (tTrue tFalse : TableBlock m o) (gTrue gFalse : GrandDAGBlock m (Fin o)),
      General.Matches (WireEnum.fin o) tTrue gTrue →
      General.Matches (WireEnum.fin o) tFalse gFalse →
      General.Matches (WireEnum.fin o)
        (muxTables c tTrue tFalse) (muxBlocks c gTrue gFalse) :=
  @matches_muxTables

example :
    ∀ {m o : ℕ} (c : Fin m) (gTrue gFalse : GrandDAGBlock m (Fin o)) (x : Reg m),
      (muxBlocks c gTrue gFalse).value x =
        if x c then gTrue.value x else gFalse.value x :=
  @muxBlocks_value

example :
    ∀ (o k : ℕ), treeSynthNodes o k ≤ 2 ^ k * (3 * o + 2) :=
  @treeSynthNodes_le

example :
    ∀ (m o : ℕ) (f : Reg m → Reg o),
      General.Matches (WireEnum.fin o) (synthTable m o f) (synthBlock m o f) :=
  @matches_synthTable

example :
    ∀ (m o : ℕ) (f : Reg m → Reg o),
      (synthTable m o f).nodes ≤ 2 ^ m * (3 * o + 2) :=
  @synthTable_nodes_le

example :
    ∀ (m o : ℕ) (f : Reg m → Reg o) (x : Reg m) (i : Fin o),
      (synthTable m o f).value x i = f x i :=
  @synthTable_value

example :
    ∀ (m o : ℕ) (f : Reg m → Reg o),
      GrandDAGTableHostBill.descriptorBitBound (synthTable m o f) ≤
        tableBlockBitBill m (2 ^ m * (3 * o + 2)) o :=
  @synthTable_descriptorBitBound_le

example :
    ∀ {n κ m R J : ℕ} {S : CouplingSource (Fin n)}
      (G : GrandRepresentation S κ)
      (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n)),
      n ≤ 2 ^ m → κ ≤ 2 ^ R →
      GrandDAGScan.MatchesLookup G lookup
        (synthImageBlock G m R) (synthPreimageBlock m R J lookup) :=
  @matchesLookup_synth

example :
    ∀ {n κ m B R : ℕ} (D : GrandNumericalFields n κ),
      n ≤ 2 ^ m → κ ≤ 2 ^ R →
      (∀ r : Fin κ, (D.probability r).1 < 2 ^ B ∧ (D.probability r).2 < 2 ^ B) →
      (∀ x a : Fin n, (D.ratio x a).1 < 2 ^ B ∧ (D.ratio x a).2 < 2 ^ B) →
      GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ
        (synthProbBlock D R B) (synthRatioBlock D m B) = D :=
  @fields_synthProb_synthRatio

example :
    ∀ {n κ m B R J : ℕ} {S : CouplingSource (Fin n)}
      (G : GrandRepresentation S κ)
      (lookup : Fin n → Fin κ → Fin (2 ^ J) → Option (Fin n))
      (D : GrandNumericalFields n κ),
      n ≤ 2 ^ m → κ ≤ 2 ^ R →
      (∀ r : Fin κ, (D.probability r).1 < 2 ^ B ∧ (D.probability r).2 < 2 ^ B) →
      (∀ x a : Fin n, (D.ratio x a).1 < 2 ^ B ∧ (D.ratio x a).2 < 2 ^ B) →
      let imageT := synthImageTable G m R
      let image := synthImageBlock G m R
      let preT := synthPreimageTable m R J lookup
      let pre := synthPreimageBlock m R J lookup
      let probT := synthProbTable D R B
      let prob := synthProbBlock D R B
      let ratioT := synthRatioTable D m B
      let ratio := synthRatioBlock D m B
      General.Matches (WireEnum.fin m) imageT image ∧
        General.Matches (WireEnum.fin (m + 1)) preT pre ∧
        General.Matches (WireEnum.fin (2 * B)) probT prob ∧
        General.Matches (WireEnum.fin (2 * B)) ratioT ratio ∧
        GrandDAGScan.MatchesLookup G lookup image pre ∧
        GrandDAGCounts.fields (b := m) (B := B) (R := R) n κ prob ratio = D ∧
        imageT.nodes ≤ 2 ^ (m + R) * (3 * m + 2) ∧
        preT.nodes ≤ 2 ^ (m + R + J) * (3 * m + 5) ∧
        probT.nodes ≤ 2 ^ R * (6 * B + 2) ∧
        ratioT.nodes ≤ 2 ^ (2 * m) * (6 * B + 2) :=
  @universal_source_table_synthesis

#print axioms matchesLookup_perm
#print axioms matches_synthTable
#print axioms synthTable_nodes_le
#print axioms synthTable_value
#print axioms synthTable_descriptorBitBound_le
#print axioms matchesLookup_synth
#print axioms fields_synthProb_synthRatio
#print axioms universal_source_table_synthesis

end QuantumAlgorithmResearch.CouplingCPCharacterization.Tests
