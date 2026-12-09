import QuantumAlgorithmResearch.DenseHistory.TaylorTreeRotation
import QuantumAlgorithmResearch.DenseHistory.TaylorLengthWeights
import QuantumAlgorithmResearch.DenseHistory.TaylorControlledNode
import QuantumAlgorithmResearch.DenseHistory.TaylorPrefixNode
import QuantumAlgorithmResearch.DenseHistory.TaylorPrefixMasses
import QuantumAlgorithmResearch.DenseHistory.TaylorTreeAddresses
import QuantumAlgorithmResearch.DenseHistory.TaylorFiniteInstructions
import QuantumAlgorithmResearch.DenseHistory.TaylorMassTreeWord
import QuantumAlgorithmResearch.DenseHistory.TaylorPrefixBasis
import QuantumAlgorithmResearch.DenseHistory.TaylorTreeLayers
import QuantumAlgorithmResearch.DenseHistory.TaylorCleanSupport
import QuantumAlgorithmResearch.DenseHistory.TaylorReferencePreparation
import QuantumAlgorithmResearch.DenseHistory.TaylorPreparationError
import Mathlib.Tactic.NormNum.NatSqrt
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.RiskEstimation.PolyRotation
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Actual finite probability-node production, with no square-root oracle.
These consumers do not claim an entire PREPARE tree or Taylor simulator. -/

set_option autoImplicit false

open Matrix
open QuantumAlgorithmResearch.DenseHistory.TaylorTreeRotation
open scoped Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearchTests.DenseHistoryTaylorPreparationRegression

example (A D b : ℕ) (hD : 0 < D) (hAD : A ≤ D) :
    realRotation (packet A D b).data ∈ Matrix.unitaryGroup Bool ℂ ∧
      ‖realRotation (packet A D b).data -
        planeRotation (Real.sqrt ((A : ℝ) / D)) (Real.sqrt (1-(A : ℝ)/D))‖ ≤
          4/(2 : ℝ)^b ∧
      (packet A D b).data.1.num.natAbs.size ≤ 2*b+3 ∧
      (packet A D b).data.1.den.size ≤ 2*b+3 ∧
      (packet A D b).data.2.num.natAbs.size ≤ 2*b+3 ∧
      (packet A D b).data.2.den.size ≤ 2*b+3 :=
  ⟨packet_unitary A D b, packet_rotation_error A D b hD hAD,
    packet_rational_width A D b hAD⟩

-- The packet really executes integer roots/division and emits finite data.
example : packet 1 3 8 = ⟨118728,168454,206090⟩ := by
  norm_num [packet, massRoot, RawRotation.mk.injEq]

example (D b : ℕ) (hD : 0 < D) : (packet 0 D b).data = (0,1) :=
  packet_zero_left D b hD

example (D b : ℕ) : (packet D D b).data = (1,0) := packet_all_left D b

-- An unused zero-mass node has a specified exact full unitary extension.
example (A b : ℕ) : realRotation (packet A 0 b).data = 1 := by
  rw [packet_zero_total]
  ext i j
  cases i <;> cases j <;> norm_num [realRotation]

section LengthWeights

open QuantumAlgorithmResearch.DenseHistory.TaylorLengthWeights

-- Input validity is the finite comparison 2*p <= q, not a supplied output law.
example (p q K : ℕ) (hq : 0 < q) (hp : 2*p ≤ q) :
    0 < (produce p q K).denominator ∧
      (produce p q K).weights.length = K+3 ∧
      (produce p q K).weights.sum = (produce p q K).denominator ∧
      (∀ l : Fin (K+1), ((produce p q K).weights.getD l.val 0 : ℚ) /
        (produce p q K).denominator = ((p:ℚ)/q)^l.val/(2*(l.val.factorial:ℚ))) ∧
      (((produce p q K).weights.getD (K+1) 0 : ℚ)/(produce p q K).denominator =
        (2-taylorSum ((p:ℚ)/q) K)/4 ∧
       ((produce p q K).weights.getD (K+2) 0 : ℚ)/(produce p q K).denominator =
        (2-taylorSum ((p:ℚ)/q) K)/4) := by
  have hhalf := (ratio_range p q hq hp).2
  exact ⟨denominator_pos p q K hq, produce_length p q K,
    produce_sum_eq_denominator p q K hq hhalf,
    fun l => produce_active_probability p q K l hq,
    produce_padding_probabilities p q K hq hhalf⟩

example : (produce 1 2 4).weights = [768,384,96,16,2,135,135] := by decide

example : (produce 1 2 4).denominator = 1536 := by decide

example (p q : ℕ) : (produce p q 0).denominator = 4 := by simp [produce, base]

end LengthWeights

section ControlledNode

open QuantumAlgorithmResearch.DenseHistory.TaylorControlledNode

-- The half-angle-controlled construction has an approximation at the zero
-- child endpoint, even though the original direct packet has an exact endpoint.
private theorem zero_child_half_packet : (halfPacket 0 1 0).data = (4/5,3/5) := by
  norm_num [halfPacket, packet, massRoot, RawRotation.data]

example : nodeRotation 0 1 0 = planeRotation (7/25) (24/25) := by
  change realRotation (halfPacket 0 1 0).data * realRotation (halfPacket 0 1 0).data = _
  simp only [zero_child_half_packet, realRotation_eq_plane]
  rw [plane_square]
  norm_num

-- The finite four-instruction data and the interpreted physical program coincide.
example {N : ℕ} (c t : Fin N) (hct : c ≠ t) (A D b : ℕ)
    (hD : 0 < D) (hAD : A ≤ D) :
    (controlledInstructions c t A D b).length = 4 ∧
      reflectionLegal ((controlledInstructions c t A D b).map interpretInstruction) ∧
      reflectionProgramMatrix ((controlledInstructions c t A D b).map interpretInstruction) ∈
        Matrix.unitaryGroup (Reg N) ℂ ∧
      ‖reflectionProgramMatrix ((controlledInstructions c t A D b).map interpretInstruction) -
        reflectionProgramMatrix (referenceControlledSteps c t A D)‖ ≤ 4/(2 : ℝ)^b :=
  controlledInstructions_correct c t hct A D b hD hAD

-- Two positive controls, a different target, and one paid AND work wire.
private theorem fixture_frame :
    subsetRotationFrameCorrected ([0,1] : List (Fin 4)) 2 [3] := by
  norm_num [subsetRotationFrameCorrected]

example (b : ℕ) :
    (subsetSteps ([0,1] : List (Fin 4)) [3] 2 1 3 b).length = 34 ∧
      ‖reflectionProgramMatrix (subsetSteps ([0,1] : List (Fin 4)) [3] 2 1 3 b) -
        reflectionProgramMatrix (referenceSubsetSteps ([0,1] : List (Fin 4)) [3] 2 1 3)‖ ≤
          4/(2 : ℝ)^b := by
  have hl := (subsetSteps_legal_cost ([0,1] : List (Fin 4)) [3] 2 fixture_frame
    (by decide) 1 3 b).2
  refine ⟨hl, ?_⟩
  exact subsetSteps_error ([0,1] : List (Fin 4)) [3] 2 fixture_frame (by decide)
    1 3 b (by norm_num) (by norm_num)

-- This bound concerns every physical state, including dirty work sectors;
-- the actual reference retains the same compute/uncompute word.
example {N : ℕ} (vs : List (PositiveNode N)) (b : ℕ) :
    reflectionProgramMatrix (nodeWord vs b) ∈ Matrix.unitaryGroup (Reg N) ℂ ∧
      ‖reflectionProgramMatrix (nodeWord vs b) - reflectionProgramMatrix (referenceNodeWord vs)‖ ≤
        4*(vs.length:ℝ)/(2:ℝ)^b ∧
      (nodeWord vs b).length =
        (vs.map (fun v => 30*(v.controls.length-1)+4)).sum :=
  ⟨nodeWord_unitary vs b, nodeWord_error vs b, nodeWord_length vs b⟩

end ControlledNode

section PrefixNode

open QuantumAlgorithmResearch.DenseHistory.TaylorPrefixNode

-- An actual false control emits its X mask and its inverse, both paid.
example (b : ℕ) :
    (prefixSteps ([0,1] : List (Fin 4)) (fun _ => false) [3] 2 1 3 b).length = 38 ∧
      ‖reflectionProgramMatrix
          (prefixSteps ([0,1] : List (Fin 4)) (fun _ => false) [3] 2 1 3 b) -
        reflectionProgramMatrix
          (referencePrefixSteps ([0,1] : List (Fin 4)) (fun _ => false) [3] 2 1 3)‖ ≤
          4/(2 : ℝ)^b := by
  have hf : subsetRotationFrameCorrected ([0,1] : List (Fin 4)) 2 [3] := by
    norm_num [subsetRotationFrameCorrected]
  constructor
  · simpa [falseCount, negativeWires] using
      (prefixSteps_legal_cost ([0,1] : List (Fin 4)) (fun _ => false) [3] 2 hf
        (by decide) 1 3 b).2
  · exact prefixSteps_error _ _ _ _ hf (by decide) 1 3 b (by norm_num) (by norm_num)

-- No clean ancillary register is required for the actual root instruction.
example (A D b : ℕ) (hD : 0 < D) (hAD : A ≤ D) :
    (rootInstructions (0 : Fin 1) A D b).length = 1 ∧
      reflectionProgramMatrix (rootSteps (0 : Fin 1) A D b) ∈
        Matrix.unitaryGroup (Reg 1) ℂ ∧
      ‖reflectionProgramMatrix (rootSteps (0 : Fin 1) A D b) -
        reflectionProgramMatrix (referenceRootSteps (0 : Fin 1) A D)‖ ≤ 4/(2 : ℝ)^b :=
  rootInstructions_correct _ A D b hD hAD

end PrefixNode

section PrefixMasses

open QuantumAlgorithmResearch.DenseHistory.TaylorPrefixMasses

-- The padded leaf at address three really has zero mass and is skipped.
example : produce [0,3,5] = [⟨0,0,3,8⟩, ⟨1,0,0,3⟩, ⟨1,1,5,5⟩] := by decide

example : produce [0,0,5] = [⟨0,0,0,5⟩, ⟨1,1,5,5⟩] := by decide

example (ws : List ℕ) (v : PrefixDescriptor) (hv : v ∈ produce ws) :
    v.depth < width ws ∧ v.label < 2 ^ v.depth ∧ 0 < v.totalMass ∧
      v.leftMass ≤ v.totalMass ∧
      v.leftMass = mass ws (width ws) (v.depth+1) (2*v.label) ∧
      v.totalMass = mass ws (width ws) v.depth v.label := produce_spec ws v hv

example (w : ℕ) : produce [w] = [] := produce_singleton w

end PrefixMasses

section TreeAddresses

open QuantumAlgorithmResearch.DenseHistory.TaylorTreeAddresses

-- An arbitrary-depth physical frame follows from actual addresses, not an oracle.
example (q d : ℕ) (hd : d < q) (hpos : 0 < d) :
    subsetRotationFrameCorrected (controls q d hd) (targetWire q d hd) (works q) ∧
      controls q d hd ≠ [] ∧ (controls q d hd).length = d ∧
      (works q).length = q-2 := positive_node_layout q d hd hpos

example : (controls 4 2 (by decide)).map Fin.val = [3,2] ∧
    (targetWire 4 2 (by decide)).val = 1 ∧ (works 4).map Fin.val = [4,5] := by decide

example : desiredPattern 4 2 1 (controlWire 4 2 (by decide) 0) = false ∧
    desiredPattern 4 2 1 (controlWire 4 2 (by decide) 1) = true := by decide

example (q : ℕ) (hq : q ≤ 2) : works q = [] := works_empty_of_small q hq

end TreeAddresses

section MassTreeWord

open QuantumAlgorithmResearch.DenseHistory.TaylorFiniteInstructions
open QuantumAlgorithmResearch.DenseHistory.TaylorMassTreeWord

-- Membership in the actual mass enumeration supplies every local domain/frame
-- obligation; no output-state, prescribed-angle or caller-prepared tree is assumed.
example (ws : List ℕ) (b : ℕ) :
    reflectionProgramMatrix ((produceInstructions ws b).map interpret) ∈
        Matrix.unitaryGroup
          (Reg (QuantumAlgorithmResearch.DenseHistory.TaylorTreeAddresses.physicalWidth
            (QuantumAlgorithmResearch.DenseHistory.TaylorPrefixMasses.width ws))) ℂ ∧
      ‖reflectionProgramMatrix ((produceInstructions ws b).map interpret) -
        reflectionProgramMatrix (referenceWord ws)‖ ≤
          4*((QuantumAlgorithmResearch.DenseHistory.TaylorPrefixMasses.produce ws).length:ℝ)/
            (2:ℝ)^b := ⟨produce_unitary ws b, produce_error ws b⟩

example (ws : List ℕ) (hne : 0 < ws.length) (b : ℕ) :
    (produceInstructions ws b).length ≤
      (32*QuantumAlgorithmResearch.DenseHistory.TaylorPrefixMasses.width ws+4)*
        (2*ws.length) := produce_length_le_twice ws hne b

-- q=0 takes the genuinely empty instruction word, with no fabricated Fin 0.
example (w b : ℕ) : produceInstructions [w] b = [] := produce_singleton w b

end MassTreeWord

section PrefixBasis

open QuantumAlgorithmResearch.DenseHistory.TaylorTreeAddresses
open QuantumAlgorithmResearch.DenseHistory.TaylorPrefixBasis
open QuantumAlgorithmResearch.DenseHistory.TaylorPrefixNode

example (q d k l : ℕ) (hd : d < q) (hk : k < 2^d) (hl : l < 2^d) :
    prefixMatches (controls q d hd) (desiredPattern q d k) (desiredPattern q d l) = true ↔
      l=k := prefixMatches_patterns q d k l hd hk hl

-- A true child updates one physical bit while preserving every spectator/work.
example (q d k : ℕ) (hd : d < q) :
    desiredPattern q (d+1) (2*k+1) =
      Function.update (desiredPattern q d k) (targetWire q d hd) true := by
  simpa only [Nat.bit_true_apply] using child_pattern q d k hd true

-- A node with prefix 01 fixes both children of the already split prefix 10.
example (bit : Bool) :
    Run 1 (reflectionCompile (referencePrefixSteps (controls 3 2 (by decide))
      (desiredPattern 3 2 1) (works 3) (targetWire 3 2 (by decide)) 1 3))
      (Qatlib.Foundations.PureStateMath.Ket (desiredPattern 3 3 (Nat.bit bit 2))) =
        Qatlib.Foundations.PureStateMath.Ket (desiredPattern 3 3 (Nat.bit bit 2)) :=
  reference_other_child 3 2 1 2 1 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) bit

end PrefixBasis

section TreeLayers

open QuantumAlgorithmResearch.DenseHistory.TaylorPrefixMasses
open QuantumAlgorithmResearch.DenseHistory.TaylorTreeLayers

-- Ordered list equality, including the source's stable positive-mass filter.
example (ws : List ℕ) (q : ℕ) :
    positiveDescriptors ws q = (List.range q).flatMap (depthRow ws q) :=
  positiveDescriptors_rows ws q

example (ws : List ℕ) (q : ℕ) : (positiveDescriptors ws q).Nodup :=
  positiveDescriptors_nodup ws q

-- Both scalar square-root identities are derived from actual child sums.
example (ws : List ℕ) (q d k : ℕ) (hd : d < q) (hM : 0 < ws.sum)
    (hD : 0 < mass ws q d k) :
    Real.sqrt ((mass ws q d k : ℝ)/(ws.sum:ℝ)) *
        Real.sqrt ((mass ws q (d+1) (2*k) : ℝ)/(mass ws q d k:ℝ)) =
      Real.sqrt ((mass ws q (d+1) (2*k) : ℝ)/(ws.sum:ℝ)) :=
  (mass_sqrt_split ws q d k hd hM hD).1

end TreeLayers

section CleanSupport

open QuantumAlgorithmResearch.DenseHistory.TaylorCleanSupport
open QuantumAlgorithmResearch.DenseHistory.TaylorMassTreeWord
open QuantumAlgorithmResearch.DenseHistory.TaylorFiniteInstructions
open QuantumAlgorithmResearch.DenseHistory.TaylorTreeAddresses
open QuantumAlgorithmResearch.DenseHistory.TaylorPrefixMasses

-- Arbitrary coherent clean-supported input, without a normalization or mass premise.
example (ws : List ℕ) (b : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (physicalWidth (width ws))))
    (hψ : CleanSupport (width ws) ψ) :
    CleanSupport (width ws)
      (Run 1 (reflectionCompile ((produceInstructions ws b).map interpret)) ψ) :=
  produce_preserves ws b ψ hψ

example (ws : List ℕ) (b : ℕ) :
    CleanSupport (width ws)
      (Run 1 (reflectionCompile ((produceInstructions ws b).map interpret))
        (Qatlib.Foundations.PureStateMath.Ket (fun _ => false))) := produce_zero_clean ws b

end CleanSupport

section Preparation

open QuantumAlgorithmResearch.DenseHistory.TaylorPreparationError
open QuantumAlgorithmResearch.DenseHistory.TaylorTreeAddresses
open QuantumAlgorithmResearch.DenseHistory.TaylorPrefixMasses
open QuantumAlgorithmResearch.DenseHistory.TaylorFiniteInstructions

-- Actual automatic finite instructions prepare the explicit padded target;
-- normalization and Euclidean error are conclusions, not supplied output laws.
example (ws : List ℕ) (k : ℕ) (hM : 0 < ws.sum) :
    ‖toEuclidean_fromVec (actualState ws (nodePrecision ws k))‖ = 1 ∧
      ‖toEuclidean_fromVec (targetState ws)‖ = 1 ∧
      ‖toEuclidean_fromVec
        (Run 1 (reflectionCompile ((automaticInstructions ws k).map interpret))
          (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) - targetState ws)‖ ≤ 1/(2:ℝ)^k :=
  ⟨actual_norm ws _, target_norm ws hM, automatic_error ws k hM⟩

-- Taylor validity checks derive the mass premise for this same prepared list.
example (p Q K k : ℕ) (hQ : 0 < Q) (hp : 2*p ≤ Q) :
    let ws := (QuantumAlgorithmResearch.DenseHistory.TaylorLengthWeights.produce p Q K).weights
    ‖toEuclidean_fromVec (targetState ws)‖ = 1 ∧
      ‖toEuclidean_fromVec
        (Run 1 (reflectionCompile ((automaticInstructions ws k).map interpret))
          (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) - targetState ws)‖ ≤ 1/(2:ℝ)^k :=
  ⟨target_norm _ (taylor_mass_pos p Q K hQ hp), taylor_preparation_error p Q K k hQ hp⟩

end Preparation

end QuantumAlgorithmResearchTests.DenseHistoryTaylorPreparationRegression
