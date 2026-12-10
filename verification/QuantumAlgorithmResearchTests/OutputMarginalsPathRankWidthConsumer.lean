import QuantumAlgorithmResearch.OutputMarginalsPathRankWidth.ExplicitCosts
import Lean.Util.CollectAxioms

/-! Separate strict consumer for the public contracts and small executable cases. -/

set_option autoImplicit false
set_option warningAsError true

open QuantumAlgorithmResearch.OutputMarginalsPathRankWidth
open scoped BigOperators ComplexConjugate

namespace OutputMarginalsPathRankWidthConsumer

/-- Consume the normalized edgeless result at arbitrary input, prefix, and row sizes. -/
theorem consumeWidthZero {m r : ℕ} (adj : Fin m → Fin m → Bool)
    (hloop : ∀ i, adj i i = false) (hwidth : ∀ i, cutRank adj {i} = 0)
    (a : Fin m → Fin 8) (obs : Fin r → SparseRow (Fin m))
    (unobs : List (SparseRow (Fin m))) (v : Fin r → ZMod 2)
    (q₀ κ : ℂ) (hq₀ : q₀ * conj q₀ = 1)
    (hnorm : prefixProbability
      (sparseMap (Fin.elim0 : Fin 0 → SparseRow (Fin m)))
      (sparseMap (unobs ++ List.ofFn obs).get) (quadraticPathPhase adj a q₀) κ 0 = 1) :
    embedQsqrt2 (widthZeroPrefixExact a obs unobs v) =
      prefixProbability (sparseMap obs) (sparseMap unobs.get) (quadraticPathPhase adj a q₀) κ v :=
  widthZeroPathMarginal adj hloop hwidth a obs unobs v q₀ κ hq₀ hnorm

/-- Consume the single-query decoder on arbitrary finite bipartite graphs. -/
theorem consumeWidthOneDecode {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R)) (p : Qsqrt2)
    (hp : embedQsqrt2 p = hardPrefixProbability E (Fintype.card L + Fintype.card R + 1)) :
    p.im = 0 ∧ decodeHardQuery (Fintype.card L + Fintype.card R) E.card p.re =
      (independentVertexSets E).card :=
  hardPrefixCoordinates_decodes E p hp

/-- Consume both the leaf bijection and the exact rank-one certificate for nonempty source graphs. -/
theorem consumeWidthOneTree {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R)) (hE : E.Nonempty) :
    let h := Fintype.card L + Fintype.card R + 1
    let t := hardForestTree E h
    t.leaves.toFinset = Finset.univ ∧ t.leaves.Nodup ∧
      (∀ c ∈ t.cuts, cutRank forestAdj c ≤ 1) ∧
      (∃ c ∈ t.cuts, cutRank forestAdj c = 1) := by
  dsimp only
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hardForestTree_certificate E (Fintype.card L + Fintype.card R + 1)
  exact ⟨h₁, h₂, h₃, h₄ hE (by omega)⟩

/-- The endpoint-one and center-one difference has weight one half. -/
example : path3Correlation (1, 1, 1) = (1 / 2 : ℂ) := by
  rw [path3Correlation_exact]
  norm_num [path3Weight]

/-- The forbidden difference has zero weight. -/
example : path3Correlation (0, 1, 0) = 0 := by
  rw [path3Correlation_exact]
  norm_num [path3Weight]

/-- An equality-connected pair contributes one extra product when unpinned. -/
example : widthZeroEvaluateFast [SparseRow.pair (0 : Fin 2) 1] (fun _ => (2 : ℚ)) = 5 := by
  decide +kernel

/-- Pinning either coordinate propagates through its equality component. -/
example : widthZeroEvaluateFast [SparseRow.pair (0 : Fin 2) 1, SparseRow.pin 1]
    (fun _ => (2 : ℚ)) = 1 := by
  decide +kernel

/-- For a single source edge, the exact shared probability is five sixteenths. -/
example : hardPrefixProbability ({(0, 0)} : Finset (Fin 1 × Fin 1)) 3 = (5 / 16 : ℂ) := by
  rw [hardPrefixProbability_correct]
  have h : reducedProbability ({(0, 0)} : Finset (Fin 1 × Fin 1)) 3 = 5 / 16 := by decide +kernel
  rw [h]
  norm_num

/-- Decoding the single-edge probability returns the three independent sets. -/
example : decodeHardQuery 2 1 (5 / 16) = 3 := by
  decide +kernel

/-- Decode the exact probability obtained from the gate-level Born sum. -/
theorem consumeGateQuery {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R)) (p : Qsqrt2)
    (hp :
      let h := Fintype.card L + Fintype.card R + 1
      let layout := groupLayout (@portOwner L R E h) portOwner_surjective
      embedQsqrt2 p =
        ∑ u : Bits (Σ i : L ⊕ R, Fin (groupTail (@portOwner L R E h) i)),
          gateAmplitude layout forestPhase 0 u * conj (gateAmplitude layout forestPhase 0 u)) :
    p.im = 0 ∧ decodeHardQuery (Fintype.card L + Fintype.card R) E.card p.re =
      (independentVertexSets E).card := by
  apply consumeWidthOneDecode E p
  exact hp.trans (hardPrefixProbability_fromGates E (Fintype.card L + Fintype.card R + 1))

#print axioms prefixProbability_fourier
#print axioms edgeless_of_singleton_cutRank_zero
#print axioms widthZeroEvaluateFast_correct
#print axioms widthZeroPrefixExact_correct
#print axioms widthZeroPathMarginal
#print axioms path3Correlation_exact
#print axioms chainRows_sparse
#print axioms chainTranspose_sparse
#print axioms chainRows_inverses
#print axioms chainTranspose_inverses
#print axioms hardForestTree_certificate
#print axioms hardPort_card
#print axioms hardPrefixProbability_correct
#print axioms hardPrefixProbability_decodes
#print axioms hardPrefixCoordinates_decodes
#print axioms independentAssignments_card
#print axioms hadamard_cz_hadamard
#print axioms seven_T_phase
#print axioms groupedTranspose_walsh
#print axioms gateAmplitude_shared
#print axioms hardPrefixProbability_fromGates
#print axioms consumeWidthZero
#print axioms consumeWidthOneDecode
#print axioms consumeWidthOneTree
#print axioms consumeGateQuery

/-- Consume the literal generated reduction from a Boolean adjacency table and its exact answer. -/
theorem consumeExplicitReduction {l r : ℕ} (adj : Fin (l * r) → Bool) (p : Qsqrt2) :
    let g : BipartiteTable l r := ⟨adj⟩
    embedQsqrt2 p =
      (∑ u : Bits (Σ v : Fin l ⊕ Fin r, Fin (g.tail v)),
        g.wordAmplitude 0 u * conj (g.wordAmplitude 0 u)) →
      p.im = 0 ∧
      g.decode p = (independentVertexSets g.edges).card ∧
      p.re.num.natAbs ≤ p.re.den ∧
      p.re.den ≤ 2 ^ g.scaleExponent ∧
      (p.re.num.toNat <<< g.scaleExponent) < 2 ^ (2 * g.scaleExponent + 1) ∧
      g.constructionBitBudget ≤ (60 * (g.inputBits + 1)^2 + 1) *
        (g.inputBits + 4 * (g.inputBits + 1)^2 + 1)^4 ∧
      g.decodeBitBudget ≤ (g.inputBits + 2) * (8 * (g.inputBits + 1)^2 + 2)^2 := by
  intro g hp
  obtain ⟨hz, _, ha, hd⟩ := g.answer_words p hp
  exact ⟨hz, g.decode_correct p hp, ha, hd, g.shiftedNumerator_bits p hp,
    g.constructionBitBudget_poly, g.decodeBitBudget_poly⟩

/-- Check that the same graph generates the prefix anchors and the physical rank-one tree. -/
theorem consumeExplicitTree {l r : ℕ} (adj : Fin (l * r) → Bool) :
    let g : BipartiteTable l r := ⟨adj⟩
    let t := g.physicalTree.mapPorts g.portOrder
    t.leaves.toFinset = Finset.univ ∧ t.leaves.Nodup ∧
      (∀ c ∈ t.cuts, cutRank forestAdj c ≤ 1) ∧
      (g.edges.Nonempty → ∃ c ∈ t.cuts, cutRank forestAdj c = 1) := by
  let g : BipartiteTable l r := ⟨adj⟩
  change (g.physicalTree.mapPorts g.portOrder).leaves.toFinset = _ ∧ _
  rw [g.physicalTree_correct]
  exact g.tree_certificate

/-- The one-edge constructor emits eleven wires and seventy-nine literal gates. -/
example : (BipartiteTable.mk (l := 1) (r := 1) (fun _ => true)).gateWord.length = 79 := by
  decide +kernel

/-- The source procedure sends the generated query and consumes one exact oracle response. -/
theorem consumeExplicitOracle {l r : ℕ} (g : BipartiteTable l r)
    (oracle : BipartiteTable.Query g.wires → Qsqrt2)
    (hp : g.edges.Nonempty → embedQsqrt2 (oracle g.query) =
      ∑ u : Bits (Σ v : Fin l ⊕ Fin r, Fin (g.tail v)),
        g.wordAmplitude 0 u * conj (g.wordAmplitude 0 u)) :
    g.runReduction oracle = (independentVertexSets g.edges).card :=
  g.runReduction_correct oracle hp

/-- The binary postprocessor reads both base-eight digits of ten, giving three. -/
example : (BipartiteTable.mk (l := 1) (r := 1) (fun _ => true)).decode ⟨5 / 16, 0⟩ = 3 := by
  decide +kernel

#print axioms BipartiteTable.layout_owner
#print axioms BipartiteTable.prefixRows
#print axioms BipartiteTable.wordAmplitude_correct
#print axioms BipartiteTable.wordProbability_eq
#print axioms BipartiteTable.runReduction_correct
#print axioms BipartiteTable.gateWord_length
#print axioms BipartiteTable.constructionBitBudget_poly
#print axioms BipartiteTable.answer_words
#print axioms BipartiteTable.shiftedNumerator_bits
#print axioms BipartiteTable.decodeBitBudget_poly
#print axioms consumeExplicitReduction
#print axioms consumeExplicitTree
#print axioms consumeExplicitOracle

end OutputMarginalsPathRankWidthConsumer

open Lean Elab Command in
run_cmd liftCoreM do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let proofRoot := `QuantumAlgorithmResearch.OutputMarginalsPathRankWidth
  let consumerRoot := `OutputMarginalsPathRankWidthConsumer
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    let source := (env.getModuleIdxFor? name).map fun i => env.header.modules[i.toNat]!.module
    unless source.any (proofRoot.isPrefixOf ·) || consumerRoot.isPrefixOf name do continue
    checked := checked + 1
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "Disallowed axiom {dependency} in {name}"
  if checked == 0 then throwError "No declarations audited"
  logInfo m!"AXIOM_AUDIT_OK declarations={checked}"
