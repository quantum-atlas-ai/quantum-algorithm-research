import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackZeroTailPayoff
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Complete independent G93 types and actual padded-zero, positive low-bit
restoration, zero-round, integer/rational and original-source consumers. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
namespace Qatlib.Tests.LCHSZeroTailPayoff
open QuantumAlgorithmResearch.LCHSCommutatorScaling
attribute [local instance] zeroTailPayoffStacks_neZero

def G93 : Prop :=
  (∀ (ns ds ks : List Bool), binaryLSBValue ns ≤ binaryLSBValue ds →
    let N := binaryLSBValue ns
    let D := zeroTailPayoffDen (binaryLSBValue ds)
    let k := binaryLSBValue ks
    let z := integerDyadicBisection (N : ℤ) D k
    let z' := integerDyadicBisection ((D-N : ℕ) : ℤ) D k
    let w := integerDyadicPayoff (N : ℤ) D k
    let fuel := binaryZeroTailPayoffBudget ns ds ks
    let input := binaryZeroTailPayoffInput ns ds ks
    let run := bitStackRun binaryZeroTailPayoffProgram fuel input
    run = binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat
      w.cosine.toNat w.sine.toNat w.den.toNat ∧
    run.tapes 0 = ns ∧ run.tapes 30 = ds ∧ run.tapes 2 = ks ∧
    run.tapes 1 = D.bits ∧ binaryLSBValue (run.tapes 1) = D ∧
    0 < binaryLSBValue (run.tapes 1) ∧ (run.tapes 1).length ≤ ds.length+1 ∧
    (binaryLSBValue (run.tapes 26) : ℤ) = w.cosine ∧
    (binaryLSBValue (run.tapes 27) : ℤ) = w.sine ∧
    (binaryLSBValue (run.tapes 28) : ℤ) = w.den ∧
    0 < binaryLSBValue (run.tapes 28) ∧
    (run.tapes 26).length = w.cosine.toNat.size ∧
    (run.tapes 27).length = w.sine.toNat.size ∧
    (run.tapes 28).length = w.den.toNat.size ∧
    (∀ i : Fin 32, (10 ≤ i.val ∧ i.val < 26) ∨ i.val = 29 ∨ i.val = 31 → run.tapes i = []) ∧
    binaryZeroTailPayoffProgram run.pc = .halt ∧
    (∀ extra, bitStackRun binaryZeroTailPayoffProgram (fuel+extra) input =
      binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat
        w.cosine.toNat w.sine.toNat w.den.toNat) ∧
    (∀ j, (bitStackRun binaryZeroTailPayoffProgram j input).tapes 31 = []) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun binaryZeroTailPayoffProgram j input) ≤
      ns.length+ds.length+ks.length+fuel)) ∧
  (∀ (N D k : ℕ), N ≤ D →
    let w := integerDyadicPayoff (N : ℤ) (zeroTailPayoffDen D) k
    let run := bitStackRun binaryZeroTailPayoffProgram (binaryZeroTailPayoffBudget N.bits D.bits k.bits)
      (binaryZeroTailPayoffInput N.bits D.bits k.bits)
    ((binaryLSBValue (run.tapes 26) : ℤ),(binaryLSBValue (run.tapes 27) : ℤ),
      (binaryLSBValue (run.tapes 28) : ℤ)) = (w.cosine,w.sine,w.den)) ∧
  (∀ (N D k : ℕ), N ≤ D →
    let run := bitStackRun binaryZeroTailPayoffProgram (binaryZeroTailPayoffBudget N.bits D.bits k.bits)
      (binaryZeroTailPayoffInput N.bits D.bits k.bits)
    0 < binaryLSBValue (run.tapes 28) ∧
    ((binaryLSBValue (run.tapes 26) : ℚ)/(binaryLSBValue (run.tapes 28) : ℚ),
      (binaryLSBValue (run.tapes 27) : ℚ)/(binaryLSBValue (run.tapes 28) : ℚ)) =
      rationalPayoffCS ((N : ℚ)/(D : ℚ)) k)

example : G93 := by
  have h := binary_stack_zero_tail_payoff_execution
  dsimp (config := {proj := false}) only [G93,BinaryZeroTailPayoffPackage,
    BinaryZeroTailPayoffContract,ZeroTailPayoffAllNatConsumer,ZeroTailPayoffRationalConsumer] at h ⊢
  with_reducible exact h

/-- Effective denominator, clock, records and coefficients all start empty. -/
example :
    let input := binaryZeroTailPayoffInput [true] [false,true,false] [true]
    ∀ i : Fin 32, i ≠ 0 → i ≠ 2 → i ≠ 30 → input.tapes i = [] := by
  dsimp only
  intro i h0 h2 h30
  fin_cases i
  all_goals first
    | exact False.elim (h0 rfl)
    | exact False.elim (h2 rfl)
    | exact False.elim (h30 rfl)
    | rfl

private theorem instance_outputs (N D k : ℕ) (C S V : ℤ) (hND : N ≤ D)
    (hv : let w := integerDyadicPayoff (N : ℤ) (zeroTailPayoffDen D) k
      (w.cosine,w.sine,w.den) = (C,S,V)) :
    let run := bitStackRun binaryZeroTailPayoffProgram
      (binaryZeroTailPayoffBudget N.bits D.bits k.bits) (binaryZeroTailPayoffInput N.bits D.bits k.bits)
    ((binaryLSBValue (run.tapes 26) : ℤ),(binaryLSBValue (run.tapes 27) : ℤ),
      (binaryLSBValue (run.tapes 28) : ℤ)) = (C,S,V) := by
  have h := zero_tail_payoff_machine_outputs N D k hND
  with_reducible exact h.trans hv

private theorem instance_ratios (N D k : ℕ) (C S V : ℤ) (hND : N ≤ D)
    (hv : let w := integerDyadicPayoff (N : ℤ) (zeroTailPayoffDen D) k
      (w.cosine,w.sine,w.den) = (C,S,V)) (expected : ℚ × ℚ)
    (hRat : ((C : ℚ)/(V : ℚ),(S : ℚ)/(V : ℚ)) = expected) :
    let run := bitStackRun binaryZeroTailPayoffProgram
      (binaryZeroTailPayoffBudget N.bits D.bits k.bits) (binaryZeroTailPayoffInput N.bits D.bits k.bits)
    ((binaryLSBValue (run.tapes 26) : ℚ)/(binaryLSBValue (run.tapes 28) : ℚ),
      (binaryLSBValue (run.tapes 27) : ℚ)/(binaryLSBValue (run.tapes 28) : ℚ)) = expected := by
  have h := instance_outputs N D k C S V hND hv
  generalize hr : bitStackRun binaryZeroTailPayoffProgram
    (binaryZeroTailPayoffBudget N.bits D.bits k.bits)
    (binaryZeroTailPayoffInput N.bits D.bits k.bits) = actual at h ⊢
  have hc := congrArg (fun t : ℤ × ℤ × ℤ => t.1) h
  have hs := congrArg (fun t : ℤ × ℤ × ℤ => t.2.1) h
  have hd := congrArg (fun t : ℤ × ℤ × ℤ => t.2.2) h
  dsimp only at hc hs hd
  have hcQ : (binaryLSBValue (actual.tapes 26) : ℚ) = (C : ℚ) := by exact_mod_cast hc
  have hsQ : (binaryLSBValue (actual.tapes 27) : ℚ) = (S : ℚ) := by exact_mod_cast hs
  have hdQ : (binaryLSBValue (actual.tapes 28) : ℚ) = (V : ℚ) := by exact_mod_cast hd
  have hp : ((binaryLSBValue (actual.tapes 26) : ℚ)/(binaryLSBValue (actual.tapes 28) : ℚ),
      (binaryLSBValue (actual.tapes 27) : ℚ)/(binaryLSBValue (actual.tapes 28) : ℚ)) =
      ((C : ℚ)/(V : ℚ),(S : ℚ)/(V : ℚ)) := by
    with_reducible exact (Prod.ext (congrArg₂ (fun a b : ℚ => a/b) hcQ hdQ)
      (congrArg₂ (fun a b : ℚ => a/b) hsQ hdQ))
  with_reducible exact hp.trans hRat

private theorem sources_den (ns ds ks denTape : List Bool)
    (hND : binaryLSBValue ns ≤ binaryLSBValue ds)
    (hv : (zeroTailPayoffDen (binaryLSBValue ds)).bits = denTape) :
    let run := bitStackRun binaryZeroTailPayoffProgram (binaryZeroTailPayoffBudget ns ds ks)
      (binaryZeroTailPayoffInput ns ds ks)
    run.tapes 0 = ns ∧ run.tapes 30 = ds ∧ run.tapes 2 = ks ∧
    run.tapes 1 = denTape ∧ 0 < binaryLSBValue (run.tapes 1) := by
  have h := binary_zero_tail_payoff_execution ns ds ks hND
  with_reducible exact ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1.trans hv,h.2.2.2.2.2.2.1⟩

/-- Original D0 runs real masking and both complete bisections. -/
example :
    let run := bitStackRun binaryZeroTailPayoffProgram
      (binaryZeroTailPayoffBudget (0 : ℕ).bits (0 : ℕ).bits (3 : ℕ).bits)
      (binaryZeroTailPayoffInput (0 : ℕ).bits (0 : ℕ).bits (3 : ℕ).bits)
    ((binaryLSBValue (run.tapes 26) : ℤ),(binaryLSBValue (run.tapes 27) : ℤ),
      (binaryLSBValue (run.tapes 28) : ℤ)) = (225,0,225) := by
  with_reducible exact instance_outputs 0 0 3 225 0 225 (by decide) (by decide)

/-- A positive even denominator is restored after its zero low-bit pop. -/
example :
    let run := bitStackRun binaryZeroTailPayoffProgram
      (binaryZeroTailPayoffBudget (1 : ℕ).bits (2 : ℕ).bits (1 : ℕ).bits)
      (binaryZeroTailPayoffInput (1 : ℕ).bits (2 : ℕ).bits (1 : ℕ).bits)
    ((binaryLSBValue (run.tapes 26) : ℤ),(binaryLSBValue (run.tapes 27) : ℤ),
      (binaryLSBValue (run.tapes 28) : ℤ)) = (8,6,10) := by
  with_reducible exact instance_outputs 1 2 1 8 6 10 (by decide) (by decide)

/-- A positive odd denominator is restored after its one low-bit pop. -/
example :
    let run := bitStackRun binaryZeroTailPayoffProgram
      (binaryZeroTailPayoffBudget (1 : ℕ).bits (1 : ℕ).bits (1 : ℕ).bits)
      (binaryZeroTailPayoffInput (1 : ℕ).bits (1 : ℕ).bits (1 : ℕ).bits)
    ((binaryLSBValue (run.tapes 26) : ℤ),(binaryLSBValue (run.tapes 27) : ℤ),
      (binaryLSBValue (run.tapes 28) : ℤ)) = (3,4,5) := by
  with_reducible exact instance_outputs 1 1 1 3 4 5 (by decide) (by decide)

/-- Original D0 and zero rounds still produce the complete arithmetic constants. -/
example :
    let run := bitStackRun binaryZeroTailPayoffProgram
      (binaryZeroTailPayoffBudget (0 : ℕ).bits (0 : ℕ).bits (0 : ℕ).bits)
      (binaryZeroTailPayoffInput (0 : ℕ).bits (0 : ℕ).bits (0 : ℕ).bits)
    ((binaryLSBValue (run.tapes 26) : ℤ),(binaryLSBValue (run.tapes 27) : ℤ),
      (binaryLSBValue (run.tapes 28) : ℤ)) = (1,0,1) := by
  with_reducible exact instance_outputs 0 0 0 1 0 1 (by decide) (by decide)

/-- Unreduced positive data retain the same actual three-round payoff. -/
example :
    let run := bitStackRun binaryZeroTailPayoffProgram
      (binaryZeroTailPayoffBudget (2 : ℕ).bits (4 : ℕ).bits (3 : ℕ).bits)
      (binaryZeroTailPayoffInput (2 : ℕ).bits (4 : ℕ).bits (3 : ℕ).bits)
    ((binaryLSBValue (run.tapes 26) : ℤ),(binaryLSBValue (run.tapes 27) : ℤ),
      (binaryLSBValue (run.tapes 28) : ℤ)) = (144,130,194) := by
  with_reducible exact instance_outputs 2 4 3 144 130 194 (by decide) (by decide)

example :
    let run := bitStackRun binaryZeroTailPayoffProgram
      (binaryZeroTailPayoffBudget (0 : ℕ).bits (0 : ℕ).bits (3 : ℕ).bits)
      (binaryZeroTailPayoffInput (0 : ℕ).bits (0 : ℕ).bits (3 : ℕ).bits)
    ((binaryLSBValue (run.tapes 26) : ℚ)/(binaryLSBValue (run.tapes 28) : ℚ),
      (binaryLSBValue (run.tapes 27) : ℚ)/(binaryLSBValue (run.tapes 28) : ℚ)) = (1,0) := by
  with_reducible exact instance_ratios 0 0 3 225 0 225 (by decide) (by decide) (1,0) (by norm_num)

example :
    let run := bitStackRun binaryZeroTailPayoffProgram
      (binaryZeroTailPayoffBudget (1 : ℕ).bits (2 : ℕ).bits (1 : ℕ).bits)
      (binaryZeroTailPayoffInput (1 : ℕ).bits (2 : ℕ).bits (1 : ℕ).bits)
    ((binaryLSBValue (run.tapes 26) : ℚ)/(binaryLSBValue (run.tapes 28) : ℚ),
      (binaryLSBValue (run.tapes 27) : ℚ)/(binaryLSBValue (run.tapes 28) : ℚ)) = (4/5,3/5) := by
  with_reducible exact instance_ratios 1 2 1 8 6 10 (by decide) (by decide) (4/5,3/5) (by norm_num)

example :
    let run := bitStackRun binaryZeroTailPayoffProgram
      (binaryZeroTailPayoffBudget [false,false] [false,false,false] [true,true,false]) (binaryZeroTailPayoffInput [false,false] [false,false,false] [true,true,false])
    run.tapes 0 = [false,false] ∧ run.tapes 30 = [false,false,false] ∧ run.tapes 2 = [true,true,false] ∧
    run.tapes 1 = [true] ∧ 0 < binaryLSBValue (run.tapes 1) := by
  with_reducible exact sources_den [false,false] [false,false,false] [true,true,false] [true] (by decide) (by decide)

example :
    let run := bitStackRun binaryZeroTailPayoffProgram
      (binaryZeroTailPayoffBudget [true] [false,true,false] [true]) (binaryZeroTailPayoffInput [true] [false,true,false] [true])
    run.tapes 0 = [true] ∧ run.tapes 30 = [false,true,false] ∧ run.tapes 2 = [true] ∧
    run.tapes 1 = [false,true] ∧ 0 < binaryLSBValue (run.tapes 1) := by
  with_reducible exact sources_den [true] [false,true,false] [true] [false,true] (by decide) (by decide)

example :
    let run := bitStackRun binaryZeroTailPayoffProgram
      (binaryZeroTailPayoffBudget [true] [true,false] [true]) (binaryZeroTailPayoffInput [true] [true,false] [true])
    run.tapes 0 = [true] ∧ run.tapes 30 = [true,false] ∧ run.tapes 2 = [true] ∧
    run.tapes 1 = [true] ∧ 0 < binaryLSBValue (run.tapes 1) := by
  with_reducible exact sources_den [true] [true,false] [true] [true] (by decide) (by decide)

/-- A raw padded zero is nonempty: testing it before normalization is unsound. -/
example : ([false,false] : List Bool) ≠ [] ∧ binaryLSBValue [false,false] = 0 := by decide
/-- The retained original weight guard excludes a positive numerator over D0. -/
example : ¬ binaryLSBValue [true] ≤ binaryLSBValue [false,false] := by decide

end Qatlib.Tests.LCHSZeroTailPayoff
