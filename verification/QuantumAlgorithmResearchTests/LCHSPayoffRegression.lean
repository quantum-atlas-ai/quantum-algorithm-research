import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackPayoff
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Complete independent G92 types; actual initialization, unreduced multi-round
payoff, source padding, zero/one ratios and denominator/domain boundaries. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
namespace Qatlib.Tests.LCHSPayoff
open QuantumAlgorithmResearch.LCHSCommutatorScaling
attribute [local instance] payoffStacks_neZero

def G92 : Prop :=
  (∀ (ns ds ks : List Bool), 0 < binaryLSBValue ds → binaryLSBValue ns ≤ binaryLSBValue ds →
    let N := binaryLSBValue ns
    let D := binaryLSBValue ds
    let k := binaryLSBValue ks
    let z := integerDyadicBisection (N : ℤ) D k
    let z' := integerDyadicBisection ((D-N : ℕ) : ℤ) D k
    let w := integerDyadicPayoff (N : ℤ) D k
    let fuel := binaryPayoffBudget ns ds ks
    let input := binaryPayoffInput ns ds ks
    let run := bitStackRun binaryPayoffProgram fuel input
    run = binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat
      w.cosine.toNat w.sine.toNat w.den.toNat ∧
    run.tapes 0 = ns ∧ run.tapes 1 = ds ∧ run.tapes 2 = ks ∧
    run.tapes 3 = (D-N).bits ∧
    run.tapes 4 = bisectionScaleTape k ∧ run.tapes 5 = bisectionScaleTape k ∧
    (binaryLSBValue (run.tapes 26) : ℤ) = w.cosine ∧
    (binaryLSBValue (run.tapes 27) : ℤ) = w.sine ∧
    (binaryLSBValue (run.tapes 28) : ℤ) = w.den ∧
    0 < binaryLSBValue (run.tapes 28) ∧
    (run.tapes 26).length = w.cosine.toNat.size ∧
    (run.tapes 27).length = w.sine.toNat.size ∧
    (run.tapes 28).length = w.den.toNat.size ∧
    (∀ i : Fin 30, (10 ≤ i.val ∧ i.val < 26) ∨ i.val = 29 → run.tapes i = []) ∧
    binaryPayoffProgram run.pc = .halt ∧
    (∀ extra, bitStackRun binaryPayoffProgram (fuel+extra) input =
      binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat
        w.cosine.toNat w.sine.toNat w.den.toNat) ∧
    (∀ j, (bitStackRun binaryPayoffProgram j input).tapes 29 = []) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun binaryPayoffProgram j input) ≤
      ns.length+ds.length+ks.length+fuel)) ∧
  (∀ (N D k : ℕ), 0 < D → N ≤ D →
    let w := integerDyadicPayoff (N : ℤ) D k
    let run := bitStackRun binaryPayoffProgram (binaryPayoffBudget N.bits D.bits k.bits)
      (binaryPayoffInput N.bits D.bits k.bits)
    ((binaryLSBValue (run.tapes 26) : ℤ),(binaryLSBValue (run.tapes 27) : ℤ),
      (binaryLSBValue (run.tapes 28) : ℤ)) = (w.cosine,w.sine,w.den)) ∧
  (∀ (N D k : ℕ), 0 < D → N ≤ D →
    let run := bitStackRun binaryPayoffProgram (binaryPayoffBudget N.bits D.bits k.bits)
      (binaryPayoffInput N.bits D.bits k.bits)
    0 < binaryLSBValue (run.tapes 28) ∧
    ((binaryLSBValue (run.tapes 26) : ℚ)/(binaryLSBValue (run.tapes 28) : ℚ),
      (binaryLSBValue (run.tapes 27) : ℚ)/(binaryLSBValue (run.tapes 28) : ℚ)) =
      rationalPayoffCS ((N : ℚ)/(D : ℚ)) k)

example : G92 := by
  have h := binary_stack_payoff_execution
  dsimp (config := {proj := false}) only [G92,BinaryPayoffPackage,BinaryPayoffContract,
    PayoffAllNatConsumer,PayoffRationalConsumer] at h ⊢
  with_reducible exact h

/-- Neither complement, two bisection records nor payoff outputs are inputs. -/
example :
    let input := binaryPayoffInput [false,true] [false,false,true] [true,true]
    ∀ i : Fin 30, 3 ≤ i.val → input.tapes i = [] := by
  dsimp only
  intro i hi
  fin_cases i <;> first | rfl | (dsimp only at hi; omega)

private theorem instance_outputs (N D k : ℕ) (C S V : ℤ) (hD : 0 < D) (hND : N ≤ D)
    (hv : let w := integerDyadicPayoff (N : ℤ) D k
      (w.cosine,w.sine,w.den) = (C,S,V)) :
    let run := bitStackRun binaryPayoffProgram (binaryPayoffBudget N.bits D.bits k.bits)
      (binaryPayoffInput N.bits D.bits k.bits)
    ((binaryLSBValue (run.tapes 26) : ℤ),(binaryLSBValue (run.tapes 27) : ℤ),
      (binaryLSBValue (run.tapes 28) : ℤ)) = (C,S,V) := by
  have h := payoff_machine_outputs N D k hD hND
  with_reducible exact h.trans hv

private theorem instance_ratios (N D k : ℕ) (C S V : ℤ) (hD : 0 < D) (hND : N ≤ D)
    (hv : let w := integerDyadicPayoff (N : ℤ) D k
      (w.cosine,w.sine,w.den) = (C,S,V)) :
    let run := bitStackRun binaryPayoffProgram (binaryPayoffBudget N.bits D.bits k.bits)
      (binaryPayoffInput N.bits D.bits k.bits)
    ((binaryLSBValue (run.tapes 26) : ℚ)/(binaryLSBValue (run.tapes 28) : ℚ),
      (binaryLSBValue (run.tapes 27) : ℚ)/(binaryLSBValue (run.tapes 28) : ℚ)) =
        ((C : ℚ)/(V : ℚ),(S : ℚ)/(V : ℚ)) := by
  have h := instance_outputs N D k C S V hD hND hv
  generalize hr : bitStackRun binaryPayoffProgram (binaryPayoffBudget N.bits D.bits k.bits)
    (binaryPayoffInput N.bits D.bits k.bits) = actual at h ⊢
  have hc := congrArg (fun t : ℤ × ℤ × ℤ => t.1) h
  have hs := congrArg (fun t : ℤ × ℤ × ℤ => t.2.1) h
  have hd := congrArg (fun t : ℤ × ℤ × ℤ => t.2.2) h
  dsimp only at hc hs hd
  have hcQ : (binaryLSBValue (actual.tapes 26) : ℚ) = (C : ℚ) := by exact_mod_cast hc
  have hsQ : (binaryLSBValue (actual.tapes 27) : ℚ) = (S : ℚ) := by exact_mod_cast hs
  have hdQ : (binaryLSBValue (actual.tapes 28) : ℚ) = (V : ℚ) := by exact_mod_cast hd
  with_reducible exact (Prod.ext (congrArg₂ (fun a b : ℚ => a/b) hcQ hdQ)
    (congrArg₂ (fun a b : ℚ => a/b) hsQ hdQ))

private theorem sources_scale (ns ds ks ss : List Bool) (hD : 0 < binaryLSBValue ds)
    (hND : binaryLSBValue ns ≤ binaryLSBValue ds)
    (hv : bisectionScaleTape (binaryLSBValue ks) = ss) :
    let run := bitStackRun binaryPayoffProgram (binaryPayoffBudget ns ds ks)
      (binaryPayoffInput ns ds ks)
    run.tapes 0 = ns ∧ run.tapes 1 = ds ∧ run.tapes 2 = ks ∧
    run.tapes 4 = ss ∧ run.tapes 5 = ss := by
  have h := binary_payoff_execution ns ds ks hD hND
  with_reducible exact ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.1.trans hv,h.2.2.2.2.2.2.1.trans hv⟩

/-- Actual unreduced 2/4, k=3 produces both bisections and all three integers. -/
example :
    let run := bitStackRun binaryPayoffProgram
      (binaryPayoffBudget (2 : ℕ).bits (4 : ℕ).bits (3 : ℕ).bits)
      (binaryPayoffInput (2 : ℕ).bits (4 : ℕ).bits (3 : ℕ).bits)
    ((binaryLSBValue (run.tapes 26) : ℤ),(binaryLSBValue (run.tapes 27) : ℤ),
      (binaryLSBValue (run.tapes 28) : ℤ)) = (144,130,194) := by
  with_reducible exact instance_outputs 2 4 3 144 130 194 (by decide) (by decide) (by decide)

/-- At q=0 the complement bisection and tail arithmetic still execute. -/
example :
    let run := bitStackRun binaryPayoffProgram
      (binaryPayoffBudget (0 : ℕ).bits (1 : ℕ).bits (4 : ℕ).bits)
      (binaryPayoffInput (0 : ℕ).bits (1 : ℕ).bits (4 : ℕ).bits)
    ((binaryLSBValue (run.tapes 26) : ℤ),(binaryLSBValue (run.tapes 27) : ℤ),
      (binaryLSBValue (run.tapes 28) : ℤ)) = (961,0,961) := by
  with_reducible exact instance_outputs 0 1 4 961 0 961 (by decide) (by decide) (by decide)

/-- At q=1 an actually produced zero complement feeds the second bisection. -/
example :
    let run := bitStackRun binaryPayoffProgram
      (binaryPayoffBudget (1 : ℕ).bits (1 : ℕ).bits (4 : ℕ).bits)
      (binaryPayoffInput (1 : ℕ).bits (1 : ℕ).bits (4 : ℕ).bits)
    ((binaryLSBValue (run.tapes 26) : ℤ),(binaryLSBValue (run.tapes 27) : ℤ),
      (binaryLSBValue (run.tapes 28) : ℤ)) = (31,480,481) := by
  with_reducible exact instance_outputs 1 1 4 31 480 481 (by decide) (by decide) (by decide)

/-- Zero rounds produce the constants through the actual arithmetic. -/
example :
    let run := bitStackRun binaryPayoffProgram
      (binaryPayoffBudget (0 : ℕ).bits (1 : ℕ).bits (0 : ℕ).bits)
      (binaryPayoffInput (0 : ℕ).bits (1 : ℕ).bits (0 : ℕ).bits)
    ((binaryLSBValue (run.tapes 26) : ℤ),(binaryLSBValue (run.tapes 27) : ℤ),
      (binaryLSBValue (run.tapes 28) : ℤ)) = (1,0,1) := by
  with_reducible exact instance_outputs 0 1 0 1 0 1 (by decide) (by decide) (by decide)

/-- Rational data are read from that same unreduced three-round run. -/
example :
    let run := bitStackRun binaryPayoffProgram
      (binaryPayoffBudget (2 : ℕ).bits (4 : ℕ).bits (3 : ℕ).bits)
      (binaryPayoffInput (2 : ℕ).bits (4 : ℕ).bits (3 : ℕ).bits)
    ((binaryLSBValue (run.tapes 26) : ℚ)/(binaryLSBValue (run.tapes 28) : ℚ),
      (binaryLSBValue (run.tapes 27) : ℚ)/(binaryLSBValue (run.tapes 28) : ℚ)) =
        (((144 : ℤ) : ℚ)/((194 : ℤ) : ℚ),((130 : ℤ) : ℚ)/((194 : ℤ) : ℚ)) := by
  with_reducible exact instance_ratios 2 4 3 144 130 194 (by decide) (by decide) (by decide)

/-- Literal padding survives; both scales are generated at k=0. -/
example :
    let run := bitStackRun binaryPayoffProgram
      (binaryPayoffBudget [false,false] [true,false] [false,false])
      (binaryPayoffInput [false,false] [true,false] [false,false])
    run.tapes 0 = [false,false] ∧ run.tapes 1 = [true,false] ∧ run.tapes 2 = [false,false] ∧
    run.tapes 4 = [true] ∧ run.tapes 5 = [true] := by
  with_reducible exact sources_scale [false,false] [true,false] [false,false] [true] (by decide) (by decide) rfl

/-- Zero raw denominators and out-of-probability inputs fail the actual guards. -/
example : ¬ 0 < binaryLSBValue [false,false] := by decide
example : ¬ binaryLSBValue [true,true] ≤ binaryLSBValue [false,true] := by decide

end Qatlib.Tests.LCHSPayoff
