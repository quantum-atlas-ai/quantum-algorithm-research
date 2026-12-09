module

/-!

# Exact finite-population block test for standard bit oracles

This module records the first checked fragment of the fixed-weight standard
bit-oracle problem in arXiv:2610.06803v1, §9 item 3.  A population is the
bit set `Fin`-indexed mask of length 5 or 4.  A block is an explicit set of
coordinates, read by ordinary bit queries.  The legal promise is a pair of
distinct integer weights.

The zero-error test is an upper bound for one separated promise
(`N = 5`, weights `1` and `4`, one block of `3` coordinates).  The central
counts, the shared-block pair of weights `2` and `3`, and the transcript
counterexample are exact finite checks.  None of them is an adaptive
fixed-weight query lower bound, and none instantiates Corollary 2.  That
corollary concerns controlled access to a pair of `Y`-rotations whose
operator distance is `Θ(ε/√p)`.  The phase-sign calculation below shows that
two standard phase oracles differing at a single coordinate have multiplier
gap `2` even when their weights differ by one.
-/

set_option autoImplicit false

@[expose] public section

namespace QuantumAlgorithmResearch.HybridQueryCounting

/-- The `i`-th bit of a standard bit oracle encoded as a mask. -/
def bitAt (mask i : Nat) : Bool :=
  Nat.testBit mask i

/-- Hamming weight of the first five bits. -/
def popcount5 (mask : Nat) : Nat :=
  [0, 1, 2, 3, 4].foldl (fun s i => s + if bitAt mask i then 1 else 0) 0

/-- Integer floor `⌊n · num / den⌋`, used only to compare promise endpoints. -/
def floorScaled (n num den : Nat) : Nat :=
  (n * num) / den

/-- A legal fixed-weight promise: two distinct weights and one nonempty block
that fits inside the population. -/
structure LegalWeightPromise where
  n : Nat
  k0 : Nat
  k1 : Nat
  q : Nat
  n_pos : 0 < n
  k0_le : k0 ≤ n
  k1_le : k1 ≤ n
  distinct : k0 < k1
  q_pos : 0 < q
  q_le : q ≤ n

/-- Separated promise used by the zero-error block test. -/
def separatedPromise : LegalWeightPromise where
  n := 5
  k0 := 1
  k1 := 4
  q := 3
  n_pos := by decide
  k0_le := by decide
  k1_le := by decide
  distinct := by decide
  q_pos := by decide
  q_le := by decide

/-- Cross-multiplication certificate that `1/2 + 1/7 = 9/14`. -/
theorem one_half_plus_one_seventh :
    1 * 7 + 1 * 2 = 9 ∧ 2 * 7 = 14 := by
  decide

/-- On a population of three bits, the real endpoints `1/2` and `1/2 + 1/7`
floor to the same integer weight, so they do not form a legal promise. -/
theorem collapsed_half_promise :
    floorScaled 3 1 2 = 1 ∧
      floorScaled 3 9 14 = 1 ∧
      ¬ floorScaled 3 1 2 < floorScaled 3 9 14 := by
  decide

/-- Phase multiplier of a standard phase oracle on one basis vector. -/
def phaseSign (b : Bool) : Int :=
  if b then -1 else 1

/-- Weights `2` and `3` on four bits differ at one coordinate, and the phase
multipliers there differ by `2`.  This is the distance obstruction to copying
a small-rotation lower bound; it is not itself a query lower bound. -/
theorem phase_coordinate_gap_two :
    popcount5 3 = 2 ∧
      popcount5 7 = 3 ∧
      bitAt 3 2 = false ∧
      bitAt 7 2 = true ∧
      (phaseSign (bitAt 3 2) - phaseSign (bitAt 7 2)).natAbs = 2 := by
  decide

/-- Every increasing 3-subset of a 5-element population. -/
def allTriples : List (Nat × Nat × Nat) :=
  [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4),
   (0, 3, 4), (1, 2, 3), (1, 2, 4), (1, 3, 4), (2, 3, 4)]

/-- Number of marked bits of `mask` on one triple. -/
def hit3 (mask a b c : Nat) : Nat :=
  (if bitAt mask a then 1 else 0) +
    (if bitAt mask b then 1 else 0) +
    (if bitAt mask c then 1 else 0)

/-- The block test outputs the high weight exactly when the block has at
least two marked bits. -/
def guessesHigh (hits : Nat) : Bool :=
  decide (2 ≤ hits)

/-- The listed triples are exactly the strictly increasing 3-subsets. -/
theorem triples_cover_increasing :
    allTriples.length = 10 ∧
      (List.range 5).all (fun a =>
        (List.range 5).all (fun b =>
          (List.range 5).all (fun c =>
            !(a.blt b && b.blt c) ||
              allTriples.any fun t => t.1 == a && t.2.1 == b && t.2.2 == c))) := by
  decide

/-- There are five weight-1 masks and five weight-4 masks on five bits. -/
theorem weight_class_counts :
    ((List.range 32).filter (fun m => popcount5 m == 1)).length = 5 ∧
      ((List.range 32).filter (fun m => popcount5 m == 4)).length = 5 := by
  decide

/-- Exact zero-error test for the legal promise of weights `1` and `4`.
Every 3-subset of a weight-1 oracle scores at most 1, and every 3-subset of
a weight-4 oracle scores at least 2.  The block uses 3 queries on 5 bits. -/
theorem finite_population_block_test :
    separatedPromise.n = 5 ∧
      separatedPromise.k0 = 1 ∧
      separatedPromise.k1 = 4 ∧
      separatedPromise.q = 3 ∧
      separatedPromise.q < separatedPromise.n ∧
      ((List.range 32).filter (fun m => popcount5 m == 1)).all (fun m =>
        allTriples.all fun t =>
          guessesHigh (hit3 m t.1 t.2.1 t.2.2) == false) ∧
      ((List.range 32).filter (fun m => popcount5 m == 4)).all (fun m =>
        allTriples.all fun t =>
          guessesHigh (hit3 m t.1 t.2.1 t.2.2) == true) := by
  decide

/-- Every unordered pair from a 4-element population. -/
def pairs4 : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- Number of marked bits of `mask` on one pair. -/
def hit2 (mask a b : Nat) : Nat :=
  (if bitAt mask a then 1 else 0) + (if bitAt mask b then 1 else 0)

/-- How many of the six pairs realize hit count `t`. -/
def countHit (mask t : Nat) : Nat :=
  (pairs4.filter (fun p => hit2 mask p.1 p.2 == t)).length

/-- Exact block law for the weight-1 oracle with only coordinate 0 marked. -/
theorem weight1_block_law :
    popcount5 1 = 1 ∧ countHit 1 0 = 3 ∧ countHit 1 1 = 3 ∧ countHit 1 2 = 0 := by
  decide

/-- Exact block law for the weight-2 oracle with coordinates 0 and 1 marked. -/
theorem weight2_block_law :
    popcount5 3 = 2 ∧ countHit 3 0 = 1 ∧ countHit 3 1 = 4 ∧ countHit 3 2 = 1 := by
  decide

/-- Threshold that guesses the lighter weight only on hit count 0.
On the weight-1 oracle it is wrong on 3 of 6 pairs; on the weight-2 oracle
it is wrong on 1 of 6 pairs. -/
theorem central_threshold_error_counts :
    pairs4.length = 6 ∧
      (pairs4.filter (fun p => hit2 1 p.1 p.2 != 0)).length = 3 ∧
      (pairs4.filter (fun p => hit2 3 p.1 p.2 == 0)).length = 1 := by
  decide

/-- The weight-2 mask `3` and the weight-3 mask `7` give identical answers on
coordinates `{0, 1}`.  A single nonadaptive 2-query block with this support
therefore cannot be a zero-error test for every adjacent-weight pair. -/
theorem adjacent_weights_share_block_answers :
    popcount5 3 = 2 ∧
      popcount5 7 = 3 ∧
      bitAt 3 0 = bitAt 7 0 ∧
      bitAt 3 1 = bitAt 7 1 ∧
      hit2 3 0 1 = hit2 7 0 1 := by
  decide

/-- Decision used only for the conditioning counterexample: declare the high
weight on the single pair `(0, 1)`. -/
def saysHigh (p : Nat × Nat) : Bool :=
  p == (0, 1)

/-- On the weight-1 oracle, this decision has unconditional error count `1`
out of `6`, which meets the one-third test `3 · errors ≤ outcomes`.  The
fiber of transcript `(0, 1)` is a single realized outcome and the decision is
wrong there, so the same one-third test fails on that fiber (`¬ 3 · 1 ≤ 1`). -/
theorem transcript_conditioning_counterexample :
    popcount5 1 = 1 ∧
      hit2 1 0 1 = 1 ∧
      pairs4.length = 6 ∧
      (pairs4.filter saysHigh).length = 1 ∧
      3 * (pairs4.filter saysHigh).length ≤ pairs4.length ∧
      saysHigh (0, 1) = true ∧
      ¬ (3 * 1 ≤ 1) := by
  decide

end QuantumAlgorithmResearch.HybridQueryCounting
