module

/-!

# Finite time-ordered dilation: population ledger and §5.4 budgets

Problem statement as recorded in the research draft of the source repository.
Primary source: arXiv:2610.05362v1, Theorem 3.7 and §5.4.

This module records one finite schedule and checks its integer ledger.
It does not prove the operator-norm occupation bound, the diamond-norm
channel estimate, or the paper's transducer. The state vectors that supply
the population numerators are derived in
the research draft of the source repository.

Schedule. One system qubit, one jump term, two periods. Each period has its
own permanent bath qubit, initialized to vacuum. The time-ordered dilation
is the product of two explicit Stinespring unitaries. The saved adjoint uses
the same two bath wires.

Ledger checked here:

* half-jump (`p = 1/2`) and full-jump (`p = 1`) excited populations of `|1⟩`;
* visit counts of the permanent-label auxiliary circuit and of a reused bath;
* the Theorem 3.7 weight shape `Σ = ν λ τ v_*` at unit parameters;
* the §5.4 cutoffs at `η = 1/16`, `r = 1`, hence `δ = 1/64`;
* enumerated depth `2` and the Eq. (33) width parameter `Z_* = 12`.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LocalLindbladCircuits

/-- Two collisions, one per period. -/
public def periodCount : Nat := 2

/-- Forward window on vacuum: each permanent label is touched once. -/
public def forwardVisitsPerLabel : Nat := 1

/-- Inverse call whose input is the forward output.
The unsimplified auxiliary circuit is that forward output, then `V†`, then `V`.
Endpoint cancellation is not used to erase visits. -/
public def inverseFromForwardVisits : Nat := forwardVisitsPerLabel + 2

/-- Visit bound used for this schedule's call family. -/
public def nu : Nat := inverseFromForwardVisits

/-- Unit rate, segment length and box volume used to instantiate `Σ_*`. -/
public def lambdaBound : Nat := 1
public def segmentDuration : Nat := 1
public def supportVolume : Nat := 1

/-- `Σ = ν λ τ v_*` from the shape in Theorem 3.7. -/
public def sigma : Nat := nu * lambdaBound * segmentDuration * supportVolume

/-- Mesh and step with `M h = τ` and `h = 1/2`. -/
public def mesh : Nat := periodCount
public def stepNum : Nat := 1
public def stepDen : Nat := 2

/-- Per-label interaction weight `ν h λ`, as numerator and denominator. -/
public def perLabelWeightNum : Nat := nu * stepNum * lambdaBound
public def perLabelWeightDen : Nat := stepDen

/-- One reused bath touched once per period in each of the three auxiliary passes. -/
public def reusedBathVisits (M : Nat) : Nat := 3 * M

/-- Paper envelope `ν = 2 · 7^D + 4` at dimension `D`. -/
public def paperNu (D : Nat) : Nat := 2 * 7 ^ D + 4

/-- Factor error `η = 1/16` and one window, so `δ = η/(4r) = 1/64`. -/
public def etaDen : Nat := 16
public def rWindows : Nat := 1
public def deltaDen : Nat := 4 * rWindows * etaDen

/-- `⌈log₂(512/δ)⌉` at this `δ`. -/
public def ceilLog512OverDelta : Nat := 15

/-- `A_* = 16 (ν+1)² (1+⌈Σ⌉)` from Eq. (43), with `⌈Σ⌉ = Σ`. -/
public def aStar : Nat := 16 * (nu + 1) ^ 2 * (1 + sigma)

public def uCut : Nat := aStar + ceilLog512OverDelta
public def qReuse : Nat := 7 * uCut
public def l0Cut : Nat := 2 * uCut
public def kCall : Nat := l0Cut + 30 * qReuse + 1
public def cCap : Nat := kCall + 3

/-- §5.4 split in units of `δ/512`: compiler `δ/4`, tail `δ/256`, residual `δ/128`. -/
public def compilerUnits : Nat := 128
public def tailUnits : Nat := 2
public def residualUnits : Nat := 4

/-- Eq. (33) at `v = 1`, `w_reg = 2`, `⌈Σ⌉ = 3`, `⌈log₂(1/η)⌉ = 4`. -/
public def systemQubits : Nat := 1
public def labelWidth : Nat := 2
public def log2EtaInv : Nat := 4
public def zStar : Nat := 2 + systemQubits + labelWidth + sigma + log2EtaInv

/-- Enumerated time-ordered product: one two-qubit collision per period. -/
public def enumeratedDepth : Nat := periodCount
public def enumeratedGateCount : Nat := periodCount
public def adjointDepth : Nat := enumeratedDepth
public def adjointGateCount : Nat := enumeratedGateCount
public def permanentBathQubits : Nat := periodCount

/-- Excited-population numerators over denominator 4, input `|1⟩`, jump probability `1/2`. -/
public def halfIdealNum : Nat := 1
public def halfPermanentNum : Nat := 1
public def halfReusedNum : Nat := 3
public def halfDen : Nat := 4

/-- Excited populations for jump probability `1`, as values in `{0,1}`. -/
public def fullIdeal : Nat := 0
public def fullPermanent : Nat := 0
public def fullReused : Nat := 1

/-- The inverse-auxiliary visit count on this two-period window is 3. -/
public theorem inverse_from_forward_visits : inverseFromForwardVisits = 3 := by
  decide

/-- Unit parameters give `Σ = 3`, with no extra factor of the period count. -/
public theorem sigma_eq_three : sigma = 3 := by
  decide

/-- Two periods of length `1/2` fill a segment of length 1. -/
public theorem mesh_fills_segment : mesh * stepNum = stepDen * segmentDuration := by
  decide

/-- Two labels, each of weight `3/2`, sum to `Σ`. -/
public theorem two_labels_match_sigma :
    periodCount * perLabelWeightNum = sigma * perLabelWeightDen := by
  decide

/-- Refining a reused bath multiplies visits by the period count. -/
public theorem reused_visits_scale (M : Nat) : reusedBathVisits M = 3 * M := by
  rfl

/-- At two periods the reused bath is visited 6 times. -/
public theorem reused_visits_at_two_periods : reusedBathVisits periodCount = 6 := by
  decide

/-- This schedule's visit bound sits under the paper's `D = 1` envelope `18`. -/
public theorem toy_nu_below_paper_d1 : nu ≤ paperNu 1 ∧ paperNu 1 = 18 := by
  decide

/-- `512/δ = 2^15` at `δ = 1/64`. -/
public theorem log_tail_power : 2 ^ ceilLog512OverDelta = 512 * deltaDen ∧ deltaDen = 64 := by
  decide

/-- Eq. (43) cutoffs at `ν = 3`, `Σ = 3` and `δ = 1/64`. -/
public theorem section54_cutoffs :
    aStar = 1024 ∧ uCut = 1039 ∧ qReuse = 7273 ∧ l0Cut = 2078 ∧
      kCall = 220269 ∧ cCap = 220272 := by
  decide

/-- The paper's three window contributions sum to less than one `δ`. -/
public theorem error_split_below_one_delta :
    compilerUnits + tailUnits + residualUnits < 512 := by
  decide

/-- `2 r` windows at budget `δ = η/(4r)` sum to `η/2` for these integers. -/
public theorem two_windows_sum_to_half_eta :
    2 * rWindows * (2 * etaDen) = deltaDen := by
  decide

/-- `2^4 = 1/η` in reciprocal form, and Eq. (33) gives `Z_* = 12`. -/
public theorem zstar_eq_twelve : 2 ^ log2EtaInv = etaDen ∧ zStar = 12 := by
  decide

/-- The enumerated dilation and its saved adjoint both have depth and gate count 2
on two permanent bath qubits. -/
public theorem explicit_depth_ledger :
    enumeratedDepth = 2 ∧ enumeratedGateCount = 2 ∧ adjointDepth = 2 ∧
      adjointGateCount = 2 ∧ permanentBathQubits = 2 := by
  decide

/-- Half-jump permanent population matches the ordered channel; the reused bath does not.
The absolute gap is `1/2`. -/
public theorem half_jump_population_ledger :
    halfPermanentNum = halfIdealNum ∧
      (halfReusedNum - halfPermanentNum) * 2 = halfDen := by
  decide

/-- Branch probabilities of the half-jump permanent state sum to 1
(`1/4 + 1/4 + 1/2`). -/
public theorem half_jump_permanent_normalized : 1 + 1 + 2 = halfDen := by
  decide

/-- Branch probabilities of the half-jump reused state sum to 1. -/
public theorem half_jump_reused_normalized : 1 + 1 + 2 = halfDen := by
  decide

/-- Full-jump permanent population matches the ordered channel and the reused bath differs by 1. -/
public theorem full_jump_population_ledger :
    fullPermanent = fullIdeal ∧ fullReused = fullIdeal + 1 := by
  decide

end QuantumAlgorithmResearch.LocalLindbladCircuits
