import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicArenaComparison
set_option backward.isDefEq.respectTransparency false
/-! The two declared alias-counting conventions share the complete charged
output. The immutable divisor is stored once in the arena and counted again
in suspended live frames. These counts do not measure physical RAM. -/
set_option autoImplicit false
namespace Qatlib.Tests.QSPNoReclaimArenaComparisonRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

-- Independent complete literal G304, including threshold and full erasure.
theorem checkG304 : ∀ (D : ℕ), 49 ≤ D.size →
  let r := gaussianMemoryNaturalDivision D 1
  let initial := gaussianNaturalDivisionInputBits D 1
  r.erasure = (gaussianNaturalDivisionLive D 1).previous ∧
  gaussianDivisionAllocated r.allocations = 53 ∧
  gaussianDivisionArenaPeak initial r.allocations = D.size + 56 ∧
  (gaussianNaturalDivisionLive D 1).peak = 2 * D.size + 8 ∧
  gaussianDivisionArenaPeak initial r.allocations < (gaussianNaturalDivisionLive D 1).peak :=
  gaussian_division_arena_non_domination

-- Exact concrete consumer also binds the common entire charged output record.
theorem pow100_counts :
    let D := 2 ^ 100
    let r := gaussianMemoryNaturalDivision D 1
    let initial := gaussianNaturalDivisionInputBits D 1
    r.erasure = (gaussianNaturalDivisionLive D 1).previous ∧
    initial = 104 ∧
    gaussianDivisionAllocated r.allocations = 53 ∧
    gaussianDivisionArenaPeak initial r.allocations = 157 ∧
    (gaussianNaturalDivisionLive D 1).peak = 210 ∧
    gaussianDivisionArenaPeak initial r.allocations < (gaussianNaturalDivisionLive D 1).peak := by
  have h := checkG304 (2 ^ 100) (by decide)
  have hs : (2 ^ 100 : ℕ).size = 101 := Nat.size_pow
  dsimp only at h ⊢
  refine ⟨h.1, ?_, h.2.1, ?_, ?_, h.2.2.2.2⟩
  · change 1 + 1 + ((2 ^ 100 : ℕ).size + 1) = 104
    rw [hs]
  · simpa only [hs] using h.2.2.1
  · simpa only [hs] using h.2.2.2.1

-- Evaluate this small one-bit-dividend recursion independently, rather than
-- evaluating the astronomically larger QSP FFT. These are exact kernel checks.
example : gaussianDivisionAllocated (gaussianMemoryNaturalDivision (2 ^ 100) 1).allocations = 53 := by
  decide
example : gaussianNaturalDivisionInputBits (2 ^ 100) 1 = 104 := by decide
example : gaussianDivisionArenaPeak (gaussianNaturalDivisionInputBits (2 ^ 100) 1)
    (gaussianMemoryNaturalDivision (2 ^ 100) 1).allocations = 157 := by decide
example : (gaussianNaturalDivisionLive (2 ^ 100) 1).peak = 210 := by decide

-- Every exponent n≥48 gives a member of the family. Equality preserves the
-- fee as well as quotient/remainder/rounds, and the gap is strictly positive.
theorem power_family (n : ℕ) (hn : 48 ≤ n) :
    let D := 2 ^ n
    let r := gaussianMemoryNaturalDivision D 1
    let initial := gaussianNaturalDivisionInputBits D 1
    r.erasure = (gaussianNaturalDivisionLive D 1).previous ∧
    r.erasure.charge = (gaussianNaturalDivisionLive D 1).previous.charge ∧
    initial = n + 4 ∧
    gaussianDivisionAllocated r.allocations = 53 ∧
    gaussianDivisionArenaPeak initial r.allocations = n + 57 ∧
    (gaussianNaturalDivisionLive D 1).peak = 2 * n + 10 ∧
    gaussianDivisionArenaPeak initial r.allocations < (gaussianNaturalDivisionLive D 1).peak := by
  have hs : (2 ^ n : ℕ).size = n + 1 := Nat.size_pow
  have h := checkG304 (2 ^ n) (by omega)
  dsimp only at h ⊢
  refine ⟨h.1, congrArg GaussianNaturalDivisionCharged.charge h.1, ?_, h.2.1,
    ?_, ?_, h.2.2.2.2⟩
  · change 1 + 1 + ((2 ^ n : ℕ).size + 1) = n + 4
    rw [hs]
    omega
  · rw [hs] at h
    omega
  · rw [hs] at h
    omega

-- Threshold edge: 2^48 has 49 bits and already yields strict 105 < 106.
example : gaussianDivisionArenaPeak (gaussianNaturalDivisionInputBits (2 ^ 48) 1)
    (gaussianMemoryNaturalDivision (2 ^ 48) 1).allocations = 105 ∧
    (gaussianNaturalDivisionLive (2 ^ 48) 1).peak = 106 := by decide

-- A universal coefficient-one bound between these alias conventions fails.
example : ¬ (∀ D : ℕ, (gaussianNaturalDivisionLive D 1).peak ≤
    gaussianDivisionArenaPeak (gaussianNaturalDivisionInputBits D 1)
      (gaussianMemoryNaturalDivision D 1).allocations) := by
  intro h
  exact (Nat.not_le_of_gt pow100_counts.2.2.2.2.2) (h (2 ^ 100))

#print axioms gaussian_division_arena_non_domination
#print axioms gaussian_division_arena_non_domination_pow100
#print axioms checkG304
#print axioms pow100_counts
#print axioms power_family

run_cmd do
  for target in #[``gaussian_division_arena_non_domination,
      ``gaussian_division_arena_non_domination_pow100, ``checkG304,
      ``pow100_counts, ``power_family] do
    for axiomName in (← Lean.collectAxioms target) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unexpected axiom {axiomName} in {target}"

end Qatlib.Tests.QSPNoReclaimArenaComparisonRegression
