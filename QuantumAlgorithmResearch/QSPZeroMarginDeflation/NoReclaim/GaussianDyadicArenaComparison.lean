import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicDivisionMemory
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicDivisionLifetime
set_option backward.isDefEq.respectTransparency false
/-! Comparison of the two existing division resource interpretations.

The no-reclaim arena borrows the immutable divisor and stores it once in the
initial input. The live model counts its logical residency again in suspended
frames. Consequently these declared counts need not obey coefficient-one
domination, even though their entire charged output records agree. This is
about logical alias counting, not physical reclamation requiring more memory.
Neither model is changed, and no new algorithm bound is asserted. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

private theorem comparison_divisor_gt_one (D : ℕ) (hD : 49 ≤ D.size) : 1 < D := by
  by_contra h
  have hs := Nat.size_le_size (show D ≤ 1 by omega)
  simp only [Nat.size_one] at hs
  omega

private theorem comparison_one_allocation (D : ℕ) (hD : 1 < D) :
    gaussianDivisionAllocated (gaussianMemoryNaturalDivision D 1).allocations = 53 := by
  simp [gaussianMemoryNaturalDivision, Nat.binaryRec_one,
    gaussianMemoryDivisionStep, gaussianScanNatAdd, gaussianScanNatSub,
    show ¬ D ≤ 1 by omega, gaussianDivisionAllocated, GaussianDivisionCell.bits]

private theorem comparison_one_live_peak (D : ℕ) (hD : 49 ≤ D.size) :
    (gaussianNaturalDivisionLive D 1).peak = 2 * D.size + 8 := by
  have hd := comparison_divisor_gt_one D hD
  simp [gaussianNaturalDivisionLive, Nat.binaryRec_one, gaussianDivisionLiveStep,
    gaussianDivisionStep, Nat.bit, show ¬ D ≤ 1 by omega]
  omega

/-- G304: a parameterized counterexample to coefficient-one domination of
logical live residency by the input-inclusive no-reclaim arena. Equality is
of complete charged records, so the output and its fee are common. -/
theorem gaussian_division_arena_non_domination (D : ℕ) (hD : 49 ≤ D.size) :
    let r := gaussianMemoryNaturalDivision D 1
    let initial := gaussianNaturalDivisionInputBits D 1
    r.erasure = (gaussianNaturalDivisionLive D 1).previous ∧
    gaussianDivisionAllocated r.allocations = 53 ∧
    gaussianDivisionArenaPeak initial r.allocations = D.size + 56 ∧
    (gaussianNaturalDivisionLive D 1).peak = 2 * D.size + 8 ∧
    gaussianDivisionArenaPeak initial r.allocations < (gaussianNaturalDivisionLive D 1).peak := by
  have ha := comparison_one_allocation D (comparison_divisor_gt_one D hD)
  have hp := comparison_one_live_peak D hD
  have harena : gaussianDivisionArenaPeak (gaussianNaturalDivisionInputBits D 1)
      (gaussianMemoryNaturalDivision D 1).allocations = D.size + 56 := by
    rw [gaussian_division_arena_peak, ha]
    simp only [gaussianNaturalDivisionInputBits, Nat.size_one]
    omega
  refine ⟨?_, ha, harena, hp, ?_⟩
  · rw [gaussian_memory_natural_erasure, gaussian_natural_division_live_previous]
  · rw [harena, hp]
    omega

/-- The concrete divisor: initial 104, allocation 53, arena 157,
live peak 210, with the same complete charged output. -/
theorem gaussian_division_arena_non_domination_pow100 :
    let D := 2 ^ 100
    let r := gaussianMemoryNaturalDivision D 1
    let initial := gaussianNaturalDivisionInputBits D 1
    r.erasure = (gaussianNaturalDivisionLive D 1).previous ∧
    initial = 104 ∧
    gaussianDivisionAllocated r.allocations = 53 ∧
    gaussianDivisionArenaPeak initial r.allocations = 157 ∧
    (gaussianNaturalDivisionLive D 1).peak = 210 ∧
    gaussianDivisionArenaPeak initial r.allocations < (gaussianNaturalDivisionLive D 1).peak := by
  have hs : (2 ^ 100 : ℕ).size = 101 := Nat.size_pow
  have h := gaussian_division_arena_non_domination (2 ^ 100) (by omega)
  dsimp only at h ⊢
  refine ⟨h.1, ?_, h.2.1, ?_, ?_, h.2.2.2.2⟩
  · change 1 + 1 + ((2 ^ 100 : ℕ).size + 1) = 104
    rw [hs]
  · simpa only [hs] using h.2.2.1
  · simpa only [hs] using h.2.2.2.1

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
