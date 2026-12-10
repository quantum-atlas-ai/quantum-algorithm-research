module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticFamilyCertificate
/-! # The fixed checker has a constant-target normalization gap

This is a limitation of one sufficient certificate, not a query lower bound.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

/-- G40: the precise squared threshold of the old constant-target guard. -/
theorem quadratic_fixed_guard_threshold (d β : ℚ) (hβ : 0 < β) :
    quadraticCertificateCheck (d/β) 0 0 = true ↔ 8*d^2 ≤ 7*β^2 := by
  have hb : 0 < β ^ 2 := sq_pos_of_pos hβ
  norm_num [quadraticCertificateCheck]
  rw [div_pow]
  constructor
  · intro h
    have hq : d^2 / β^2 ≤ 7/8 := by linarith
    have hm := (div_le_iff₀ hb).mp hq
    nlinarith only [hm]
  · intro h
    have hm : d^2 ≤ (7/8)*β^2 := by nlinarith only [h]
    have hq := (div_le_iff₀ hb).mpr hm
    linarith only [hq]

end QuantumAlgorithmResearch.MultivarNorm
