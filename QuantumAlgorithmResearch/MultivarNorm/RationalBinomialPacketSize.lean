module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPacketBounds
/-! # Binary storage, not a numerical grid-size runtime claim -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

private theorem size_mul_le (a b : ℕ) : (a*b).size ≤ a.size+b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact (Nat.mul_le_mul_left a (Nat.lt_size_self b).le).trans_lt
    (mul_lt_mul_of_pos_right (Nat.lt_size_self a) (by positivity))

private theorem quadratic_size (N D : ℕ) :
    (5*(N*D)^2).size ≤ 3+2*(N.size+D.size) := by
  have h1 := size_mul_le 5 ((N*D)^2)
  have h2 := size_mul_le (N*D) (N*D)
  have h3 := size_mul_le N D
  have h5 : Nat.size 5=3 := by decide
  rw [h5,pow_two] at h1
  rw [pow_two]
  omega

/-- G83: a logarithmic bound on the saved integer magnitudes and their sign bits. -/
theorem binomial_packet_storage (A B : ℤ) (D N : ℕ) (hD : 0 < D) (hN : 0 < N)
    (hc : A^2+B^2 ≤ (D : ℤ)^2) :
    let p := binomialIntegerPacket A B D N
    0 < p.den ∧ p.den ≤ 5*((N : ℤ)*D)^2 ∧
    |p.x| ≤ p.den ∧ |p.y| ≤ p.den ∧ |p.r| ≤ p.den ∧
    p.bits ≤ 4*(3+2*(N.size+D.size))+3 := by
  let p := binomialIntegerPacket A B D N
  obtain ⟨hp,hd,hx,hy,hr⟩ := binomial_packet_magnitudes A B D N hD hN hc
  have hsize (z : ℤ) (hz : |z| ≤ p.den) : z.natAbs.size ≤ 3+2*(N.size+D.size) := by
    have hz' : |z| ≤ 5*((N : ℤ)*D)^2 := hz.trans hd
    have hn : z.natAbs ≤ 5*(N*D)^2 := by
      have hc' : (z.natAbs : ℤ) ≤ (5*(N*D)^2 : ℕ) := by
        simpa only [Int.natCast_natAbs, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hz'
      exact_mod_cast hc'
    exact (Nat.size_le_size hn).trans (quadratic_size N D)
  have hx' := hsize p.x hx
  have hy' := hsize p.y hy
  have hr' := hsize p.r hr
  have hd' := hsize p.den (by rw [abs_of_pos hp])
  refine ⟨hp,hd,hx,hy,hr,?_⟩
  change p.x.natAbs.size+p.y.natAbs.size+p.r.natAbs.size+p.den.natAbs.size+3 ≤ _
  omega

end QuantumAlgorithmResearch.MultivarNorm
