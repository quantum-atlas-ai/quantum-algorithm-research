import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableGenerationLifetimeStorage
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

theorem table_generation_pi_words_bound (p : ℕ) :
    tableGenerationPiWords (gaussianCountedPi p) ≤ 128*(p+16)^2 := by
  have hb := gaussian_integer_pi_bits p
  have hc := gaussian_counted_pi_correct p
  have hm : (14*(p+3)+5).size ≤ 14*(p+3)+5 := Nat.size_le.mpr Nat.lt_two_pow_self
  have ha : (2*(p+3)+1).size ≤ 2*(p+3)+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  dsimp only [tableGenerationPiWords]
  rw [hc.1,hc.2.1,hc.2.2.1,hc.2.2.2,Nat.size_zero]
  nlinarith only [hb.1,hb.2.1,hb.2.2.2,hm,ha,Nat.zero_le (p^2)]

private theorem pi_pair_width (b k : ℕ) :
    (gaussianIntegerPi (b+4)).numerator.natAbs.size +
      (gaussianIntegerPi (b+4)).denominator.size ≤ 32*(b+k+88)^2 := by
  have h := gaussian_integer_pi_bits (b+4)
  have hm := Nat.pow_le_pow_left (show b+4+8 ≤ b+k+88 by omega) 2
  nlinarith only [h.1,h.2.1,h.2.2.2,hm]

private theorem storage_base_bound (b k : ℕ) :
    b.size+k.size+(b+4).size+tableGenerationPiWords (gaussianCountedPi (b+4))+16 ≤
      512*(b+k+88)^2 := by
  have h := table_generation_pi_words_bound (b+4)
  have hm := Nat.pow_le_pow_left (show b+4+16 ≤ b+k+88 by omega) 2
  have hb : b.size ≤ b := Nat.size_le.mpr Nat.lt_two_pow_self
  have hk : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
  have hp : (b+4).size ≤ b+4 := Nat.size_le.mpr Nat.lt_two_pow_self
  nlinarith only [h,hm,hb,hk,hp,Nat.zero_le ((b+k+88)^2)]

private theorem row_inputs_bound (b k : ℕ) (l : Fin k) :
    b.size+l.val.size+(gaussianIntegerPi (b+4)).numerator.natAbs.size+
      (gaussianIntegerPi (b+4)).denominator.size+(2^l.val).size+16 ≤ 128*(b+k+88)^2 := by
  have h := pi_pair_width b k
  have hb : b.size ≤ b := Nat.size_le.mpr Nat.lt_two_pow_self
  have hl : l.val.size ≤ l.val := Nat.size_le.mpr Nat.lt_two_pow_self
  have hh : l.val ≤ k := l.isLt.le
  rw [Nat.size_pow]
  nlinarith only [h,hb,hl,hh,Nat.zero_le ((b+k+88)^2)]

theorem table_generation_storage_bound (b k : ℕ) :
    (tableGenerationStorage b k).peak ≤
      8*2^k*(2*b+k+16)+(2:ℕ)^60*(b+k+88)^4 := by
  let S := b+k+88
  let F := gaussianStoredTableFootprint (tableGenerationStorage b k).previous.previous.previous.previous
  have hF : F ≤ 2^k*(2*b+k+8) := by
    dsimp only [F]
    rw [table_generation_storage_previous,table_exp_storage_previous]
    exact gaussian_stored_table_footprint_bound b k
  have row (l : Fin k) :
      (tableGenerationRow (gaussianIntegerPi (b+4)) b l.val).peak ≤
        128*S^2+2*F+(2:ℕ)^56*S^4 := by
    rw [table_generation_row_peak_eq]
    have hi := row_inputs_bound b k l
    have hf := table_generation_actual_row_le b k l
    have hentries : Finset.univ.sup (fun j : Fin (2^l.val) =>
        (tableGenerationEntry (gaussianIntegerPi (b+4)) b l.val j.val).peak) ≤ (2:ℕ)^56*S^4 := by
      apply Finset.sup_le
      intro j _
      exact (table_generation_entry_certificate b l.val j).2.2.2.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S]; omega) 4))
    change tableGenerationRowWords _ ≤ F at hf
    change _ ≤ 128*S^2 at hi
    omega
  have hrows := Finset.sup_le (fun l (_ : l ∈ Finset.univ) => row l)
  have hb := storage_base_bound b k
  have h24 : S^2 ≤ S^4 := pow_le_pow_right₀ (by dsimp only [S]; omega : 1 ≤ S) (by decide)
  rw [table_generation_storage_peak_eq]
  change _ ≤ 8*2^k*(2*b+k+16)+(2:ℕ)^60*S^4
  change _ ≤ 512*S^2 at hb
  change Finset.univ.sup (fun l : Fin k => (tableGenerationRow (gaussianIntegerPi (b+4)) b l.val).peak) ≤
    128*S^2+2*F+(2:ℕ)^56*S^4 at hrows
  change _+2*F+_ ≤ _
  nlinarith only [hrows,hb,h24,hF,Nat.zero_le (2^k),Nat.zero_le (S^4)]

theorem table_generation_entry_covered (b k : ℕ) (l : Fin k) (j : Fin (2^l.val)) :
    (tableGenerationEntry (gaussianIntegerPi (b+4)) b l.val j.val).peak ≤ (tableGenerationStorage b k).peak := by
  have h1 := Finset.le_sup (f := fun j : Fin (2^l.val) =>
    (tableGenerationEntry (gaussianIntegerPi (b+4)) b l.val j.val).peak) (Finset.mem_univ j)
  have h2 := Finset.le_sup (f := fun l : Fin k =>
    (tableGenerationRow (gaussianIntegerPi (b+4)) b l.val).peak) (Finset.mem_univ l)
  have hr := table_generation_row_peak_eq (gaussianIntegerPi (b+4)) b l.val
  have hs := table_generation_storage_peak_eq b k
  have er : (tableGenerationEntry (gaussianIntegerPi (b+4)) b l.val j.val).peak ≤
      (tableGenerationRow (gaussianIntegerPi (b+4)) b l.val).peak := by
    rw [hr]
    exact h1.trans (Nat.le_add_left _ _)
  apply er.trans
  rw [hs]
  exact h2.trans (Nat.le_add_left _ _)

/-- G473: the complete post-pi table envelope and every legal child. -/
theorem table_generation_storage_certificate : ∀ (b k : ℕ),
  let r := tableGenerationStorage b k
  r.previous = gaussianTableExpStorage b k ∧
  r.peak ≤ 8*2^k*(2*b+k+16)+(2:ℕ)^60*(b+k+88)^4 ∧
  gaussianStoredTableFootprint r.previous.previous.previous.previous ≤ r.peak ∧
  r.previous.expScalarPeak ≤ r.peak ∧
  (∀ (l : Fin k) (j : Fin (2^l.val)),
    (tableGenerationEntry (gaussianIntegerPi (b+4)) b l.val j.val).peak ≤ r.peak) := by
  intro b k
  refine ⟨table_generation_storage_previous b k,table_generation_storage_bound b k,?_,?_,table_generation_entry_covered b k⟩
  · have h := table_generation_storage_peak_eq b k
    omega
  · rw [table_generation_storage_previous,table_exp_storage_peak_eq]
    apply Finset.sup_le
    intro l _
    rw [table_exp_row_peak_eq]
    apply Finset.sup_le
    intro j _
    have h := table_generation_entry_records (gaussianIntegerPi (b+4)) b l.val j.val
    have hc := h.2.1
    rw [h.1] at hc
    exact hc.trans (table_generation_entry_covered b k l j)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
