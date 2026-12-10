import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleSearchExecution
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleFractionCost
set_option backward.isDefEq.respectTransparency false
/-! Polynomial bounds for the actual precision and bisection macro budgets. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer

theorem search_nat_size_le_self (n : ℕ) : n.size≤n :=
  Nat.size_le.mpr n.lt_two_pow_self

theorem precision_macro_bound_quadratic (N : ℤ) (D B : ℕ)
    (hN : N.natAbs.size≤B) (hD : D.size≤B) (hk : precisionValue N D≤B) :
    precisionMacroBound N D≤4096*(B+1)^2 := by
  let H := B+1
  let k := precisionValue N D
  have hH : 1≤H := by dsimp only [H]; omega
  have hsq : H≤H^2 := by nlinarith
  have hns : N.natAbs.bits.length≤B := by simpa only [Nat.size_eq_bits_len] using hN
  have hds : D.bits.length≤B := by simpa only [Nat.size_eq_bits_len] using hD
  have hks : k.bits.length≤B := by
    rw [Nat.size_eq_bits_len]
    exact (search_nat_size_le_self k).trans hk
  have hNl : (signedEncoding N).length≤H := by
    rw [signed_encoding_length]; dsimp only [H]; omega
  have hDl : (signedEncoding (D : ℤ)).length≤H := by
    rw [signed_encoding_length,Int.natAbs_natCast]; dsimp only [H]; omega
  have hq : N.natAbs.bits.length+D.bits.length+1≤2*H := by
    dsimp only [H]; omega
  have hp := Nat.pow_le_pow_left hq 2
  have hb : binaryRawPrecisionBudget N.natAbs.bits D.bits≤1024*H^2 := by
    dsimp only [binaryRawPrecisionBudget]
    nlinarith
  change precisionMacroBound N D≤4096*H^2
  dsimp only [precisionMacroBound]
  change 5*(signedEncoding N).length+5*(signedEncoding (D : ℤ)).length+
    5*k.bits.length+binaryRawPrecisionBudget N.natAbs.bits D.bits+
    22*((signedEncoding N).length+D.bits.length+k.bits.length+k+3)+14≤4096*H^2
  have hkH : k≤H := by dsimp only [k,H]; omega
  have hdsH : D.bits.length≤H := by dsimp only [H]; omega
  have hksH : k.bits.length≤H := by dsimp only [H]; omega
  nlinarith

theorem bracket_macro_bound_cubic (N D k B : ℕ)
    (hN : N.size≤B) (hD : D.size≤B) (hk : k≤B)
    (hlow : (bracketRecord N D k).low.toNat.size≤B)
    (hhigh : (bracketRecord N D k).high.toNat.size≤B) :
    bracketMacroBound N D k≤4194304*(B+1)^3 := by
  let H := B+1
  let z := bracketRecord N D k
  let lo := z.low.toNat.bits
  let hi := z.high.toNat.bits
  let sc := bisectionScaleTape k
  have hH : 1≤H := by dsimp only [H]; omega
  have hsq : H≤H^2 := by nlinarith
  have hcub : H^2≤H^3 := by nlinarith
  have hns : N.bits.length≤B := by simpa only [Nat.size_eq_bits_len] using hN
  have hds : D.bits.length≤B := by simpa only [Nat.size_eq_bits_len] using hD
  have hks : k.bits.length≤B := by
    rw [Nat.size_eq_bits_len]
    exact (search_nat_size_le_self k).trans hk
  have hlo : lo.length≤B := by simpa only [lo,z,Nat.size_eq_bits_len] using hlow
  have hhi : hi.length≤B := by simpa only [hi,z,Nat.size_eq_bits_len] using hhigh
  have hsc : sc.length=k+1 := by simp [sc,bisectionScaleTape]
  have hNl : (signedEncoding (N : ℤ)).length≤H := by
    rw [signed_encoding_length,Int.natAbs_natCast]; dsimp only [H]; omega
  have hDl : (signedEncoding (D : ℤ)).length≤H := by
    rw [signed_encoding_length,Int.natAbs_natCast]; dsimp only [H]; omega
  have hq : N.bits.length+D.bits.length+k.bits.length+k+2≤4*H := by
    dsimp only [H]; omega
  have hp := Nat.pow_le_pow_left hq 2
  have hkH : k+1≤H := by dsimp only [H]; omega
  have hprod := Nat.mul_le_mul hkH hp
  have hb : binaryBisectionBudget N.bits D.bits k.bits≤1048576*H^3 := by
    simp only [binaryBisectionBudget,binary_lsb_value_bits]
    calc
      65536*(k+1)*(N.bits.length+D.bits.length+k.bits.length+k+2)^2
          ≤65536*(H*(4*H)^2) := by nlinarith
      _=1048576*H^3 := by ring
  have hloH : lo.length≤H := by dsimp only [H]; omega
  have hhiH : hi.length≤H := by dsimp only [H]; omega
  have hscH : sc.length≤H := by omega
  have hnsH : N.bits.length≤H := by dsimp only [H]; omega
  have hdsH : D.bits.length≤H := by dsimp only [H]; omega
  have hksH : k.bits.length≤H := by dsimp only [H]; omega
  change bracketMacroBound N D k≤4194304*H^3
  dsimp only [bracketMacroBound]
  change 5*(signedEncoding (N : ℤ)).length+5*(signedEncoding (D : ℤ)).length+
    5*k.bits.length+5*lo.length+5*hi.length+5*sc.length+
    binaryBisectionBudget N.bits D.bits k.bits+
    22*(N.bits.length+D.bits.length+k.bits.length+lo.length+hi.length+sc.length+2)+25
      ≤4194304*H^3
  nlinarith

theorem phase_precision_macro_bound_quadratic (s h B : ℕ) (hs : s≤B) (hh : h≤B) :
    phasePrecisionMacroBound s h≤65536*(B+1)^2 := by
  let H := B+1
  let a : ℤ := s
  let b : ℤ := h
  have hH : 1≤H := by dsimp only [H]; omega
  have hsq : H≤H^2 := by nlinarith
  have has : a.natAbs.size≤B := by
    change s.size≤B
    exact (search_nat_size_le_self s).trans hs
  have hbs : b.natAbs.size≤B := by
    change h.size≤B
    exact (search_nat_size_le_self h).trans hh
  have hds : (a+a).natAbs.size≤2*B := by
    change (s+s).size≤2*B
    exact (search_nat_size_le_self (s+s)).trans (by omega)
  have hps : (a+a+2).natAbs.size≤2*B+2 := by
    change (s+s+2).size≤2*B+2
    exact (search_nat_size_le_self (s+s+2)).trans (by omega)
  have hb₁ := signed_macro_bound_of_size .add a a (4*H) (by
    dsimp only [H]; omega)
  have htwo : (2 : ℤ).natAbs.size=2 := by decide
  have hb₂ := signed_macro_bound_of_size .add (a+a) 2 (4*H) (by
    rw [htwo]
    dsimp only [H]; omega)
  have hb₃ := signed_macro_bound_of_size .add (a+a+2) b (4*H) (by
    dsimp only [H]; omega)
  have hsl : s.bits.length≤H := by
    rw [Nat.size_eq_bits_len]
    exact (search_nat_size_le_self s).trans (by dsimp only [H]; omega)
  have hhl : h.bits.length≤H := by
    rw [Nat.size_eq_bits_len]
    exact (search_nat_size_le_self h).trans (by dsimp only [H]; omega)
  have hal : (signedEncoding a).length≤H := by
    rw [signed_encoding_length]; dsimp only [H]; omega
  have hbl : (signedEncoding b).length≤H := by
    rw [signed_encoding_length]; dsimp only [H]; omega
  change phasePrecisionMacroBound s h≤65536*H^2
  change 5*s.bits.length+5*h.bits.length+(signedEncoding a).length+
    (signedEncoding b).length+signedMacroBound .add a a+
    signedMacroBound .add (a+a) 2+signedMacroBound .add (a+a+2) b+17≤65536*H^2
  nlinarith

theorem retry_fuel_macro_bound_quadratic (j B : ℕ) (hj : j≤B) :
    retryFuelMacroBound j≤65536*(B+1)^2 := by
  let H := B+1
  have hH : 1≤H := by dsimp only [H]; omega
  have hsq : H≤H^2 := by nlinarith
  have hjs : j.size≤B := (search_nat_size_le_self j).trans hj
  have height : (8 : ℤ).natAbs.size=4 := by decide
  have hb := signed_macro_bound_of_size .mul 8 (j : ℤ) (5*H) (by
    rw [height,Int.natAbs_natCast]
    dsimp only [H]; omega)
  have hjl : j.bits.length≤H := by rw [Nat.size_eq_bits_len]; dsimp only [H]; omega
  have hsl : (signedEncoding (j : ℤ)).length≤H := by
    rw [signed_encoding_length,Int.natAbs_natCast]; dsimp only [H]; omega
  change retryFuelMacroBound j≤65536*H^2
  dsimp only [retryFuelMacroBound]
  nlinarith

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
