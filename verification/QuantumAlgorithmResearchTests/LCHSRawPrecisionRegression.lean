import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackRawPrecision
/-! Complete independent raw precision execution contract and exact threshold,
negative and physical padding boundary consumers. -/
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 1000000
namespace Qatlib.Tests.LCHSRawPrecision
open QuantumAlgorithmResearch.LCHSCommutatorScaling
attribute [local irreducible] bitStackRun

def G89 : Prop :=
  (∀ (nn : Bool) (ns ds : List Bool), 0 < binaryLSBValue ds →
    let k := rawPrecisionCount nn ns ds
    let fuel := binaryRawPrecisionBudget ns ds
    let input := binaryRawPrecisionInput nn ns ds
    let run := bitStackRun binaryRawPrecisionProgram fuel input
    run = binaryRawPrecisionOutput nn ns ds ∧
    run.tapes 0 = nn::ns ∧ run.tapes 1 = ds ∧ run.tapes 2 = k.bits ∧
    run.tapes 3 = rawPrecisionBoundTape ds k ∧
    binaryLSBValue (run.tapes 2) = k ∧
    binaryLSBValue (run.tapes 3) = binaryLSBValue ds*2^k ∧
    k ≤ ns.length ∧ (run.tapes 2).length = k.size ∧ (run.tapes 3).length = ds.length+k ∧
    (binarySignedValue nn ns : ℚ)/(binaryLSBValue ds : ℚ) ≤ (2 : ℚ)^k ∧
    (∀ j : ℕ, j < k → (2 : ℚ)^j < (binarySignedValue nn ns : ℚ)/(binaryLSBValue ds : ℚ)) ∧
    (∀ i : Fin 9, 4 ≤ i.val → run.tapes i = []) ∧
    binaryRawPrecisionProgram run.pc = .halt ∧
    (∀ extra, bitStackRun binaryRawPrecisionProgram (fuel+extra) input =
      binaryRawPrecisionOutput nn ns ds) ∧
    (∀ j, (bitStackRun binaryRawPrecisionProgram j input).tapes 8 = []) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun binaryRawPrecisionProgram j input) ≤
      ns.length+ds.length+1+fuel)) ∧
  (∀ (N : ℤ) (D : ℕ), 0 < D →
    let k := rationalPrecisionBits ((N : ℚ)/(D : ℚ))
    let run := bitStackRun binaryRawPrecisionProgram
      (binaryRawPrecisionBudget N.natAbs.bits D.bits)
      (binaryRawPrecisionInput (decide (N<0)) N.natAbs.bits D.bits)
    run.tapes 2 = k.bits ∧ binaryLSBValue (run.tapes 3) = D*2^k ∧ k ≤ N.natAbs.size)

example : G89 := by
  unfold G89
  have h := binary_stack_raw_precision_execution
  unfold BinaryRawPrecisionPackage BinaryRawPrecisionContract RawPrecisionAllIntConsumer at h
  with_reducible exact h

/-- Exact threshold: 12/3 is covered at 2^2, and the physical bound is 12. -/
example :
    let ns := (12 : ℕ).bits
    let ds := (3 : ℕ).bits
    let run := bitStackRun binaryRawPrecisionProgram (binaryRawPrecisionBudget ns ds)
      (binaryRawPrecisionInput false ns ds)
    run.tapes 0 = false::ns ∧ run.tapes 1 = ds ∧ run.tapes 2 = (2 : ℕ).bits ∧
      binaryLSBValue (run.tapes 3) = 12 := by
  have h := binary_raw_precision_execution false (12 : ℕ).bits (3 : ℕ).bits
    (by simpa only [binary_lsb_value_bits] using (by decide : 0 < (3 : ℕ)))
  dsimp only at h ⊢
  have hk : rawPrecisionCount false (12 : ℕ).bits (3 : ℕ).bits = 2 := by
    calc
      _ = Nat.clog 2 4 := by
        norm_num [rawPrecisionCount,binarySignedValue,binary_lsb_value_bits,rationalPrecisionBits]
      _ = 2 := by decide
  rw [hk] at h
  refine ⟨h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
  have hb := h.2.2.2.2.2.2.1
  rw [binary_lsb_value_bits] at hb
  norm_num at hb
  exact hb

/-- Strict threshold: 13/3 requires a third physical doubling, yielding 24. -/
example :
    let ns := (13 : ℕ).bits
    let ds := (3 : ℕ).bits
    let run := bitStackRun binaryRawPrecisionProgram (binaryRawPrecisionBudget ns ds)
      (binaryRawPrecisionInput false ns ds)
    run.tapes 2 = (3 : ℕ).bits ∧ binaryLSBValue (run.tapes 3) = 24 := by
  have h := binary_raw_precision_execution false (13 : ℕ).bits (3 : ℕ).bits
    (by simpa only [binary_lsb_value_bits] using (by decide : 0 < (3 : ℕ)))
  dsimp only at h ⊢
  have hk : rawPrecisionCount false (13 : ℕ).bits (3 : ℕ).bits = 3 := by
    have hc : ⌈(13 : ℚ) / 3⌉₊ = 5 :=
      (Nat.ceil_eq_iff (by decide)).mpr ⟨by norm_num, by norm_num⟩
    calc
      _ = Nat.clog 2 5 := by
        norm_num [rawPrecisionCount,binarySignedValue,binary_lsb_value_bits,rationalPrecisionBits,hc]
      _ = 3 := by decide
  rw [hk] at h
  refine ⟨h.2.2.2.1,?_⟩
  have hb := h.2.2.2.2.2.2.1
  rw [binary_lsb_value_bits] at hb
  norm_num at hb
  exact hb

/-- Padded negative zero returns zero while retaining both literal sources. -/
example :
    let run := bitStackRun binaryRawPrecisionProgram
      (binaryRawPrecisionBudget [false,false] [true,false])
      (binaryRawPrecisionInput true [false,false] [true,false])
    run.tapes 0 = [true,false,false] ∧ run.tapes 1 = [true,false] ∧
      run.tapes 2 = [] ∧ run.tapes 3 = [true,false] := by
  have h := binary_raw_precision_execution true [false,false] [true,false] (by decide)
  dsimp only at h ⊢
  have hk : rawPrecisionCount true [false,false] [true,false] = 0 := by
    norm_num [rawPrecisionCount,binarySignedValue,binaryLSBValue,rationalPrecisionBits]
  rw [hk] at h
  exact ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

/-- Negative nonzero fractions use the same comparison path and need no shift. -/
example :
    let run := bitStackRun binaryRawPrecisionProgram
      (binaryRawPrecisionBudget (13 : ℕ).bits (3 : ℕ).bits)
      (binaryRawPrecisionInput true (13 : ℕ).bits (3 : ℕ).bits)
    run.tapes 2 = [] ∧ run.tapes 3 = (3 : ℕ).bits := by
  have h := binary_raw_precision_execution true (13 : ℕ).bits (3 : ℕ).bits
    (by simpa only [binary_lsb_value_bits] using (by decide : 0 < (3 : ℕ)))
  dsimp only at h ⊢
  have hk : rawPrecisionCount true (13 : ℕ).bits (3 : ℕ).bits = 0 := by
    norm_num [rawPrecisionCount,binarySignedValue,binary_lsb_value_bits,rationalPrecisionBits]
    rw [Nat.ceil_eq_zero.mpr (by norm_num)]
    rfl
  rw [hk] at h
  exact ⟨h.2.2.2.1,h.2.2.2.2.1⟩

#print axioms binary_stack_raw_precision_execution
end Qatlib.Tests.LCHSRawPrecision
