import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackHornerLoopConsumers
set_option backward.isDefEq.respectTransparency false
/-! Total primitive-step bound for the initialized Horner program on its
scaled Taylor domain. Both padded input length and decoded iteration count
remain explicit; no polynomial bound in arbitrary binary count length is claimed. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

/-- One common bound on every actual source, counter and record magnitude. -/
def hornerLoopWidth (ns ds ms : List Bool) : ℕ :=
  ns.length+ds.length+ms.length+
    (binaryLSBValue ms+1)*((binaryLSBValue ds).size+(binaryLSBValue ms+1).size)+3

/-- The existing integer-record bound controls every physically generated
intermediate record, including the raw padded counter at iteration zero. -/
theorem horner_loop_intermediate_width (nn : Bool) (ns ds ms : List Bool)
    (hD : 0 < binaryLSBValue ds)
    (hscale : 2*(binarySignedValue nn ns).natAbs ≤ binaryLSBValue ds)
    (j : ℕ) (hj : j < binaryLSBValue ms) :
    let t := hornerLoopTapes (binarySignedValue nn ns) (binaryLSBValue ds)
      (hornerLoopSeed ms) j
    t.counter.length ≤ hornerLoopWidth ns ds ms ∧
    t.re.tail.length ≤ hornerLoopWidth ns ds ms ∧
    t.im.tail.length ≤ hornerLoopWidth ns ds ms ∧
    t.den.length ≤ hornerLoopWidth ns ds ms := by
  have hv := horner_loop_record_prefix (binarySignedValue nn ns) (binaryLSBValue ds)
    ms j (by omega)
  have hz := integer_horner_size_bound (binarySignedValue nn ns) (binaryLSBValue ds)
    (binaryLSBValue ms-j+1) j hD (by omega) hscale
  have hsum : binaryLSBValue ms-j+1+j = binaryLSBValue ms+1 := by omega
  dsimp only at hv hz ⊢
  rw [hsum] at hz
  have hm := Nat.mul_le_mul_right
    ((binaryLSBValue ds).size+(binaryLSBValue ms+1).size)
    (show j+1 ≤ binaryLSBValue ms+1 by omega)
  refine ⟨?_,?_,?_,?_⟩
  · rw [hv.1]
    split_ifs with hj0
    · unfold hornerLoopWidth; omega
    · rw [Nat.size_eq_bits_len]
      have hsize : (binaryLSBValue ms).size ≤ ms.length :=
        Nat.size_le.mpr (binary_lsb_value_lt_pow_length ms)
      have hsub := Nat.size_le_size (Nat.sub_le (binaryLSBValue ms) j)
      unfold hornerLoopWidth; omega
  · rw [hv.2.1]
    simp only [List.tail_cons,Nat.size_eq_bits_len]
    unfold hornerLoopWidth; omega
  · rw [hv.2.2.1]
    simp only [List.tail_cons,Nat.size_eq_bits_len]
    unfold hornerLoopWidth; omega
  · rw [hv.2.2.2,Nat.size_eq_bits_len]
    unfold hornerLoopWidth; omega

/-- Complete real program budget on the scaled domain; counts all copies,
clock production, initialization, subprogram exits and loop backedges. -/
theorem horner_loop_scaled_budget (nn : Bool) (ns ds ms : List Bool)
    (hD : 0 < binaryLSBValue ds)
    (hscale : 2*(binarySignedValue nn ns).natAbs ≤ binaryLSBValue ds) :
    binaryHornerLoopBudget nn ns ds ms ≤
      5*ms.length+8*(binaryLSBValue ms+1)*(ms.length+1)+16+
        binaryLSBValue ms*(1024*(6*hornerLoopWidth ns ds ms+1)^2+2)+1 := by
  have h := horner_loop_machine_budget_of_width nn ns ds ms (hornerLoopWidth ns ds ms)
    (by unfold hornerLoopWidth; omega) (by unfold hornerLoopWidth; omega)
    (fun j hj => horner_loop_intermediate_width nn ns ds ms hD hscale j hj)
  simpa only [binaryClockBudget,Nat.add_assoc,Nat.reduceAdd] using h

end QuantumAlgorithmResearch.LCHSCommutatorScaling
