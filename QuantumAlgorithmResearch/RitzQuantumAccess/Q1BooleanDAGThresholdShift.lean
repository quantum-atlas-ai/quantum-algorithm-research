import QuantumAlgorithmResearch.RitzQuantumAccess.Q1BooleanDAGThresholdShiftData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1BooleanDAGSplice
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComparisonSignedBridge
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

/-!
# Fixed-width constant-word Boolean DAGs and two's-complement threshold shift proofs

Proves the `booleanWordLSBFromNat` round-trip, the `w`-bit low-word modular
projection of any `(w + 1)`-bit LSB register, the exact evaluation of
`booleanWordConstDAG` and `booleanDAGConstAdder`, and the end-to-end execution
of `q1ThresholdShiftDAG b` mapping the `(b + 6)`-bit two's-complement register
`q1TwoComplementReg x b` onto the G42 threshold register `q1SignedThresholdReg x b`.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators
set_option autoImplicit false

private theorem dag_snoc_val {m n : ℕ} (g : BooleanDAG m n)
    (node : BooleanNode (m + n)) (x : Reg m) (j : Fin (m + (n + 1))) :
    booleanDAGValue (g.snoc node) x j =
      if hj : j.val < m + n then booleanDAGValue g x ⟨j.val, hj⟩
      else booleanNodeValue node (booleanDAGValue g x) := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [booleanDAGValue]
  · simp [booleanDAGValue]

/-- Round-trip of `booleanWordLSBFromNat` and exact `(w + 1)`-to-`w` modular decomposition. -/
theorem boolean_word_lsb_from_nat_and_castSucc (w n : ℕ) (u : Reg (w + 1)) :
    booleanWordLSBValue w (booleanWordLSBFromNat w n) = n % 2 ^ w ∧
      booleanWordLSBValue (w + 1) u =
        booleanWordLSBValue w (fun j => u j.castSucc) +
          (if u (Fin.last w) then 1 else 0) * 2 ^ w ∧
      booleanWordLSBValue w (fun j => u j.castSucc) =
        (booleanWordLSBValue (w + 1) u) % 2 ^ w := by
  have h1 : booleanWordLSBValue w (booleanWordLSBFromNat w n) = n % 2 ^ w := by
    unfold booleanWordLSBValue booleanWordLSBFromNat
    have hrev : (fun j : Fin w =>
        (bitVecEquiv w).symm ⟨n % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩
          (Fin.rev (Fin.rev j))) =
        (bitVecEquiv w).symm ⟨n % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩ := by
      funext j
      rw [Fin.rev_rev]
    rw [hrev, Equiv.apply_symm_apply]
  have h2 : booleanWordLSBValue (w + 1) u =
      booleanWordLSBValue w (fun j => u j.castSucc) +
        (if u (Fin.last w) then 1 else 0) * 2 ^ w := by
    rw [boolean_word_lsb_value, boolean_word_lsb_value, Fin.sum_univ_castSucc]
    rfl
  refine ⟨h1, h2, ?_⟩
  have hlt : booleanWordLSBValue w (fun j => u j.castSucc) < 2 ^ w :=
    (bitVecEquiv w _).isLt
  rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

private theorem const_prefix_value (w : ℕ) (c : Reg w) (k : ℕ) (hk : k ≤ w)
    (x₀ : Reg 0) (i : ℕ) (hi : i < k) :
    booleanDAGValue (booleanWordConstPrefix w c k hk) x₀ ⟨i, by omega⟩ =
      c ⟨i, by omega⟩ := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hik : i < k
    · have hlt : (⟨i, by omega⟩ : Fin (0 + (k + 1))).val < 0 + k := by
        change i < 0 + k; omega
      rw [booleanWordConstPrefix, dag_snoc_val, dif_pos hlt]
      exact ih (by omega) hik
    · have heq : i = k := by omega
      subst heq
      have hnlt : ¬ (⟨i, by omega⟩ : Fin (0 + (i + 1))).val < 0 + i := by
        change ¬ i < 0 + i; omega
      rw [booleanWordConstPrefix, dag_snoc_val, dif_neg hnlt, booleanNodeValue]

/-- Every wire of `booleanWordConstDAG w c` evaluates to the corresponding bit of `c`. -/
theorem boolean_word_const_dag_value (w : ℕ) (c : Reg w) (x₀ : Reg 0) (i : Fin w) :
    booleanDAGValue (booleanWordConstDAG w c) x₀ ⟨i.val, by omega⟩ = c i :=
  const_prefix_value w c w (Nat.le_refl w) x₀ i.val i.isLt

/-- Splicing `w` constant nodes and a `w`-bit ripple adder onto `base` computes `a + c`. -/
theorem boolean_dag_const_adder {M K : ℕ} (base : BooleanDAG M K) (w : ℕ)
    (aWires : Fin w → Fin (M + K)) (c : Reg w) (x : Reg M) (y : Reg (w + 1)) :
    let G := booleanDAGConstAdder base w aWires c
    let S := booleanDAGConstAdderSelect M K w aWires
    let aVal : Reg w := fun i => booleanDAGValue base x (aWires i)
    (∀ j : Fin (w + 1), booleanDAGValue G x (S j) = booleanWordAdderResult w aVal c j) ∧
      booleanWordLSBValue (w + 1) (fun j => booleanDAGValue G x (S j)) =
        booleanWordLSBValue w aVal + booleanWordLSBValue w c ∧
      booleanWordLSBValue w (fun j => booleanDAGValue G x (S j.castSucc)) =
        (booleanWordLSBValue w aVal + booleanWordLSBValue w c) % 2 ^ w ∧
      Run (1 : Matrix (Reg (M + ((K + w) + (5 * w + 1)) + (w + 1)))
          (Reg (M + ((K + w) + (5 * w + 1)) + (w + 1))) ℂ)
        (reflectionCompile (booleanDAGSteps G S))
        (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M ((K + w) + (5 * w + 1)) (w + 1) x y)) =
        Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M ((K + w) + (5 * w + 1)) (w + 1) x
          (fun j => y j ^^ booleanWordAdderResult w aVal c j)) ∧
      reflectionLegal (booleanDAGSteps G S) ∧
      (booleanDAGSteps G S).length ≤ 30 * K + 181 * w + 31 ∧
      QueryCount (reflectionCompile (booleanDAGSteps G S)) = 0 ∧
      GateCount (reflectionCompile (booleanDAGSteps G S)) = (booleanDAGSteps G S).length := by
  dsimp only
  let baseC := booleanDAGSplice base Fin.elim0 (booleanWordConstDAG w c)
  let aVal : Reg w := fun i => booleanDAGValue base x (aWires i)
  have ha : (fun i : Fin w => booleanDAGValue baseC x (booleanDAGPriorWires w aWires i)) =
      aVal := by
    funext i
    exact boolean_dag_splice_old base Fin.elim0 (booleanWordConstDAG w c) x (aWires i)
  have hc : (fun i : Fin w => booleanDAGValue baseC x (booleanDAGConstWires M K w i)) = c := by
    funext i
    rw [booleanDAGConstWires,
      (boolean_dag_splice_value base Fin.elim0 (booleanWordConstDAG w c) x).1]
    exact boolean_word_const_dag_value w c _ i
  have hadd := boolean_dag_splice_adder baseC w
    (booleanDAGPriorWires w aWires) (booleanDAGConstWires M K w) x y
  dsimp only at hadd
  rw [ha, hc] at hadd
  have hmod := (boolean_word_lsb_from_nat_and_castSucc w 0
    (fun j => booleanDAGValue (booleanDAGConstAdder base w aWires c) x
      (booleanDAGConstAdderSelect M K w aWires j))).2.2
  have hsum : booleanWordLSBValue (w + 1)
      (fun j => booleanDAGValue (booleanDAGConstAdder base w aWires c) x
        (booleanDAGConstAdderSelect M K w aWires j)) =
      booleanWordLSBValue w aVal + booleanWordLSBValue w c := hadd.2.1
  refine ⟨hadd.1, hsum, ?_, hadd.2.2.1, hadd.2.2.2.1, ?_, hadd.2.2.2.2.2.1,
    hadd.2.2.2.2.2.2⟩
  · rw [hmod, hsum]
  · have hlen := hadd.2.2.2.2.1
    change (booleanDAGSteps (booleanDAGConstAdder base w aWires c)
      (booleanDAGConstAdderSelect M K w aWires)).length ≤ _ at hlen ⊢
    omega

/-- Unsigned LSB value of `q1ThresholdOffsetReg b` and modular sum with `q1TwoComplementReg x b`. -/
theorem q1_threshold_offset_and_twos_complement (x : ℤ) (b : ℕ)
    (hx_lo : -((32 : ℤ) * (2 : ℤ) ^ b) ≤ x)
    (hx_hi : x < (32 : ℤ) * (2 : ℤ) ^ b) :
    booleanWordLSBValue (b + 6) (q1ThresholdOffsetReg b) = 2 ^ (b + 5) ∧
      (booleanWordLSBValue (b + 6) (q1TwoComplementReg x b) +
        booleanWordLSBValue (b + 6) (q1ThresholdOffsetReg b)) % 2 ^ (b + 6) =
        (q1SignedThresholdNatScan x b).value := by
  have hoff : booleanWordLSBValue (b + 6) (q1ThresholdOffsetReg b) = 2 ^ (b + 5) := by
    rw [boolean_word_lsb_value]
    have hsum : (∑ i : Fin (b + 6),
        (if q1ThresholdOffsetReg b i then 1 else 0) * 2 ^ i.val) =
        ∑ i : Fin (b + 6), if i = Fin.last (b + 5) then 2 ^ i.val else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold q1ThresholdOffsetReg
      by_cases hi : i.val = b + 5
      · have hfin : i = Fin.last (b + 5) := Fin.ext hi
        simp [hfin]
      · have hfin : i ≠ Fin.last (b + 5) := fun h => hi (congrArg Fin.val h)
        simp [hi, hfin]
    rw [hsum, Finset.sum_ite_eq' Finset.univ (Fin.last (b + 5))]
    simp
  refine ⟨hoff, ?_⟩
  have hT := q1_signed_threshold_scan x b hx_lo hx_hi
  have htwos : booleanWordLSBValue (b + 6) (q1TwoComplementReg x b) =
      (x + (2 : ℤ) ^ (b + 6)).toNat % 2 ^ (b + 6) :=
    (boolean_word_lsb_from_nat_and_castSucc (b + 6) (x + (2 : ℤ) ^ (b + 6)).toNat
      (ZeroStr (b + 7))).1
  have hpow5 : (2 : ℤ) ^ (b + 5) = (32 : ℤ) * (2 : ℤ) ^ b := by rw [pow_add]; ring
  have hpow6 : (2 : ℤ) ^ (b + 6) = (2 : ℤ) ^ (b + 5) + (2 : ℤ) ^ (b + 5) := by
    rw [pow_add, pow_add]; ring
  have hsplit_nat : (x + (2 : ℤ) ^ (b + 6)).toNat =
      (q1SignedThresholdNatScan x b).value + 2 ^ (b + 5) := by
    have hZ : ((x + (2 : ℤ) ^ (b + 6)).toNat : ℤ) =
        (((q1SignedThresholdNatScan x b).value + 2 ^ (b + 5) : ℕ) : ℤ) := by
      have hnonneg : 0 ≤ x + (2 : ℤ) ^ (b + 6) := by omega
      rw [Int.toNat_of_nonneg hnonneg]
      push_cast
      rw [hT.2.1]
      omega
    exact Int.ofNat_inj.mp hZ
  have hpow6_nat : 2 ^ (b + 5) + 2 ^ (b + 5) = 1 * 2 ^ (b + 6) := by
    rw [pow_add, pow_add]; ring
  rw [htwos, hoff, Nat.mod_add_mod, hsplit_nat, Nat.add_assoc, hpow6_nat,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hT.2.2.1]

/-- Complete execution of `q1ThresholdShiftDAG b` producing `q1SignedThresholdReg x b`. -/
theorem q1_threshold_shift_dag_execution (x : ℤ) (b : ℕ)
    (hx_lo : -((32 : ℤ) * (2 : ℤ) ^ b) ≤ x)
    (hx_hi : x < (32 : ℤ) * (2 : ℤ) ^ b) (y : Reg (b + 6)) :
    let G := q1ThresholdShiftDAG b
    let S := q1ThresholdShiftMSBSelect b
    let xReg := q1TwoComplementReg x b
    let mReg := q1SignedThresholdReg x b
    (fun j : Fin (b + 6) => booleanDAGValue G xReg (S j)) = mReg ∧
      booleanDAGOutput G S xReg (ZeroStr (b + 6)) = mReg ∧
      Run (1 : Matrix (Reg ((b + 6) + ((0 + (b + 6)) + (5 * (b + 6) + 1)) + (b + 6)))
          (Reg ((b + 6) + ((0 + (b + 6)) + (5 * (b + 6) + 1)) + (b + 6))) ℂ)
        (reflectionCompile (booleanDAGSteps G S))
        (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (b + 6) ((0 + (b + 6)) + (5 * (b + 6) + 1)) (b + 6) xReg y)) =
        Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (b + 6) ((0 + (b + 6)) + (5 * (b + 6) + 1)) (b + 6) xReg
          (fun j => y j ^^ mReg j)) ∧
      reflectionLegal (booleanDAGSteps G S) ∧
      (booleanDAGSteps G S).length ≤ 181 * (b + 6) + 30 ∧
      QueryCount (reflectionCompile (booleanDAGSteps G S)) = 0 ∧
      GateCount (reflectionCompile (booleanDAGSteps G S)) = (booleanDAGSteps G S).length := by
  dsimp only
  let G := q1ThresholdShiftDAG b
  let S := q1ThresholdShiftMSBSelect b
  let xReg := q1TwoComplementReg x b
  let mReg := q1SignedThresholdReg x b
  have hadd := boolean_dag_const_adder (.nil : BooleanDAG (b + 6) 0) (b + 6)
    (fun i => ⟨i.val, by omega⟩) (q1ThresholdOffsetReg b) xReg (ZeroStr (b + 7))
  have hinp : (fun i : Fin (b + 6) =>
      booleanDAGValue (.nil : BooleanDAG (b + 6) 0) xReg ⟨i.val, by omega⟩) = xReg := rfl
  have hmod : booleanWordLSBValue (b + 6)
      (fun j => booleanDAGValue G xReg
        (booleanDAGConstAdderSelect (b + 6) 0 (b + 6)
          (fun i => ⟨i.val, by omega⟩) j.castSucc)) =
      (q1SignedThresholdNatScan x b).value := by
    have h0 := hadd.2.2.1
    rw [hinp, (q1_threshold_offset_and_twos_complement x b hx_lo hx_hi).2] at h0
    exact h0
  have hT := q1_signed_threshold_scan x b hx_lo hx_hi
  have hreg_eq : (fun j : Fin (b + 6) => booleanDAGValue G xReg (S j)) = mReg := by
    apply (bitVecEquiv (b + 6)).injective
    apply Fin.ext
    have hrev : (fun j : Fin (b + 6) =>
        booleanDAGValue G xReg
          (booleanDAGConstAdderSelect (b + 6) 0 (b + 6)
            (fun i => ⟨i.val, by omega⟩) (Fin.rev j).castSucc)) =
        fun j : Fin (b + 6) => booleanDAGValue G xReg (S j) := rfl
    change (bitVecEquiv (b + 6) (fun j => booleanDAGValue G xReg (S j))).val =
      (bitVecEquiv (b + 6) mReg).val
    rw [← hrev]
    change booleanWordLSBValue (b + 6)
      (fun j => booleanDAGValue G xReg
        (booleanDAGConstAdderSelect (b + 6) 0 (b + 6)
          (fun i => ⟨i.val, by omega⟩) j.castSucc)) = _
    rw [hmod, hT.2.2.2.2.1]
  have hout0 : booleanDAGOutput G S xReg (ZeroStr (b + 6)) = mReg := by
    funext j
    unfold booleanDAGOutput ZeroStr
    rw [Bool.false_xor, ← hreg_eq]
  have hout : booleanDAGOutput G S xReg y = fun j => y j ^^ mReg j := by
    funext j
    unfold booleanDAGOutput
    rw [← hreg_eq]
  have hres := boolean_dag_resources G S
  refine ⟨hreg_eq, hout0, ?_, hres.1, ?_, hres.2.2.1, hres.2.2.2⟩
  · rw [← hout]
    exact boolean_dag_basis G S xReg y
  · have hlen := hres.2.1
    change (booleanDAGSteps (q1ThresholdShiftDAG b)
      (q1ThresholdShiftMSBSelect b)).length ≤ _ at hlen ⊢
    omega

end QuantumAlgorithmResearch.RitzQuantumAccess
