import QuantumAlgorithmResearch.QuantumMaxCutConstructive.CayleyPhaseResourceEnvelope
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCandidateMatrixResources
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Full actual matrix fees with independent coordinate, precision and growth
bounds. At the original certified Pell precision the resulting expression
depends only on q and fixed machine constants, using fixed natural powers.
This theorem still receives the actual denominator and precision input words.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.CandidateMatrixResourceEnvelope

def phaseBound (Q L E : ℕ) : ℕ :=
  (4 * (RedundantCayley.piBudget L + 7 * Q + L + 9) + 1) * E
def width (Q L E : ℕ) : ℕ := 2000 * (phaseBound Q L E + 4 * Q + L + 10)
def phaseFee (D K H J G C Q L E : ℕ) : ℕ :=
  C * CayleyPhaseResourceEnvelope.closedBound D K H J G (2 * Q) L E
def sourceBound (D K H J G C Q L E : ℕ) : ℕ :=
  let W := width Q L E
  let B := phaseBound Q L E
  1000000 * (1 + W) ^ 2 + 3 * Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget W (phaseFee D K H J G C Q L E) +
    PaidCandidateMatrixProducts.sizeBudget B + PaidCandidateMatrixAssembly.sizeBudget (2 * B + 1) + 1
def closedBound (D K H J G C Q L E : ℕ) : ℕ :=
  42 * (1 + width Q L E) ^ 2 + sourceBound D K H J G C Q L E +
    Fintype.card PaidCandidateMatrixSource.Slot *
      ((width Q L E + sourceBound D K H J G C Q L E) ^ 2 +
        3 * (width Q L E + sourceBound D K H J G C Q L E) + 3) + 2

theorem phaseBound_bound {q r s t d Q L E : ℕ}
    (hq : q ≤ Q) (hr : r ≤ Q) (hs : s ≤ Q) (ht : t ≤ Q)
    (hd : d ≤ L) (he : 8 ^ (d + 3) ≤ E) :
    CandidateMatrixData.phaseBound q r s t d ≤ phaseBound Q L E := by
  have hp := CayleyInitResourceMonotonicity.piBudget_mono hd
  have hb : CandidateMatrixData.initialBound q r s t d ≤
      4 * (RedundantCayley.piBudget L + 7 * Q + L + 9) := by
    unfold CandidateMatrixData.initialBound
    omega
  unfold CandidateMatrixData.phaseBound phaseBound
  gcongr

theorem width_bound {q r s t d Q L E : ℕ}
    (hq : q ≤ Q) (hr : r ≤ Q) (hs : s ≤ Q) (ht : t ≤ Q)
    (hd : d ≤ L) (he : 8 ^ (d + 3) ≤ E) :
    CandidateMatrixData.width q r s t d ≤ width Q L E := by
  have hb := phaseBound_bound hq hr hs ht hd he
  unfold CandidateMatrixData.width width
  omega

theorem phaseFee_bound (D K H J G C : ℕ) {q r s t d Q L E : ℕ}
    (hq : q ≤ Q) (hr : r ≤ Q) (hs : s ≤ Q) (ht : t ≤ Q)
    (hd : d ≤ L) (he : 8 ^ (d + 3) ≤ E) (i : Fin 3) :
    PaidCandidateMatrixSource.phaseTime D K H J G C q r s t d i ≤ phaseFee D K H J G C Q L E := by
  have hq' : q ≤ 2 * Q := by omega
  have hf : CandidateMatrixData.firstIndex r s t i ≤ 2 * Q := by
    fin_cases i <;> simp [CandidateMatrixData.firstIndex] <;> omega
  have hh : CandidateMatrixData.secondIndex t i ≤ 2 * Q := by
    fin_cases i <;> simp [CandidateMatrixData.secondIndex] <;> omega
  exact Nat.mul_le_mul_left C (CayleyPhaseResourceEnvelope.sizeBudget_bound D K H J G hq' hf hh hd he)

theorem sourceSize_bound (D K H J G C : ℕ) {q r s t d Q L E : ℕ}
    (hq : q ≤ Q) (hr : r ≤ Q) (hs : s ≤ Q) (ht : t ≤ Q)
    (hd : d ≤ L) (he : 8 ^ (d + 3) ≤ E) :
    PaidCandidateMatrixResources.sourceSize D K H J G C q r s t d ≤ sourceBound D K H J G C Q L E := by
  have hb := phaseBound_bound hq hr hs ht hd he
  have hw := width_bound hq hr hs ht hd he
  have hc (i : Fin 3) : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (CandidateMatrixData.width q r s t d)
      (PaidCandidateMatrixSource.phaseTime D K H J G C q r s t d i) ≤
      Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (width Q L E) (phaseFee D K H J G C Q L E) := by
    have hp := phaseFee_bound D K H J G C hq hr hs ht hd he i
    unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
    gcongr
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have hf : 1000000 * (1 + CandidateMatrixData.width q r s t d) ^ 2 ≤
      1000000 * (1 + width Q L E) ^ 2 := by gcongr
  have hp : PaidCandidateMatrixProducts.sizeBudget (CandidateMatrixData.phaseBound q r s t d) ≤
      PaidCandidateMatrixProducts.sizeBudget (phaseBound Q L E) := by
    unfold PaidCandidateMatrixProducts.sizeBudget
    gcongr
  have ha : PaidCandidateMatrixAssembly.sizeBudget (2 * CandidateMatrixData.phaseBound q r s t d + 1) ≤
      PaidCandidateMatrixAssembly.sizeBudget (2 * phaseBound Q L E + 1) := by
    unfold PaidCandidateMatrixAssembly.sizeBudget
    gcongr
  dsimp only [PaidCandidateMatrixResources.sourceSize, sourceBound]
  omega

theorem sizeBudget_bound (D K H J G C : ℕ) {q r s t d Q L E : ℕ}
    (hq : q ≤ Q) (hr : r ≤ Q) (hs : s ≤ Q) (ht : t ≤ Q)
    (hd : d ≤ L) (he : 8 ^ (d + 3) ≤ E) :
    PaidCandidateMatrixResources.sizeBudget D K H J G C q r s t d ≤ closedBound D K H J G C Q L E := by
  have hw := width_bound hq hr hs ht hd he
  have hS := sourceSize_bound D K H J G C hq hr hs ht hd he
  unfold PaidCandidateMatrixResources.sizeBudget PaidCandidateMatrixResources.scratchWidth closedBound
  gcongr

def precisionBound (q : ℕ) : ℕ := 36000 * q ^ 2
def growthBound (q : ℕ) : ℕ := 512 * (36000 * q ^ 2) ^ 3
def qBudget (D K H J G C q : ℕ) : ℕ :=
  closedBound D K H J G C q (precisionBound q) (growthBound q)

theorem pell_precision_bounds (k : ℕ) :
    PellGridTable.tablePrecision k ≤ precisionBound (PellGateParameters.denominator k) ∧
    8 ^ (PellGridTable.tablePrecision k + 3) ≤ growthBound (PellGateParameters.denominator k) := by
  let d := PellGridTable.tablePrecision k
  let q := PellGateParameters.denominator k
  have hp := (PellGridTable.tablePrecision_scale k).2
  have hd : d ≤ 36000 * q ^ 2 := (Nat.lt_two_pow_self (n := d)).le.trans hp.le
  refine ⟨hd, ?_⟩
  have he : (8 : ℕ) ^ d = (2 ^ d) ^ 3 := by
    change (2 ^ 3) ^ d = (2 ^ d) ^ 3
    rw [← pow_mul, Nat.mul_comm 3 d, pow_mul]
  change (8 : ℕ) ^ (d + 3) ≤ 512 * (36000 * q ^ 2) ^ 3
  calc
    _ = 512 * (2 ^ d) ^ 3 := by rw [pow_add, he]; ring
    _ ≤ _ := Nat.mul_le_mul_left 512 (Nat.pow_le_pow_left hp.le 3)

/-- The same actual matrix machine receives certified-precision input and is
charged by a q-only expression. This does not produce the q/d input words. -/
theorem raw_certified_matrix_qBudget :
    ∃ (states D K H J G C coef : ℕ) (M : TM0.Machine Symbol (Fin (states + 1))),
      0 < D ∧ 0 < K ∧ 0 < H ∧ 0 < J ∧ 0 < G ∧ 0 < C ∧ 0 < coef ∧
      ∀ (k : ℕ) (i : PellRationalSelection.Triple k),
        Runs M (CandidateMatrixData.originalInput (PellGateParameters.denominator k)
            i.1 i.2.1 i.2.2 (PellGridTable.tablePrecision k))
          (GaussianCodec.encode (RedundantGridTable.certifiedTable k i 0 0) ++
            GaussianCodec.encode (RedundantGridTable.certifiedTable k i 0 1) ++
            GaussianCodec.encode (RedundantGridTable.certifiedTable k i 1 0) ++
            GaussianCodec.encode (RedundantGridTable.certifiedTable k i 1 1))
          (coef * qBudget D K H J G C (PellGateParameters.denominator k))
          (coef * qBudget D K H J G C (PellGateParameters.denominator k)) := by
  obtain ⟨states, D, K, H, J, G, C, coef, M, hD, hK, hH, hJ, hG, hC, hc, hM⟩ :=
    PaidCandidateMatrixResources.raw_certified_matrix
  refine ⟨states, D, K, H, J, G, C, coef, M, hD, hK, hH, hJ, hG, hC, hc, ?_⟩
  intro k i
  obtain ⟨hd, he⟩ := pell_precision_bounds k
  have hr := i.1.isLt.le
  have hs := i.2.1.isLt.le
  have ht := i.2.2.isLt.le
  have hb := Nat.mul_le_mul_left coef (sizeBudget_bound D K H J G C le_rfl hr hs ht hd he)
  exact runs_mono (hM k i) hb hb

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.CandidateMatrixResourceEnvelope
