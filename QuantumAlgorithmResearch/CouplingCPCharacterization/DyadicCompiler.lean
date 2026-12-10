import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicCompilerLayout
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # The default dense compiler has no supplied layout certificate

Actual request membership bounds the target bit. The canonical allocation
then discharges every separation/work premise of the whole-word endpoint.
The comparison remains the explicit ideal product, not yet a row isometry.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Matrix
open scoped Classical Matrix.Norms.L2Operator Kronecker

theorem rowPrefixSchedule_bit_lt (row : List ℚ) (s bit pref : ℕ) (p : ℚ)
    (h : (bit,pref,p) ∈ rowPrefixSchedule row s) : bit < s := by
  simp only [rowPrefixSchedule, List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨level,hl,j,_,hj⟩ := h
  have hl' := List.mem_range.mp hl
  cases hr : prefixRequest row (s-level-1) j with
  | none => simp [hr] at hj
  | some r =>
    simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
    rcases hj with ⟨rfl,rfl,rfl⟩
    omega

theorem reversePrefixSchedule_bit_lt {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (a : Fin n) (bit pref : ℕ) (p : ℚ) (h : (a,bit,pref,p) ∈ reversePrefixSchedule P π) :
    bit < rowAddressBits n := by
  simp only [reversePrefixSchedule, List.mem_flatMap, List.mem_map] at h
  obtain ⟨b,_,⟨i,j,r⟩,hr,he⟩ := h
  simp only [Prod.mk.injEq] at he
  rcases he with ⟨rfl,rfl,rfl,rfl⟩
  exact rowPrefixSchedule_bit_lt _ _ _ _ _ hr

def compilerRequests {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ) (q : ℕ) :
    List (RowRotationRequest (compilerWidth (rowAddressBits n) q)) :=
  reverseRowRequests P π (compilerOld (rowAddressBits n) q) (compilerOutput (rowAddressBits n) q)

theorem compilerRequests_layout {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ) (q : ℕ)
    (r : RowRotationRequest (compilerWidth (rowAddressBits n) q)) (hr : r ∈ compilerRequests P π q) :
    RowRequestLayout (compilerLabel (rowAddressBits n) q) (compilerControl (rowAddressBits n) q)
      (compilerExtra (rowAddressBits n) q) (compilerFlag (rowAddressBits n) q)
      (compilerWork (rowAddressBits n) q) r := by
  obtain ⟨⟨a,bit,pref,p⟩,hm,rfl⟩ := List.mem_map.mp hr
  have hb := reversePrefixSchedule_bit_lt P π a bit pref p hm
  refine ⟨compiler_body_nodup _ _ _ hb,compiler_test_nodup _ _ _,?_⟩
  change (compilerOld (rowAddressBits n) q ++ compilerHigh (rowAddressBits n) q bit).length-1 ≤
    (compilerWork (rowAddressBits n) q).length
  simp only [List.length_append, compilerOld_length, compilerHigh, List.length_map,
    List.length_drop, List.length_range, compilerWork_length]
  have h := Nat.le_max_right q (2*rowAddressBits n)
  omega

/-- The totalized Nat wire never wraps on an actual emitted request, and
its target is outside the actual pattern control list. -/
theorem compilerRequests_target {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ) (q : ℕ)
    (r : RowRotationRequest (compilerWidth (rowAddressBits n) q)) (hr : r ∈ compilerRequests P π q) :
    ∃ bit < rowAddressBits n, r.target.val = rowAddressBits n+bit ∧ r.target ∉ r.controls := by
  obtain ⟨⟨a,bit,pref,p⟩,hm,rfl⟩ := List.mem_map.mp hr
  have hb := reversePrefixSchedule_bit_lt P π a bit pref p hm
  exact ⟨bit,hb,compilerOutput_val _ _ _ hb,compilerTarget_not_controls _ _ _ hb⟩

def denseCompilerWidth (n precision : ℕ) : ℕ :=
  compilerWidth (rowAddressBits n) (rowSelectorBits n precision)

def denseCompilerCode {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (precision : ℕ) : List FiniteGateCode :=
  let s := rowAddressBits n
  let q := rowSelectorBits n precision
  rowScheduleCode (compilerLabel s q) (compilerControl s q) (compilerExtra s q) (compilerFlag s q)
    (compilerWork s q) (compilerRequests P π q)

def denseCompilerCost {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (precision : ℕ) : ℕ :=
  let s := rowAddressBits n
  let q := rowSelectorBits n precision
  rowScheduleCost (compilerLabel s q) (compilerFlag s q) (compilerWork s q) (compilerRequests P π q)

noncomputable def denseCompilerIdeal {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (precision : ℕ) : Matrix (Reg (denseCompilerWidth n precision)) (Reg (denseCompilerWidth n precision)) ℂ :=
  rowScheduleIdeal (compilerControl (rowAddressBits n) (rowSelectorBits n precision))
    (compilerWork (rowAddressBits n) (rowSelectorBits n precision))
    (compilerRequests P π (rowSelectorBits n precision))

theorem denseCompilerWidth_bound (n precision : ℕ) :
    denseCompilerWidth n precision ≤ 4*rowAddressBits n+2*rowSelectorBits n precision+3 := by
  unfold denseCompilerWidth compilerWidth
  have h := max_le (show rowSelectorBits n precision ≤ rowSelectorBits n precision+2*rowAddressBits n by omega)
    (show 2*rowAddressBits n ≤ rowSelectorBits n precision+2*rowAddressBits n by omega)
  omega

/-- The actual default allocation, word, fees and full-output/reference
approximation, with no external wire/layout/work certificate. -/
theorem denseCompiler_endpoint {R : Type*} [Fintype R] [DecidableEq R] {n : ℕ}
    (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ) (hP : ∀ a x, 0 ≤ P a x) (hπ : ∀ x, 0 < π x)
    (precision : ℕ) :
    let s := rowAddressBits n
    let q := rowSelectorBits n precision
    finiteWordLegal (denseCompilerWidth n precision) (denseCompilerCode P π precision) = true ∧
    finiteCodeWordMatrix (denseCompilerWidth n precision) (denseCompilerCode P π precision) ∈
      Matrix.unitaryGroup (Reg (denseCompilerWidth n precision)) ℂ ∧
    QueryCount (finiteCodeCircuit (denseCompilerWidth n precision) (denseCompilerCode P π precision)) = 0 ∧
    GateCount (finiteCodeCircuit (denseCompilerWidth n precision) (denseCompilerCode P π precision)) =
      denseCompilerCost P π precision ∧
    denseCompilerCost P π precision ≤ rowRotationSlots n *
      (2*(32*(2*s)+1)+17*(36*q*(32*q+1)+134*q+186)) ∧
    ‖(workColumns (compilerFlag s q) (compilerWork s q)
      (finiteCodeWordMatrix (denseCompilerWidth n precision) (denseCompilerCode P π precision) -
        denseCompilerIdeal P π precision) * workZeroProjector (compilerLabel s q) (compilerFlag s q)
        (compilerWork s q) * workExtraProjector (compilerFlag s q) (compilerWork s q) (compilerExtra s q)) ⊗ₖ
      (1 : Matrix R R ℂ)‖ ≤ 1/((2^precision : ℕ) : ℝ) := by
  dsimp only
  let s := rowAddressBits n
  let q := rowSelectorBits n precision
  have hl := compilerRequests_layout P π q
  have hw : q-1 ≤ (compilerWork s q).length := by
    rw [compilerWork_length]; have h := Nat.le_max_left q (2*s); omega
  have hv := reverseRowRequests_valid P π hP hπ (compilerOld s q) (compilerOutput s q)
    (compilerLabel s q) (compilerControl s q) (compilerExtra s q) (compilerFlag s q) (compilerWork s q) hl
  have hlegal := rowScheduleCode_legal (rowSelectorBits_ge_two n precision) (compilerLabel s q)
    (compilerLabel_injective s q) (compilerControl s q) (compilerExtra s q) (compilerFlag s q)
    (compilerWork s q) (compilerRequests P π q) hw hv
  have hgate := reverseRowCode_gate_bound P π (compilerOld s q) (compilerOutput s q) (compilerLabel s q)
    (compilerControl s q) (compilerExtra s q) (compilerFlag s q) (compilerWork s q)
    (by simp [s]) hw (fun r hr => by
      have h : r.controls.length-1 ≤ (compilerWork s q).length := (hl r hr).2.2
      omega)
  exact ⟨hlegal,(finite_code_word_determinant_invariant _ _ hlegal).1,
    (finiteCodeCircuit_counts _ _).1,hgate.1,hgate.2,
    reverseRow_physical_reference_error P π hP hπ precision (compilerLabel s q)
      (compilerLabel_injective s q) (compilerOld s q) (compilerOutput s q) (compilerControl s q)
      (compilerExtra s q) (compilerFlag s q) (compilerWork s q) hw hl⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
