import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellRationalSelection
import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter

/-! A fixed physical emitter enumerates the Pell index order.

The input already contains the fixed Plan and a supplied binary denominator q.
The emitter executes all three runtime loops and both signs, with their full
expanded work charged. Producing q from k and packaging this input are separate
obligations; this program does not produce candidate coordinates.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellIndexEnumeration

def encodeNatural (r s t : ℕ) (sign : Bool) : Bits :=
  natBits r ++ natBits s ++ natBits t ++ natBits (if sign then 1 else 0)

def recordPlan (sign : Bool) : Plan :=
  .append (.emitNat (.counter 2))
    (.append (.emitNat (.counter 1))
      (.append (.emitNat (.counter 0)) (.emitNat (.literal (if sign then 1 else 0)))))

def body : Plan := .append (recordPlan false) (recordPlan true)
def plan : Plan :=
  .repeat (.parameter 0) (.repeat (.parameter 0) (.repeat (.parameter 0) body))
def input (q : ℕ) : Bits := emitterInput plan [q.bits] 0
def naturalOutput (q : ℕ) : Bits :=
  (List.range q).flatMap fun r =>
    (List.range q).flatMap fun s =>
      (List.range q).flatMap fun t => encodeNatural r s t false ++ encodeNatural r s t true
def encodeIndex {k : ℕ} (i : PellRationalSelection.Index k) : Bits :=
  encodeNatural i.1.1.val i.1.2.1.val i.1.2.2.val i.2

theorem emit_eq_naturalOutput (q : ℕ) : emit [q.bits] 0 [] plan = naturalOutput q := by
  simp [plan, body, recordPlan, emit, value, naturalOutput, encodeNatural,
    binaryValue_bits, List.append_assoc]

private theorem fin_output (q : ℕ) :
    (List.finRange q).flatMap (fun r =>
      (List.finRange q).flatMap fun s =>
        (List.finRange q).flatMap fun t =>
          encodeNatural r.val s.val t.val false ++ encodeNatural r.val s.val t.val true) =
      naturalOutput q := by
  simp only [naturalOutput, ← List.map_coe_finRange_eq_range (n := q),
    List.flatMap_map]

theorem indices_output (k : ℕ) :
    (PellRationalSelection.indices k).flatMap encodeIndex =
      naturalOutput (PellGateParameters.denominator k) := by
  simpa only [PellRationalSelection.indices, List.flatMap_assoc,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, encodeIndex] using
    fin_output (PellGateParameters.denominator k)

private theorem natCodec_length {n q : ℕ} (h : n ≤ q) : (natBits n).length ≤ 2 * q + 1 := by
  rw [natBits_length]
  have hn := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le n
  omega

private theorem sum_map_le {α : Type} (xs : List α) (f : α → ℕ) (cap : ℕ)
    (h : ∀ a ∈ xs, f a ≤ cap) : (xs.map f).sum ≤ xs.length * cap := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (by intro b hb; exact h b (by simp [hb]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.add_mul]
    omega

private theorem flatMap_length_le {α β : Type} (xs : List α) (f : α → List β) (cap : ℕ)
    (h : ∀ a ∈ xs, (f a).length ≤ cap) : (xs.flatMap f).length ≤ xs.length * cap := by
  simpa only [List.length_flatMap] using sum_map_le xs (fun a => (f a).length) cap h

private theorem fold_work_le {α : Type} (xs : List α) (f : α → ℕ) (cap : ℕ)
    (h : ∀ a ∈ xs, f a ≤ cap) (start : ℕ) :
    xs.foldl (fun acc a => acc + f a) start ≤ start + xs.length * cap := by
  induction xs generalizing start with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (by intro b hb; exact h b (by simp [hb])) (start + f a)
    simp only [List.foldl_cons, List.length_cons]
    rw [Nat.add_mul]
    omega

private theorem repeat_work_le (params : List Bits) (k : ℕ) (cs : List ℕ)
    (bound : Scalar) (p : Plan) (n cap : ℕ) (hn : value params k cs bound = n)
    (h : ∀ i < n, work params k (i :: cs) p ≤ cap) :
    work params k cs (.repeat bound p) ≤ 1 + n * cap := by
  have hf := fold_work_le (List.range n) (fun i => work params k (i :: cs) p) cap
    (by intro i hi; exact h i (List.mem_range.mp hi)) 0
  simp only [work, hn]
  simpa only [List.length_range, Nat.zero_add] using Nat.add_le_add_left hf 1

private theorem body_work (q r s t : ℕ) :
    work [q.bits] 0 [t, s, r] body =
      2 * ((natBits r).length + (natBits s).length + (natBits t).length) + 19 := by
  simp [body, recordPlan, work, value, natBits]
  omega

theorem work_bound (q : ℕ) :
    work [q.bits] 0 [] plan ≤ 1 + q + q ^ 2 + q ^ 3 * (12 * q + 25) := by
  have hb (r s t : ℕ) (hr : r < q) (hs : s < q) (ht : t < q) :
      work [q.bits] 0 [t, s, r] body ≤ 12 * q + 25 := by
    rw [body_work]
    have h₁ := natCodec_length hr.le
    have h₂ := natCodec_length hs.le
    have h₃ := natCodec_length ht.le
    omega
  have hinner (r s : ℕ) (hr : r < q) (hs : s < q) :
      work [q.bits] 0 [s, r] (.repeat (.parameter 0) body) ≤ 1 + q * (12 * q + 25) :=
    repeat_work_le [q.bits] 0 [s, r] (.parameter 0) body q (12 * q + 25)
      (by simp [value, binaryValue_bits]) (fun t ht => hb r s t hr hs ht)
  have hmiddle (r : ℕ) (hr : r < q) :
      work [q.bits] 0 [r] (.repeat (.parameter 0) (.repeat (.parameter 0) body)) ≤
        1 + q * (1 + q * (12 * q + 25)) :=
    repeat_work_le [q.bits] 0 [r] (.parameter 0) (.repeat (.parameter 0) body) q
      (1 + q * (12 * q + 25)) (by simp [value, binaryValue_bits])
      (fun s hs => hinner r s hr hs)
  have houter := repeat_work_le [q.bits] 0 [] (.parameter 0)
    (.repeat (.parameter 0) (.repeat (.parameter 0) body)) q
    (1 + q * (1 + q * (12 * q + 25))) (by simp [value, binaryValue_bits]) hmiddle
  change work [q.bits] 0 [] plan ≤ _ at houter
  convert houter using 1
  ring

theorem output_length_bound (q : ℕ) : (naturalOutput q).length ≤ q ^ 3 * (12 * q + 10) := by
  have hb (r s t : ℕ) (hr : r < q) (hs : s < q) (ht : t < q) :
      (encodeNatural r s t false ++ encodeNatural r s t true).length ≤ 12 * q + 10 := by
    have h₁ := natCodec_length hr.le
    have h₂ := natCodec_length hs.le
    have h₃ := natCodec_length ht.le
    simp only [encodeNatural, Bool.false_eq_true, if_false, if_true, List.length_append]
    norm_num [natBits]
    simp only [natBits_length] at h₁ h₂ h₃
    omega
  have hinner (r s : ℕ) (hr : r < q) (hs : s < q) :
      ((List.range q).flatMap fun t => encodeNatural r s t false ++ encodeNatural r s t true).length ≤
        q * (12 * q + 10) := by
    simpa only [List.length_range] using flatMap_length_le (List.range q)
      (fun t => encodeNatural r s t false ++ encodeNatural r s t true) (12 * q + 10)
      (by intro t ht; exact hb r s t hr hs (List.mem_range.mp ht))
  have hmiddle (r : ℕ) (hr : r < q) :
      ((List.range q).flatMap fun s => (List.range q).flatMap fun t =>
        encodeNatural r s t false ++ encodeNatural r s t true).length ≤ q * (q * (12 * q + 10)) := by
    simpa only [List.length_range] using flatMap_length_le (List.range q) _ (q * (12 * q + 10))
      (by intro s hs; exact hinner r s hr (List.mem_range.mp hs))
  have houter := flatMap_length_le (List.range q)
    (fun r => (List.range q).flatMap fun s => (List.range q).flatMap fun t =>
      encodeNatural r s t false ++ encodeNatural r s t true) (q * (q * (12 * q + 10)))
    (by intro r hr; exact hmiddle r (List.mem_range.mp hr))
  simp only [List.length_range] at houter
  change (naturalOutput q).length ≤ _ at houter
  convert houter using 1
  ring

theorem input_length_bound (q : ℕ) : (input q).length ≤ (planBits plan).length + 3 * q + 5 := by
  have hq := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le q
  have hs := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le q.bits.length
  simp [input, emitterInput, framed, List.length_append, natBits_length]
  omega

def budgetBase (q : ℕ) : ℕ :=
  (planBits plan).length + 4 * q + 7 + q ^ 2 + q ^ 3 * (24 * q + 35)

theorem budgetBase_bound (q : ℕ) :
    1 + (input q).length + (emit [q.bits] 0 [] plan).length + work [q.bits] 0 [] plan ≤ budgetBase q := by
  rw [emit_eq_naturalOutput]
  have hi := input_length_bound q
  have ho := output_length_bound q
  have hw := work_bound q
  unfold budgetBase
  nlinarith

theorem raw_enumeration :
    ∃ (states : ℕ) (M : TM0.Machine Symbol (Fin (states + 1))) (C : ℕ), 0 < C ∧
      ∀ q : ℕ, Runs M (input q) (naturalOutput q)
        (C * (budgetBase q) ^ 12) (C * (budgetBase q) ^ 12) := by
  obtain ⟨states, M, C, hC, hM⟩ := uniform_emitter_machine
  refine ⟨states, M, C, hC, ?_⟩
  intro q
  have hrun := (hM plan [q.bits] 0).1
  have hp := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (budgetBase_bound q) 12)
  have h := runs_mono hrun hp hp
  simpa only [input, emit_eq_naturalOutput] using h

theorem pell_enumeration :
    ∃ (states : ℕ) (M : TM0.Machine Symbol (Fin (states + 1))) (C : ℕ), 0 < C ∧
      ∀ k : ℕ, Runs M (input (PellGateParameters.denominator k))
        ((PellRationalSelection.indices k).flatMap encodeIndex)
        (C * (budgetBase (PellGateParameters.denominator k)) ^ 12)
        (C * (budgetBase (PellGateParameters.denominator k)) ^ 12) := by
  obtain ⟨states, M, C, hC, hM⟩ := raw_enumeration
  refine ⟨states, M, C, hC, ?_⟩
  intro k
  rw [indices_output]
  exact hM (PellGateParameters.denominator k)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellIndexEnumeration
