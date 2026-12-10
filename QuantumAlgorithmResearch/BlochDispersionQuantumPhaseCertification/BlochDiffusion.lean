module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochGateExecution

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# The emitted diffusion block
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped BigOperators

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

open Qatlib.Foundations.PureStateMath

private def basisPermutation {m : ℕ} : SearchInstruction → SearchBasis m → SearchBasis m
  | .flip w => basisFlip w
  | .toffoli c d t => basisToffoli c d t
  | _ => id

private def reversibleOpcode : SearchInstruction → Prop
  | .flip (.address _) | .flip (.scratch _) => True
  | .toffoli (.scratch i) (.address _) (.scratch k) => i ≠ k
  | _ => False

/-- The flips and controlled flips used by the scratch computation are involutions. -/
private theorem basisPermutation_inv {m : ℕ} {op : SearchInstruction} (h : reversibleOpcode op) :
    Function.Involutive (basisPermutation (m := m) op) := by
  intro x
  obtain ⟨a, w, s⟩ := x
  cases op with
  | flip wire =>
    cases wire with
    | word i => exact False.elim h
    | address i =>
      by_cases hi : i < m
      · simp only [basisPermutation, basisFlip, dite_eq_left hi, Function.update_self, Bool.not_not]
        congr 1
        funext j
        by_cases hj : j = ⟨i, hi⟩ <;> simp [Function.update, hj]
      · simp [basisPermutation, basisFlip, hi]
    | scratch i =>
      simp only [basisPermutation, basisFlip, Function.update_self, Bool.not_not]
      congr 2
      funext j
      by_cases hj : j = i <;> simp [Function.update, hj]
  | toffoli c d t =>
    cases c <;> cases d <;> cases t <;> try contradiction
    rename_i i j k
    have hn : i ≠ k := h
    by_cases hb : (basisBit (.scratch i) ((a, w, s) : SearchBasis m) &&
        basisBit (.address j) ((a, w, s) : SearchBasis m)) = true
    · have hControl :
          (basisBit (.scratch i) (basisFlip (.scratch k) ((a, w, s) : SearchBasis m)) &&
           basisBit (.address j) (basisFlip (.scratch k) ((a, w, s) : SearchBasis m))) = true := by
        simpa only [basisBit, basisFlip, Function.update_of_ne hn] using hb
      simp only [basisPermutation, basisToffoli, hb, ite_true]
      rw [ite_eq_left hControl]
      simp only [basisFlip, Function.update_self, Bool.not_not]
      congr 2
      funext l
      by_cases hl : l = k <;> simp [Function.update, hl]
    · simp [basisPermutation, basisToffoli, hb]
  | _ => exact False.elim h

/-- A reversible instruction pulls amplitudes back along its basis permutation. -/
private theorem coherentStep_pull {m : ℕ} {op : SearchInstruction} (h : reversibleOpcode op)
    (label : Option (Fin (2^m))) (f : SearchBasis m → ℂ) :
    coherentStep label f op = f ∘ basisPermutation op := by
  cases op with
  | flip _ | toffoli _ _ _ => rfl
  | _ => exact False.elim h

private def walkBasis {m : ℕ} (tape : List SearchInstruction) (x : SearchBasis m) : SearchBasis m :=
  tape.foldl (fun y op => basisPermutation op y) x

/-- Traversing concatenated reversible lists composes their basis permutations. -/
private theorem walkBasis_append {m : ℕ} (a b : List SearchInstruction) (x : SearchBasis m) :
    walkBasis (a ++ b) x = walkBasis b (walkBasis a x) :=
  List.foldl_append

/-- A forward reversible computation and its reverse implement a diagonal phase. -/
private theorem reflect_compute_uncompute {m : ℕ} (label : Option (Fin (2^m)))
    (tape : List SearchInstruction) (phase : SearchWire)
    (h : ∀ op ∈ tape, reversibleOpcode op) (f : SearchBasis m → ℂ) (x : SearchBasis m) :
    coherentRun label (tape ++ [.phase phase] ++ tape.reverse) f x =
      wireSign (basisBit phase (walkBasis tape x)) * f x := by
  induction tape generalizing f x with
  | nil => rfl
  | cons op tape ih =>
    have hop := h op (List.mem_cons_self)
    have ht : ∀ i ∈ tape, reversibleOpcode i := fun i hi => h i (List.mem_cons_of_mem _ hi)
    simp only [List.cons_append, List.reverse_cons, ← List.append_assoc]
    rw [show (op :: (tape ++ [.phase phase] ++ tape.reverse ++ [op])) =
        [op] ++ (tape ++ [.phase phase] ++ tape.reverse) ++ [op] by simp [List.append_assoc]]
    rw [coherentRun_append, coherentRun_append]
    change coherentStep label _ op x = _
    rw [coherentStep_pull hop, Function.comp_apply]
    rw [ih ht]
    change _ * (coherentStep label f op) (basisPermutation op x) = _
    rw [coherentStep_pull hop, Function.comp_apply, basisPermutation_inv hop x]
    rfl

private def addressFlips (k : ℕ) : List SearchInstruction :=
  (List.range k).map fun i => .flip (.address i)

private def andChain (k : ℕ) : List SearchInstruction :=
  (List.range k).map fun i => .toffoli (.scratch i) (.address i) (.scratch (i + 1))

/-- Flips on separate address wires commute. -/
private theorem addressFlips_reverse (k : ℕ) : ∀ {m : ℕ} (label : Option (Fin (2^m)))
    (f : SearchBasis m → ℂ),
    coherentRun label (addressFlips k).reverse f = coherentRun label (addressFlips k) f := by
  intro m label f
  have hcomm (i j : ℕ) (x : SearchBasis m) :
      basisFlip (.address i) (basisFlip (.address j) x) =
        basisFlip (.address j) (basisFlip (.address i) x) := by
    by_cases heq : i = j
    · simp [heq]
    by_cases hi : i < m <;> by_cases hj : j < m <;> simp only [basisFlip, hi, hj, dite_true, dite_false]
    have hij : (⟨i, hi⟩ : Fin m) ≠ ⟨j, hj⟩ := fun h => heq (congrArg Fin.val h)
    rw [Function.update_of_ne hij, Function.update_of_ne hij.symm, Function.update_comm hij]
  have comm (i : ℕ) (ls : List ℕ) (g : SearchBasis m → ℂ) :
      coherentRun label (ls.map fun j => .flip (.address j)) (fun x => g (basisFlip (.address i) x)) =
        fun x => coherentRun label (ls.map fun j => .flip (.address j)) g (basisFlip (.address i) x) := by
    induction ls generalizing g with
    | nil => rfl
    | cons j ls ih =>
      simp only [List.map_cons, coherentRun, List.foldl_cons, coherentStep]
      change coherentRun label _ (fun x => g (basisFlip (.address i) (basisFlip (.address j) x))) = _
      simp_rw [hcomm i j]
      exact ih (fun x => g (basisFlip (.address j) x))
  have rev (ls : List ℕ) (g : SearchBasis m → ℂ) :
      coherentRun label ((ls.map fun j => .flip (.address j)).reverse) g =
        coherentRun label (ls.map fun j => .flip (.address j)) g := by
    induction ls generalizing g with
    | nil => rfl
    | cons i ls ih =>
      rw [List.map_cons, List.reverse_cons, coherentRun_append, ih]
      change (fun x => coherentRun label _ g (basisFlip (.address i) x)) =
        coherentRun label _ (fun x => g (basisFlip (.address i) x))
      exact (comm i ls g).symm
  exact rev _ _

/-- The address flip layer complements exactly the covered wires. -/
private theorem walk_addressFlips {m : ℕ} (x : SearchBasis m) (k : ℕ) (hk : k ≤ m) :
    (walkBasis (addressFlips k) x).1 = (fun j => if j.val < k then ! x.1 j else x.1 j) ∧
      (walkBasis (addressFlips k) x).2 = x.2 := by
  induction k with
  | zero => simp [walkBasis, addressFlips]
  | succ k ih =>
    obtain ⟨ha, hs⟩ := ih (by omega)
    rw [show addressFlips (k+1) = addressFlips k ++ [.flip (.address k)] by
      simp [addressFlips, List.range_succ], walkBasis_append]
    have hkm : k < m := by omega
    change (basisFlip (.address k) (walkBasis (addressFlips k) x)).1 = _ ∧
      (basisFlip (.address k) (walkBasis (addressFlips k) x)).2 = _
    simp only [basisFlip, dite_eq_left hkm, ha, hs, and_true]
    funext j
    by_cases h : j = ⟨k, hkm⟩
    · subst j
      simp
    · have hv : j.val ≠ k := fun hv => h (Fin.ext hv)
      rw [Function.update_of_ne h]
      have he : j.val < k + 1 ↔ j.val < k := by omega
      simp only [he]

/-- The scratch chain computes the prefix conjunction and leaves unused bits zero. -/
private theorem walk_andChain {m : ℕ} (a : Reg m) (w : ℕ) (k : ℕ) (hk : k ≤ m) :
    let y := walkBasis (andChain k) (a, w, fun j => j == 0)
    y.1 = a ∧ y.2.1 = w ∧
      (y.2.2 k = true ↔ ∀ j : Fin m, j.val < k → a j = true) ∧
      (∀ j > k, y.2.2 j = false) := by
  induction k with
  | zero =>
    simp [walkBasis, andChain]
    omega
  | succ k ih =>
    let x := (a, w, fun j : ℕ => j == 0)
    let y := walkBasis (andChain k) x
    have hkm : k < m := by omega
    obtain ⟨ha, hw, hprev, hclean⟩ := ih (by omega)
    change y.1 = a at ha
    change y.2.1 = w at hw
    change y.2.2 k = true ↔ _ at hprev
    change ∀ j > k, y.2.2 j = false at hclean
    rw [show andChain (k+1) = andChain k ++ [.toffoli (.scratch k) (.address k) (.scratch (k+1))] by
      simp [andChain, List.range_succ], walkBasis_append]
    let active := y.2.2 k && a ⟨k,hkm⟩
    have hactive : active = true ↔ ∀ j : Fin m, j.val < k+1 → a j = true := by
      rw [Bool.and_eq_true_iff, hprev]
      constructor
      · rintro ⟨hp, hk⟩ j hj
        by_cases hv : j.val = k
        · have he : j = ⟨k, hkm⟩ := Fin.ext hv
          simpa only [he] using hk
        · exact hp j (by omega)
      · intro hh
        exact ⟨fun j hj => hh j (by omega), hh ⟨k,hkm⟩ (by simp)⟩
    let z := basisToffoli (.scratch k) (.address k) (.scratch (k+1)) y
    change z.1 = a ∧ z.2.1 = w ∧
      (z.2.2 (k+1) = true ↔ ∀ j : Fin m, j.val < k+1 → a j = true) ∧
      (∀ j > k+1, z.2.2 j = false)
    have hz : z = if active then basisFlip (.scratch (k+1)) y else y := by
      simp only [z, basisToffoli, basisBit, dite_eq_left hkm, ha, active]
    rw [hz]
    by_cases ht : active = true
    · rw [ite_eq_left ht]
      simp only [basisFlip, ha, hw, hclean (k+1) (by omega), Bool.not_false, Function.update_self,
        true_and]
      refine ⟨by simpa using hactive.mp ht, ?_⟩
      intro j hj
      rw [Function.update_of_ne (by omega : j ≠ k+1)]
      exact hclean j (by omega)
    · rw [ite_eq_right ht]
      simp only [ha, hw, true_and, hclean (k+1) (by omega), Bool.false_eq_true]
      exact ⟨⟨False.elim, fun h => ht (hactive.mpr h)⟩, fun j hj => hclean j (by omega)⟩

private def reflectionCompute (m : ℕ) : List SearchInstruction :=
  addressFlips m ++ [.flip (.scratch 0)] ++ andChain m

/-- Every gate of the diffusion computation has an involutive basis action. -/
private theorem reflectionCompute_reversible (m : ℕ) (op : SearchInstruction)
    (hop : op ∈ reflectionCompute m) : reversibleOpcode op := by
  simp only [reflectionCompute, addressFlips, andChain, List.mem_append, List.mem_map,
    List.mem_singleton] at hop
  rcases hop with (⟨i, -, rfl⟩ | rfl) | ⟨i, -, rfl⟩
  · trivial
  · trivial
  · exact Nat.ne_of_lt (Nat.lt_succ_self _)

/-- The diffusion prefix computes the phase bit and the suffix uncomputes it. -/
private theorem reflection_execute {m : ℕ} (label : Option (Fin (2^m))) (wire : SearchWire)
    (f : SearchBasis m → ℂ) (x : SearchBasis m) :
    coherentRun label (reflectionCompute m ++ [.phase wire] ++ (andChain m).reverse ++
      [.flip (.scratch 0)] ++ addressFlips m) f x =
        wireSign (basisBit wire (walkBasis (reflectionCompute m) x)) * f x := by
  rw [coherentRun_append, ← addressFlips_reverse, ← coherentRun_append]
  rw [show ((reflectionCompute m ++ [.phase wire] ++ (andChain m).reverse ++ [.flip (.scratch 0)]) ++
      (addressFlips m).reverse) = reflectionCompute m ++ [.phase wire] ++ (reflectionCompute m).reverse by
    simp [reflectionCompute, List.reverse_append, List.append_assoc]]
  exact reflect_compute_uncompute label _ wire (reflectionCompute_reversible m) f x

/-- The exact scratch wire selected by the emitted Z holds the all-zero
test, and the reversed Toffoli chain returns every auxiliary bit clean. -/
public theorem zeroPhaseIR_execute {m : ℕ} (label : Option (Fin (2^m))) (f : Reg m → ℂ) :
    coherentRun label (zeroPhaseIR m) (cleanLift f) =
      cleanLift (fun a => wireSign (decide (a = ZeroStr m)) * f a) := by
  classical
  funext x
  change coherentRun label (reflectionCompute m ++ [.phase (.scratch m)] ++ (andChain m).reverse ++
    [.flip (.scratch 0)] ++ addressFlips m) (cleanLift f) x = _
  rw [reflection_execute]
  obtain ⟨a, w, s⟩ := x
  by_cases hx : (w,s) = (0, fun _ => false)
  · cases Prod.mk.inj hx with
    | intro hw hs =>
      subst w
      subst s
      have hpre : walkBasis (reflectionCompute m) (a, 0, fun _ => false) =
          walkBasis (andChain m) ((fun j => !a j), 0, fun j => j == 0) := by
        simp only [reflectionCompute, walkBasis_append]
        obtain ⟨ha, hs⟩ := walk_addressFlips (a, 0, fun _ => false) m (le_refl m)
        change walkBasis _ (basisFlip (.scratch 0) (walkBasis (addressFlips m) (a, 0, fun _ => false))) = _
        simp only [basisFlip, ha, hs, Fin.isLt, ite_true, Bool.not_false]
        congr 3
        funext j
        by_cases hj : j = 0 <;> simp [Function.update, hj]
      have hbit := (walk_andChain (fun j => !a j) 0 m (le_refl m)).2.2.1
      have hbool : basisBit (.scratch m) (walkBasis (reflectionCompute m) (a, 0, fun _ => false)) = decide (a = ZeroStr m) := by
        apply Bool.eq_iff_iff.mpr
        rw [hpre, decide_eq_true_eq]
        change (walkBasis (andChain m) ((fun j => !a j), 0, fun j => j == 0)).2.2 m = true ↔ _
        rw [hbit]
        simp [ZeroStr, funext_iff]
      simp [cleanLift, hbool]
  · simp [cleanLift, hx]


/-- The reversible diffusion computation never changes a word bit. -/
private theorem walkBasis_word {m : ℕ} (tape : List SearchInstruction) (x : SearchBasis m)
    (h : ∀ op ∈ tape, reversibleOpcode op) : (walkBasis tape x).2.1 = x.2.1 := by
  induction tape generalizing x with
  | nil => rfl
  | cons op tape ih =>
    have hop := h op List.mem_cons_self
    rw [show walkBasis (op :: tape) x = walkBasis tape (basisPermutation op x) by rfl,
      ih _ (fun gate hg => h gate (List.mem_cons_of_mem _ hg))]
    cases op with
    | flip wire =>
      cases wire with
      | scratch _ => rfl
      | address _ => simp only [basisPermutation, basisFlip]; split <;> rfl
      | word _ => exact False.elim hop
    | toffoli a b c =>
      cases a <;> cases b <;> cases c <;> try contradiction
      simp only [basisPermutation, basisToffoli]
      split <;> rfl
    | _ => exact False.elim hop

/-- Wrong-wire control. Replacing the scratch Z by a Z on the clean word
implements the identity, even though the circuit has the same query count. -/
public theorem zeroPhase_wrongWord_exec {m : ℕ} (label : Option (Fin (2^m))) (f : Reg m → ℂ) :
    let invert := (List.range m).map fun i => SearchInstruction.flip (.address i)
    let chain := (List.range m).map fun i =>
      SearchInstruction.toffoli (.scratch i) (.address i) (.scratch (i+1))
    coherentRun label (invert ++ [.flip (.scratch 0)] ++ chain ++ [.phase (.word 0)] ++
      chain.reverse ++ [.flip (.scratch 0)] ++ invert) (cleanLift f) = cleanLift f := by
  classical
  funext x
  change coherentRun label (reflectionCompute m ++ [.phase (.word 0)] ++ (andChain m).reverse ++
    [.flip (.scratch 0)] ++ addressFlips m) (cleanLift f) x = _
  rw [reflection_execute]
  by_cases hx : x.2 = (0, fun _ => false)
  · have hw : x.2.1 = 0 := congrArg Prod.fst hx
    simp [basisBit, walkBasis_word _ _ (reflectionCompute_reversible m), hw, wireSign]
  · simp [cleanLift, hx]

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
