import QuantumAlgorithmResearch.QuasistaticQSP.Drift
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.List.Induction
import Mathlib.Tactic.NoncommRing

/-!

# Compilation of arbitrary odd phase tables and the physical pulse budget
-/

open scoped Matrix.Norms.L2Operator Topology Asymptotics

namespace QuasistaticQSP

/-- A nominal phase with a choice of the sign of the shared additive drift. -/
structure Pulse where
  angle : ℝ
  negative : Bool

/-- Evaluate one logical pulse with the given shared drift. -/
noncomputable def Pulse.eval (p : Pulse) (e : ℝ) : Qubit :=
  phase (p.angle + if p.negative then -e else e)

/-- A negative logical pulse uses one physical pulse and the two ideal X gates. -/
theorem negativePulse (a e : ℝ) :
    (Pulse.mk a true).eval e = bitFlip * phase (-a + e) * bitFlip := by
  change phase (a + -e) = _
  rw [x_phase]
  exact congrArg phase (by ring)

/-- Evaluate one physical pulse and its optional ideal X gates. -/
noncomputable def Pulse.hardwareEval (p : Pulse) (e : ℝ) : Qubit :=
  if p.negative then bitFlip * phase (-p.angle + e) * bitFlip else phase (p.angle + e)

/-- Each implementation uses one physical phase pulse with the original positive bias. -/
theorem Pulse.hardware_correct (p : Pulse) (e : ℝ) : p.hardwareEval e = p.eval e := by
  rcases p with ⟨a, b⟩
  cases b
  · rfl
  · exact (negativePulse a e).symm

/-- The number of ideal X gates used at one position by the direct implementation. -/
def Pulse.xGates (p : Pulse) : ℕ := if p.negative then 2 else 0

/-- A nonempty phase word, with exactly one forward query between adjacent pulses. -/
structure Word where
  head : Pulse
  tail : List Pulse

/-- Evaluate the forward signal and phase gates after the first pulse. -/
noncomputable def evalTail (θ e : ℝ) (ps : List Pulse) : Qubit :=
  (ps.map fun p => signal θ * p.eval e).prod

/-- Evaluate a whole word on the full qubit operator. -/
noncomputable def Word.eval (w : Word) (θ e : ℝ) : Qubit :=
  w.head.eval e * evalTail θ e w.tail

/-- Join two nonempty words with a single forward query. -/
def Word.join (u v : Word) : Word := ⟨u.head, u.tail ++ v.head :: v.tail⟩

/-- Each tail position accounts for one forward query. -/
def Word.queries (w : Word) : ℕ := w.tail.length

/-- Each position accounts for one physical phase pulse. -/
def Word.pulses (w : Word) : ℕ := w.queries + 1

/-- Direct physical implementation with one positively biased pulse at every position. -/
noncomputable def Word.hardwareEval (w : Word) (θ e : ℝ) : Qubit :=
  w.head.hardwareEval e * (w.tail.map fun p => signal θ * p.hardwareEval e).prod

/-- Total ideal X count of the direct physical implementation. -/
def Word.xGates (w : Word) : ℕ :=
  w.head.xGates + (w.tail.map Pulse.xGates).sum

/-- The physical implementation agrees with the logical signed-pulse word. -/
theorem Word.hardware_correct (w : Word) (θ e : ℝ) :
    w.hardwareEval θ e = w.eval θ e := by
  simp [Word.hardwareEval, Word.eval, evalTail, Pulse.hardware_correct]

/-- The direct implementation adds its ideal X counts across a join. -/
theorem Word.xGates_join (u v : Word) : (u.join v).xGates = u.xGates + v.xGates := by
  simp [Word.join, Word.xGates, List.sum_append, Nat.add_assoc]

/-- Concatenation adds a single query at the join. -/
theorem Word.queries_join (u v : Word) :
    (u.join v).queries = u.queries + v.queries + 1 := by
  simp [Word.join, Word.queries, Nat.add_assoc]

/-- Evaluating the joined word preserves its physical ordering. -/
theorem Word.eval_join (u v : Word) (θ e : ℝ) :
    (u.join v).eval θ e = u.eval θ e * signal θ * v.eval θ e := by
  simp [Word.join, Word.eval, evalTail, mul_assoc]

/-- Every individual signed pulse is unitary. -/
theorem Pulse.eval_unitary (p : Pulse) (e : ℝ) : p.eval e ∈ unitary Qubit :=
  phase_unitary _

/-- The tail product is unitary for any phase table. -/
theorem evalTail_unitary (θ e : ℝ) (ps : List Pulse) :
    evalTail θ e ps ∈ unitary Qubit := by
  induction ps with
  | nil => exact (unitary Qubit).one_mem
  | cons p ps ih =>
    exact (unitary Qubit).mul_mem ((unitary Qubit).mul_mem (signal_unitary θ) (p.eval_unitary e)) ih

/-- The whole physical word is unitary. -/
theorem Word.eval_unitary (w : Word) (θ e : ℝ) : w.eval θ e ∈ unitary Qubit :=
  (unitary Qubit).mul_mem (w.head.eval_unitary e) (evalTail_unitary θ e w.tail)

/-- A single input phase pair, with its one intervening query. -/
def idealPair (p : ℝ × ℝ) : Word :=
  ⟨⟨p.1, false⟩, [⟨p.2, false⟩]⟩

/-- A compiled pair, optionally reversing all four drift signs. -/
noncomputable def compiledPair (p : ℝ × ℝ) (flip : Bool) : Word :=
  ⟨⟨p.1, !flip⟩, [⟨Real.pi / 2, !flip⟩, ⟨-(Real.pi / 2), flip⟩, ⟨p.2, flip⟩]⟩

/-- The four physical positions implement the block at either drift orientation. -/
theorem eval_compiledPair (p : ℝ × ℝ) (flip : Bool) (θ e : ℝ) :
    (compiledPair p flip).eval θ e = block p.1 p.2 θ (if flip then -e else e) := by
  cases flip <;> simp [compiledPair, Word.eval, evalTail, Pulse.eval, block, sub_eq_add_neg, mul_assoc]

/-- The single input pair at zero drift is the nominal one-query operator. -/
theorem eval_idealPair (p : ℝ × ℝ) (θ : ℝ) :
    (idealPair p).eval θ 0 = phase p.1 * signal θ * phase p.2 := by
  simp [idealPair, Word.eval, evalTail, Pulse.eval, mul_assoc]

/-- Compile a nonempty list of input pairs, reversing the signs on alternating pairs. -/
noncomputable def compile (flip : Bool) (p : ℝ × ℝ) (ps : List (ℝ × ℝ)) : Word :=
  match ps with
  | [] => compiledPair p flip
  | q :: qs => (compiledPair p flip).join (compile (!flip) q qs)

/-- Recover the ordinary phase word from its nonempty list of consecutive phase pairs. -/
def ideal (p : ℝ × ℝ) (ps : List (ℝ × ℝ)) : Word :=
  match ps with
  | [] => idealPair p
  | q :: qs => (idealPair p).join (ideal q qs)

/-- The input has one query per pair and one at each join. -/
theorem ideal_queries (p : ℝ × ℝ) (ps : List (ℝ × ℝ)) :
    (ideal p ps).queries = 2 * ps.length + 1 := by
  induction ps generalizing p with
  | nil => rfl
  | cons q qs ih =>
    rw [ideal, Word.queries_join, ih]
    change 1 + (2 * qs.length + 1) + 1 = 2 * (qs.length + 1) + 1
    omega

/-- The compiled word uses exactly twice the input query count plus one. -/
theorem compile_queries (flip : Bool) (p : ℝ × ℝ) (ps : List (ℝ × ℝ)) :
    (compile flip p ps).queries = 2 * (ideal p ps).queries + 1 := by
  induction ps generalizing p flip with
  | nil => rfl
  | cons q qs ih =>
    rw [compile, ideal, Word.queries_join, Word.queries_join, ih]
    change 3 + (2 * (ideal q qs).queries + 1) + 1 =
      2 * (1 + (ideal q qs).queries + 1) + 1
    omega

/-- The compiled word uses exactly two more pulses than twice the input query count. -/
theorem compile_pulses (flip : Bool) (p : ℝ × ℝ) (ps : List (ℝ × ℝ)) :
    (compile flip p ps).pulses = 2 * (ideal p ps).queries + 2 := by
  simp [Word.pulses, compile_queries]

/-- The direct physical implementation uses four ideal X gates per compiled pair. -/
theorem compile_xGates (flip : Bool) (p : ℝ × ℝ) (ps : List (ℝ × ℝ)) :
    (compile flip p ps).xGates = 2 * (ideal p ps).queries + 2 := by
  have hg (q : ℝ × ℝ) (f : Bool) : (compiledPair q f).xGates = 4 := by cases f <;> rfl
  induction ps generalizing p flip with
  | nil =>
    rw [compile, hg]
    rfl
  | cons q qs ih =>
    rw [compile, Word.xGates_join, hg, ih, ideal, Word.queries_join]
    change 4 + (2 * (ideal q qs).queries + 2) = 2 * (1 + (ideal q qs).queries + 1) + 2
    omega

/-- A product difference is bounded by the sum of the two differences for unitary factors. -/
theorem norm_join_sub {A B C D W : Qubit} (hA : A ∈ unitary Qubit)
    (hD : D ∈ unitary Qubit) (hW : W ∈ unitary Qubit) :
    ‖A * W * B - C * W * D‖ ≤ ‖A - C‖ + ‖B - D‖ := by
  have eq : A * W * B - C * W * D = (A - C) * W * D + A * W * (B - D) := by
    noncomm_ring
  rw [eq]
  calc
    _ ≤ ‖(A - C) * W * D‖ + ‖A * W * (B - D)‖ := norm_add_le _ _
    _ = _ := by
      rw [norm_unitary_right _ hD, norm_unitary_right _ hW,
        norm_unitary_left ((unitary Qubit).mul_mem hA hW)]

/-- Telescoping the block errors gives the uniform bound before the unitary cap. -/
theorem compile_block_bound (flip : Bool) (p : ℝ × ℝ) (ps : List (ℝ × ℝ)) (θ e : ℝ) :
    ‖(compile flip p ps).eval θ e - (ideal p ps).eval θ 0‖ ≤
      (ps.length + 1 : ℕ) * (2 * |Real.sin (2 * θ)| * Real.sin e ^ 2) := by
  have hb (q : ℝ × ℝ) (f : Bool) :
      ‖(compiledPair q f).eval θ e - (idealPair q).eval θ 0‖ =
        2 * |Real.sin (2 * θ)| * Real.sin e ^ 2 := by
    rw [eval_compiledPair, eval_idealPair, block_error]
    cases f <;> simp
  induction ps generalizing p flip with
  | nil => simp [compile, ideal, hb]
  | cons q qs ih =>
    rw [compile, ideal, Word.eval_join, Word.eval_join]
    calc
      _ ≤ ‖(compiledPair p flip).eval θ e - (idealPair p).eval θ 0‖ +
          ‖(compile (!flip) q qs).eval θ e - (ideal q qs).eval θ 0‖ :=
        norm_join_sub (Word.eval_unitary _ _ _) (Word.eval_unitary _ _ _) (signal_unitary θ)
      _ ≤ _ := by
        rw [hb]
        have h := ih (!flip) q
        push_cast at h ⊢
        simp only [List.length_cons]
        push_cast
        linarith

/-- The compiled word has the stated uniform operator-norm bound for all drift values. -/
theorem compile_bound (flip : Bool) (p : ℝ × ℝ) (ps : List (ℝ × ℝ)) (θ e : ℝ) :
    ‖(compile flip p ps).eval θ e - (ideal p ps).eval θ 0‖ ≤
      min 2 (((ideal p ps).queries + 1 : ℕ) * |Real.sin (2 * θ)| * Real.sin e ^ 2) := by
  apply le_min
  · calc
      _ ≤ ‖(compile flip p ps).eval θ e‖ + ‖(ideal p ps).eval θ 0‖ := norm_sub_le _ _
      _ = _ := by
        have hu (w : Word) (t : ℝ) : ‖w.eval θ t‖ = 1 :=
          CStarRing.norm_of_mem_unitary (w.eval_unitary θ t)
        rw [hu, hu]
        norm_num
  · rw [ideal_queries]
    convert compile_block_bound flip p ps θ e using 1
    push_cast
    ring

/-- The quadratic remainder is bounded by the input pulse count times the drift squared. -/
theorem compile_quadratic (flip : Bool) (p : ℝ × ℝ) (ps : List (ℝ × ℝ)) (θ e : ℝ) :
    ‖(compile flip p ps).eval θ e - (ideal p ps).eval θ 0‖ ≤
      ((ideal p ps).queries + 1 : ℕ) * e ^ 2 := by
  apply (compile_bound flip p ps θ e).trans
  apply (min_le_right _ _).trans
  rw [mul_assoc]
  gcongr
  exact ((mul_le_mul_of_nonneg_right (abs_le.mpr
    ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩) (sq_nonneg _)).trans_eq (one_mul _)).trans
      Real.sin_sq_le_sq

/-- Zero drift reproduces the input operator with its global phase. -/
theorem compile_zero (flip : Bool) (p : ℝ × ℝ) (ps : List (ℝ × ℝ)) (θ : ℝ) :
    (compile flip p ps).eval θ 0 = (ideal p ps).eval θ 0 := by
  have h := compile_quadratic flip p ps θ 0
  exact sub_eq_zero.mp (by simpa using h)

/-- The actual real derivative of the full compiled matrix vanishes at zero drift. -/
theorem compile_hasDerivAt (flip : Bool) (p : ℝ × ℝ) (ps : List (ℝ × ℝ)) (θ : ℝ) :
    HasDerivAt ((compile flip p ps).eval θ) 0 0 := by
  apply HasDerivAt.of_isLittleO
  simp only [smul_zero, sub_zero, compile_zero]
  have hb : (fun e : ℝ => (compile flip p ps).eval θ e - (ideal p ps).eval θ 0)
      =O[𝓝 0] (fun e : ℝ => e ^ 2) := by
    apply Asymptotics.IsBigO.of_bound ((ideal p ps).queries + 1 : ℕ)
    exact Filter.Eventually.of_forall fun e : ℝ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg e)]
      exact compile_quadratic flip p ps θ e
  simpa using hb.trans_isLittleO (Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by decide))

/-- The nominal phase list of a word, in execution order as a matrix product. -/
def Word.angles (w : Word) : List ℝ := w.head.angle :: w.tail.map Pulse.angle

/-- An unsigned phase word with an explicit first angle. -/
def nominalWord (a : ℝ) (as : List ℝ) : Word :=
  ⟨⟨a, false⟩, as.map fun b => ⟨b, false⟩⟩

/-- The signed and unsigned models agree at zero drift when all nominal angles agree. -/
theorem eval_zero_of_angles_eq {u v : Word} (h : u.angles = v.angles) (θ : ℝ) :
    u.eval θ 0 = v.eval θ 0 := by
  have ht (us vs : List Pulse) (h' : us.map Pulse.angle = vs.map Pulse.angle) :
      evalTail θ 0 us = evalTail θ 0 vs := by
    induction us generalizing vs with
    | nil => cases vs <;> simp_all [evalTail]
    | cons p ps ih =>
      cases vs with
      | nil => simp at h'
      | cons q qs =>
        simp only [List.map_cons, List.cons.injEq] at h'
        change signal θ * p.eval 0 * evalTail θ 0 ps =
          signal θ * q.eval 0 * evalTail θ 0 qs
        rw [ih qs h'.2]
        simp [Pulse.eval, h'.1]
  simp only [Word.angles, List.cons.injEq] at h
  unfold Word.eval
  rw [ht _ _ h.2]
  simp [Pulse.eval, h.1]

/-- Every odd-query phase table can be paired without changing the order of its angles. -/
theorem ideal_pairs_of_odd (a : ℝ) (as : List ℝ) (h : as.length % 2 = 1) :
    ∃ p ps, (ideal p ps).angles = a :: as := by
  induction as using List.twoStepInduction generalizing a with
  | nil => simp at h
  | singleton b => exact ⟨(a, b), [], rfl⟩
  | cons_cons b c cs ih _ =>
    have hc : cs.length % 2 = 1 := by
      simp only [List.length_cons] at h
      omega
    obtain ⟨p, ps, hp⟩ := ih c hc
    refine ⟨(a, b), p :: ps, ?_⟩
    change a :: b :: (ideal p ps).angles = a :: b :: c :: cs
    rw [hp]

/-- The size of a word is determined by its nominal phase list. -/
theorem Word.angles_length (w : Word) : w.angles.length = w.queries + 1 := by
  simp [Word.angles, Word.queries]

/-- Compile every odd-query nominal phase table with full-operator first-order cancellation. -/
theorem reconstruct (a : ℝ) (as : List ℝ) (h : as.length % 2 = 1) :
    ∃ w : Word, w.queries = 2 * as.length + 1 ∧ w.pulses = 2 * as.length + 2 ∧
      w.xGates = 2 * as.length + 2 ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        w.hardwareEval (Real.arccos x) 0 = (nominalWord a as).eval (Real.arccos x) 0 ∧
        HasDerivAt (w.hardwareEval (Real.arccos x)) 0 0 ∧
        ∀ e : ℝ, ‖w.hardwareEval (Real.arccos x) e - (nominalWord a as).eval (Real.arccos x) 0‖ ≤
          min 2 ((as.length + 1 : ℕ) * |Real.sin (2 * Real.arccos x)| * Real.sin e ^ 2) := by
  obtain ⟨p, ps, hp⟩ := ideal_pairs_of_odd a as h
  have hnom : (ideal p ps).angles = (nominalWord a as).angles := by
    simpa [Word.angles, nominalWord, Function.comp_def] using hp
  have hquery : (ideal p ps).queries = as.length := by
    have hn := congrArg List.length hp
    simpa [Word.angles_length] using hn
  refine ⟨compile true p ps, ?_, ?_, ?_, ?_⟩
  · rw [compile_queries, hquery]
  · rw [compile_pulses, hquery]
  · rw [compile_xGates, hquery]
  · intro x _
    have hw : (compile true p ps).hardwareEval (Real.arccos x) =
        (compile true p ps).eval (Real.arccos x) :=
      funext ((compile true p ps).hardware_correct (Real.arccos x))
    rw [hw]
    have heq := eval_zero_of_angles_eq hnom (Real.arccos x)
    refine ⟨(compile_zero _ _ _ _).trans heq, compile_hasDerivAt _ _ _ _, fun e => ?_⟩
    rw [← heq, ← hquery]
    exact compile_bound _ _ _ _ _

end QuasistaticQSP
