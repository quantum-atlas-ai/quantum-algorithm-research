import QuantumAlgorithmResearch.QuasistaticQSP.Compiler
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!

# Two-signal query congruence and the one-query optimum
-/

open scoped Matrix.Norms.L2Operator
open Matrix

namespace QuasistaticQSP

/-- The generator `i Z` in the signal eigenbasis. -/
def phaseGenerator : Qubit := !![0, -1; 1, 0]

/-- A phase lies in the span of the identity and its generator. -/
theorem phase_expand (a : ℝ) :
    phase a = Real.cos a • (1 : Qubit) + Real.sin a • phaseGenerator := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [phase, phaseGenerator]

/-- Differentiate a physical phase in the operator norm topology. -/
theorem phase_hasDerivAt (a v : ℝ) :
    HasDerivAt (fun e : ℝ => phase (a + v * e)) (v • (phase a * phaseGenerator)) 0 := by
  have ha : HasDerivAt (fun e : ℝ => a + v * e) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul v).const_add a
  have hc := (Real.hasDerivAt_cos a)
  have hs := (Real.hasDerivAt_sin a)
  have h0 : a + v * (0 : ℝ) = a := by ring
  rw [← h0] at hc hs
  have hd := ((hc.comp 0 ha).smul_const (1 : Qubit)).add
    ((hs.comp 0 ha).smul_const phaseGenerator)
  simp only [Function.comp_apply, h0] at hd
  convert hd using 1
  · funext e
    exact phase_expand _
  · ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [phase, phaseGenerator] <;> ring

/-- At the central signal point a query conjugates a phase to its inverse. -/
theorem central_commute (a : ℝ) :
    signal (Real.pi / 2) * phase a = phase (-a) * signal (Real.pi / 2) := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [signal, phase, diag, Matrix.mul_apply, Fin.sum_univ_two,
      Real.cos_pi_div_two, Real.sin_pi_div_two] <;> ring

/-- The integer sign of a pulse's additive drift. -/
def Pulse.speed (p : Pulse) : ℤ := if p.negative then -1 else 1

/-- The pulse angle at a given drift. -/
def Pulse.actualAngle (p : Pulse) (e : ℝ) : ℝ := p.angle + (p.speed : ℝ) * e

/-- The integer sign form and the physical pulse evaluator agree. -/
theorem Pulse.eval_eq (p : Pulse) (e : ℝ) : p.eval e = phase (p.actualAngle e) := by
  unfold Pulse.eval Pulse.actualAngle Pulse.speed
  cases p.negative <;> simp

/-- A sign is congruent to one modulo two. -/
theorem Pulse.speed_mod (p : Pulse) : p.speed % 2 = 1 := by
  unfold Pulse.speed
  cases p.negative <;> decide

/-- Sum a phase list with constant or alternating signs. -/
def signedSum {A : Type} [AddGroup A] (value : Pulse → A) (alt : Bool) : List Pulse → A
  | [] => 0
  | p :: ps => value p + if alt then -signedSum value alt ps else signedSum value alt ps

/-- The endpoint signal angle for constant or alternating accumulation. -/
noncomputable def endpoint (alt : Bool) : ℝ := if alt then Real.pi / 2 else 0

/-- Evaluating a tail at an endpoint collects the phases to the left. -/
theorem evalTail_endpoint (ps : List Pulse) (alt : Bool) (e : ℝ) :
    evalTail (endpoint alt) e ps =
      phase (if alt then -signedSum (fun p => p.actualAngle e) alt ps
              else signedSum (fun p => p.actualAngle e) alt ps) *
        signal (endpoint alt) ^ ps.length := by
  induction ps with
  | nil => simp [evalTail, signedSum]
  | cons p ps ih =>
    change signal (endpoint alt) * p.eval e * evalTail (endpoint alt) e ps = _
    rw [Pulse.eval_eq, ih]
    cases alt
    · simp [endpoint, signedSum, ← phase_mul]
    · simp only [endpoint, ↓reduceIte, signedSum, List.length_cons]
      rw [mul_assoc, ← mul_assoc (phase _), phase_mul, ← mul_assoc, central_commute, mul_assoc,
        ← pow_succ']

/-- At either endpoint the dependence on the shared drift is through one integer speed. -/
theorem Word.eval_endpoint (w : Word) (alt : Bool) (e : ℝ) :
    w.eval (endpoint alt) e =
      phase (signedSum Pulse.angle alt (w.head :: w.tail) +
        ((signedSum Pulse.speed alt (w.head :: w.tail) : ℤ) : ℝ) * e) *
        signal (endpoint alt) ^ w.queries := by
  have h (ps : List Pulse) :
      signedSum (fun p => p.actualAngle e) alt ps =
        signedSum Pulse.angle alt ps + ((signedSum Pulse.speed alt ps : ℤ) : ℝ) * e := by
    induction ps with
    | nil => simp [signedSum]
    | cons p ps ih =>
      cases alt <;> simp only [signedSum, Bool.false_eq_true, ite_false, ite_true] <;>
        rw [ih] <;> unfold Pulse.actualAngle <;> push_cast <;> ring
  rw [Word.eval, Pulse.eval_eq, evalTail_endpoint, ← mul_assoc, phase_mul, ← h]
  rfl

/-- A vanishing derivative at an endpoint requires its accumulated drift speed to be zero. -/
theorem endpoint_speed_zero (w : Word) (alt : Bool)
    (hs : HasDerivAt (w.eval (endpoint alt)) 0 0) :
    signedSum Pulse.speed alt (w.head :: w.tail) = 0 := by
  let ps := w.head :: w.tail
  let a := signedSum Pulse.angle alt ps
  let v : ℝ := (signedSum Pulse.speed alt ps : ℤ)
  let S := signal (endpoint alt) ^ w.queries
  have hd : HasDerivAt (w.eval (endpoint alt)) ((v • (phase a * phaseGenerator)) * S) 0 := by
    convert (phase_hasDerivAt a v).mul_const S using 1
    funext e
    exact w.eval_endpoint alt e
  have he : (v • (phase a * phaseGenerator)) * S = 0 :=
    hd.unique hs
  have hu : S ∈ unitary Qubit := (unitary Qubit).pow_mem (signal_unitary _) _
  have he' := congrArg (fun A : Qubit => ‖A‖) he
  rw [norm_unitary_right _ hu, norm_smul, norm_unitary_left (phase_unitary a) _] at he'
  have hg : phaseGenerator ≠ 0 := by
    intro hz
    have hh := congrArg (fun M : Qubit => M 1 0) hz
    norm_num [phaseGenerator] at hh
  have hv : v = 0 := by
    simpa [norm_pos_iff.mpr hg |>.ne'] using he'
  change ((signedSum Pulse.speed alt (w.head :: w.tail) : ℤ) : ℝ) = 0 at hv
  exact_mod_cast hv

/-- Constant and alternating signed sums determine the parity of the two index classes. -/
theorem signedSum_congruence (ps : List Pulse) :
    (signedSum Pulse.speed false ps + signedSum Pulse.speed true ps -
      2 * (((ps.length : ℤ) + 1) / 2)) % 4 = 0 ∧
    (signedSum Pulse.speed false ps - signedSum Pulse.speed true ps -
      2 * ((ps.length : ℤ) / 2)) % 4 = 0 := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    simp only [signedSum, Bool.false_eq_true, ite_false, ite_true, List.length_cons, Int.natCast_add]
    have hp := p.speed_mod
    omega

/-- Any word robust at both endpoint signals has query count congruent to three modulo four. -/
theorem query_congruence (w : Word) (h0 : HasDerivAt (w.eval 0) 0 0)
    (hmid : HasDerivAt (w.eval (Real.pi / 2)) 0 0) : w.queries % 4 = 3 := by
  have h := signedSum_congruence (w.head :: w.tail)
  have hz := endpoint_speed_zero w false h0
  have hm := endpoint_speed_zero w true hmid
  rw [hz, hm] at h
  simp only [Word.queries]
  simp only [List.length_cons, Int.natCast_add] at h
  omega

/-- Robustness on the physical interval forces the same query congruence. -/
theorem physical_query_congruence (w : Word)
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (w.eval (Real.arccos x)) 0 0) :
    w.queries % 4 = 3 := by
  apply query_congruence
  · simpa using h 1 (by constructor <;> norm_num)
  · simpa using h 0 (by constructor <;> norm_num)

/-- A word implements the nominal target and cancels full-matrix first-order drift. -/
def Implements (w nominal : Word) : Prop :=
  ∀ x ∈ Set.Icc (-1 : ℝ) 1,
    w.eval (Real.arccos x) 0 = nominal.eval (Real.arccos x) 0 ∧
    HasDerivAt (w.eval (Real.arccos x)) 0 0

/-- The compiler produces a robust implementation, expressed independently of its hardware proof. -/
theorem reconstruct_implements (a : ℝ) (as : List ℝ) (h : as.length % 2 = 1) :
    ∃ w : Word, w.queries = 2 * as.length + 1 ∧ Implements w (nominalWord a as) := by
  obtain ⟨w, hq, _, _, hw⟩ := reconstruct a as h
  refine ⟨w, hq, fun x hx => ?_⟩
  obtain ⟨hn, hd, _⟩ := hw x hx
  have heq : w.hardwareEval (Real.arccos x) = w.eval (Real.arccos x) :=
    funext (w.hardware_correct (Real.arccos x))
  rw [heq] at hn hd
  exact ⟨hn, hd⟩

/-- Three forward queries are necessary and sufficient for any one-query target. -/
theorem oneQuery_optimal (a b : ℝ) :
    (∃ w : Word, w.queries = 3 ∧ Implements w (nominalWord a [b])) ∧
      ∀ w : Word, Implements w (nominalWord a [b]) → 3 ≤ w.queries := by
  constructor
  · exact reconstruct_implements a [b] rfl
  · intro w hw
    have h := physical_query_congruence w (fun x hx => (hw x hx).2)
    omega

/-- Every nominal five-query target admits a robust implementation with eleven forward queries. -/
theorem fiveQuery_at_most_eleven (a b c d f g : ℝ) :
    ∃ w : Word, w.queries = 11 ∧ Implements w (nominalWord a [b, c, d, f, g]) :=
  reconstruct_implements a [b, c, d, f, g] (by norm_num)

end QuasistaticQSP
