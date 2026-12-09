import QuantumAlgorithmResearch.QuasistaticQSP.Parity
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Order.Interval.Set.Infinite

/-!

# Polynomial encoding of physical operator values and derivatives
-/

open scoped Matrix.Norms.L2Operator Polynomial
open Matrix

namespace QuasistaticQSP

/-- The nominal value and derivative of a square matrix. -/
abbrev Jet (A : Type) := Matrix (Fin 2) (Fin 2) A × Matrix (Fin 2) (Fin 2) A

/-- The analytic derivative with the operator norm on the codomain. -/
abbrev JetHasDerivAt (f : ℝ → Qubit) (d : Qubit) : Prop :=
  HasDerivAt f d 0

/-- The matrix product rule follows from the scalar product rule in each entry. -/
theorem JetHasDerivAt.mul {f g : ℝ → Qubit} {df dg : Qubit}
    (hf : JetHasDerivAt f df) (hg : JetHasDerivAt g dg) :
    JetHasDerivAt (fun e => f e * g e) (df * g 0 + f 0 * dg) := by
  unfold JetHasDerivAt at *
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hfi (k : Fin 2) : HasDerivAt (fun e => f e i k) (df i k) 0 :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hf i) k
  have hgj (k : Fin 2) : HasDerivAt (fun e => g e k j) (dg k j) 0 :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hg k) j
  simpa only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, add_assoc, add_left_comm,
    add_comm] using (HasDerivAt.fun_mul (hfi 0) (hgj 0)).fun_add (HasDerivAt.fun_mul (hfi 1) (hgj 1))

/-- Matrix multiplication to first order in one common parameter. -/
def jetMul {A : Type} [Semiring A] (u v : Jet A) : Jet A :=
  (u.1 * v.1, u.2 * v.1 + u.1 * v.2)

/-- Insert one copy of the same signal matrix before each pulse in the tail. -/
def tailJet {A : Type} [Semiring A] (s : Matrix (Fin 2) (Fin 2) A) : List (Jet A) → Jet A
  | [] => (1, 0)
  | p :: ps => jetMul (jetMul (s, 0) p) (tailJet s ps)

/-- Form a matrix jet from the physical phase and its actual drift velocity. -/
noncomputable def Pulse.jet (p : Pulse) : Jet ℂ :=
  (phase p.angle, (p.speed : ℝ) • (phase p.angle * phaseGenerator))

/-- Each pulse jet is the analytic derivative of its physical realization. -/
theorem Pulse.hasDerivAt (p : Pulse) :
    JetHasDerivAt p.eval p.jet.2 := by
  have h : p.eval = fun e => phase (p.angle + (p.speed : ℝ) * e) := funext p.eval_eq
  rw [h]
  exact phase_hasDerivAt p.angle (p.speed : ℝ)

/-- A pulse's nominal part agrees with evaluation at zero drift. -/
theorem Pulse.jet_value (p : Pulse) : p.jet.1 = p.eval 0 := by
  simp [Pulse.jet, Pulse.eval_eq, Pulse.actualAngle]

/-- Computing the tail jet with the physical signal gives its value and derivative. -/
theorem tailJet_physical (θ : ℝ) (ps : List Pulse) :
    (tailJet (signal θ) (ps.map Pulse.jet)).1 = evalTail θ 0 ps ∧
    JetHasDerivAt (fun e => evalTail θ e ps) (tailJet (signal θ) (ps.map Pulse.jet)).2 := by
  induction ps with
  | nil =>
    exact ⟨rfl, hasDerivAt_const _ _⟩
  | cons p ps ih =>
    change (jetMul (jetMul (signal θ, 0) p.jet) (tailJet (signal θ) (ps.map Pulse.jet))).1 =
      signal θ * p.eval 0 * evalTail θ 0 ps ∧
      JetHasDerivAt (fun e => signal θ * p.eval e * evalTail θ e ps)
        (jetMul (jetMul (signal θ, 0) p.jet) (tailJet (signal θ) (ps.map Pulse.jet))).2
    refine ⟨by simp [jetMul, Pulse.jet_value, ih.1], ?_⟩
    rw [show (jetMul (jetMul (signal θ, 0) p.jet)
        (tailJet (signal θ) (ps.map Pulse.jet))).2 =
        (0 * p.eval 0 + signal θ * p.jet.2) * evalTail θ 0 ps +
          signal θ * p.eval 0 * (tailJet (signal θ) (ps.map Pulse.jet)).2 by
      simp [jetMul, Pulse.jet_value, ih.1]]
    have hc : JetHasDerivAt (fun _ => signal θ) 0 := hasDerivAt_const _ _
    exact (hc.mul p.hasDerivAt).mul ih.2

/-- The word jet with the physical signal gives the actual matrix derivative. -/
theorem Word.jet_physical (w : Word) (θ : ℝ) :
    (jetMul w.head.jet (tailJet (signal θ) (w.tail.map Pulse.jet))).1 = w.eval θ 0 ∧
    JetHasDerivAt (w.eval θ) (jetMul w.head.jet (tailJet (signal θ) (w.tail.map Pulse.jet))).2 := by
  have h := tailJet_physical θ w.tail
  refine ⟨by simp [jetMul, Word.eval, Pulse.jet_value, h.1], ?_⟩
  rw [show (jetMul w.head.jet (tailJet (signal θ) (w.tail.map Pulse.jet))).2 =
      w.head.jet.2 * evalTail θ 0 w.tail +
        w.head.eval 0 * (tailJet (signal θ) (w.tail.map Pulse.jet)).2 by
    simp [jetMul, Pulse.jet_value, h.1]]
  exact w.head.hasDerivAt.mul h.2

/-- Apply a scalar homomorphism entrywise to the two parts of a jet. -/
def jetMap {A B : Type} [Semiring A] [Semiring B] (f : A →+* B) (u : Jet A) : Jet B :=
  (u.1.map f, u.2.map f)

/-- Evaluating coefficients commutes with the jet product. -/
theorem jetMap_mul {A B : Type} [Semiring A] [Semiring B] (f : A →+* B) (u v : Jet A) :
    jetMap f (jetMul u v) = jetMul (jetMap f u) (jetMap f v) := by
  exact Prod.ext (Matrix.map_mul (f := f)) (by
    dsimp [jetMap, jetMul]
    rw [Matrix.map_add f (map_add f), Matrix.map_mul, Matrix.map_mul])

/-- Evaluating coefficients commutes with the full tail jet. -/
theorem jetMap_tail {A B : Type} [Semiring A] [Semiring B] (f : A →+* B)
    (s : Matrix (Fin 2) (Fin 2) A) (ps : List (Jet A)) :
    jetMap f (tailJet s ps) = tailJet (s.map f) (ps.map (jetMap f)) := by
  induction ps with
  | nil =>
    apply Prod.ext
    · exact Matrix.map_one f (map_zero f) (map_one f)
    · exact Matrix.map_zero f (map_zero f)
  | cons p ps ih =>
    rw [tailJet, jetMap_mul, jetMap_mul, ih, List.map_cons, tailJet]
    change jetMul (jetMul (s.map f, (0 : Matrix (Fin 2) (Fin 2) A).map f) (jetMap f p)) _ = _
    rw [Matrix.map_zero f (map_zero f)]

/-- Introduce a polynomial variable for the ratio between the two signal eigenvalues. -/
noncomputable def transfer : Matrix (Fin 2) (Fin 2) ℂ[X] := !![1, 0; 0, Polynomial.X]

/-- The normalized polynomial jet has removed one common eigenvalue per signal query. -/
noncomputable def Word.spectral (w : Word) : Jet ℂ[X] :=
  let ps := w.tail.map (jetMap Polynomial.C ∘ Pulse.jet)
  jetMul (jetMap Polynomial.C w.head.jet) (tailJet transfer ps)

/-- Evaluating the polynomial jet amounts to substituting the smaller diagonal entry. -/
theorem Word.spectral_eval (w : Word) (t : ℂ) :
    jetMap (Polynomial.evalRingHom t) w.spectral =
      jetMul w.head.jet (tailJet (diag 1 t) (w.tail.map Pulse.jet)) := by
  have he (u : Jet ℂ) : jetMap (Polynomial.evalRingHom t) (jetMap Polynomial.C u) = u := by
    rcases u with ⟨A, B⟩
    apply Prod.ext <;> ext i j <;> simp [jetMap]
  have ht : transfer.map (Polynomial.evalRingHom t) = diag 1 t := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [transfer, diag]
  unfold Word.spectral
  rw [jetMap_mul, jetMap_tail, he, ht, List.map_map]
  congr 1
  apply congrArg (tailJet (diag 1 t))
  exact List.map_congr_left fun p _ => he p.jet

/-- Scaling the query scales both jet parts by one scalar per query. -/
theorem tailJet_scale (s : Qubit) (z : ℂ) (ps : List (Jet ℂ)) :
    tailJet (z • s) ps = (z ^ ps.length • (tailJet s ps).1, z ^ ps.length • (tailJet s ps).2) := by
  induction ps with
  | nil => simp [tailJet]
  | cons p ps ih =>
    simp [tailJet, jetMul, ih, smul_smul, ← smul_add, pow_succ, mul_comm]

/-- The larger-exponent eigenvalue, before the common scalar is removed. -/
noncomputable def eigen (θ : ℝ) : ℂ := signal θ 0 0

/-- The ratio of the two eigenvalues on the physical signal domain. -/
noncomputable def spectralPoint (θ : ℝ) : ℂ := eigen (-(2 * θ))

/-- Signal eigenvalues multiply according to angle addition. -/
theorem eigen_mul (a b : ℝ) : eigen a * eigen b = eigen (a + b) := by
  have h := congrArg (fun A : Qubit => A 0 0) (signal_mul a b)
  simpa [eigen, signal, diag, Matrix.mul_apply, Fin.sum_univ_two] using h

/-- Physical eigenvalues never vanish. -/
theorem eigen_ne_zero (θ : ℝ) : eigen θ ≠ 0 := by
  have h := eigen_mul θ (-θ)
  have h1 : eigen (θ + -θ) = 1 := by simp [eigen]
  rw [h1] at h
  exact fun hz => by simp [hz] at h

/-- The physical signal is a scalar times the normalized diagonal signal. -/
theorem signal_normalize (θ : ℝ) : signal θ = eigen θ • diag 1 (spectralPoint θ) := by
  have hz : eigen θ * spectralPoint θ = eigen (-θ) := by
    unfold spectralPoint
    rw [eigen_mul]
    congr 1
    ring
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [diag, signal, eigen] at hz ⊢
  exact hz.symm

/-- Relate the physical operator and derivative to the polynomial jet. -/
theorem Word.spectral_physical (w : Word) (θ : ℝ) :
    (let t := Polynomial.evalRingHom (spectralPoint θ)
     let j := jetMap t w.spectral
     eigen θ ^ w.queries • j.1 = w.eval θ 0 ∧
       JetHasDerivAt (w.eval θ) (eigen θ ^ w.queries • j.2)) := by
  have h := w.jet_physical θ
  rw [signal_normalize, tailJet_scale] at h
  simpa [Word.spectral_eval, jetMul, Word.queries, Matrix.mul_smul, ← smul_add] using h

/-- The available signal interval gives infinitely many distinct polynomial evaluation points. -/
theorem spectralPoint_infinite :
    (spectralPoint '' Set.Icc (0 : ℝ) Real.pi).Infinite := by
  have hsub : Set.Icc (-1 : ℝ) 1 ⊆
      Complex.re '' (spectralPoint '' Set.Icc (0 : ℝ) Real.pi) := by
    intro x hx
    refine ⟨spectralPoint (Real.arccos x / 2), ⟨Real.arccos x / 2, ?_, rfl⟩, ?_⟩
    · constructor
      · exact div_nonneg (Real.arccos_nonneg _) (by norm_num)
      · have h := Real.arccos_le_pi x
        linarith [Real.pi_pos]
    · unfold spectralPoint
      rw [show 2 * (Real.arccos x / 2) = Real.arccos x by ring]
      simp [eigen, signal, diag, Real.cos_arccos hx.1 hx.2]
  exact Set.Infinite.of_image Complex.re ((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono hsub)

/-- An all-signal zero derivative is an identically zero polynomial jet derivative. -/
theorem Word.spectral_deriv_zero (w : Word)
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (w.eval (Real.arccos x)) 0 0) :
    w.spectral.2 = 0 := by
  apply Matrix.ext
  intro i j
  change w.spectral.2 i j = 0
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply spectralPoint_infinite.mono
  rintro _ ⟨θ, hθ, rfl⟩
  have hp := (w.spectral_physical θ).2
  have hd := h (Real.cos θ) ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  rw [Real.arccos_cos hθ.1 hθ.2] at hd
  have he := congrArg (fun M : Qubit => M i j) (HasDerivAt.unique hp hd)
  change eigen θ ^ w.queries * (w.spectral.2 i j).eval (spectralPoint θ) = 0 at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (eigen_ne_zero θ))

/-- This is the coefficient of the largest Laurent exponent of the nominal word. -/
def Word.FullDegree (w : Word) : Prop :=
  w.spectral.1.map (Polynomial.evalRingHom 0) ≠ 0

/-- Nominal words of equal length that agree at every physical signal have equal spectral models. -/
theorem spectral_eq_of_same_length {u v : Word} (hq : u.queries = v.queries)
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, u.eval (Real.arccos x) 0 = v.eval (Real.arccos x) 0) :
    u.spectral.1 = v.spectral.1 := by
  apply Matrix.ext
  intro i j
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply spectralPoint_infinite.mono
  rintro _ ⟨θ, hθ, rfl⟩
  have he := h (Real.cos θ) ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  rw [Real.arccos_cos hθ.1 hθ.2] at he
  rw [← (u.spectral_physical θ).1, ← (v.spectral_physical θ).1, hq] at he
  have hentry : eigen θ ^ v.queries * (u.spectral.1 i j).eval (spectralPoint θ) =
      eigen θ ^ v.queries * (v.spectral.1 i j).eval (spectralPoint θ) :=
    congrArg (fun M : Qubit => M i j) he
  exact (Polynomial.eval_sub ..).trans
    (sub_eq_zero.mpr (mul_left_cancel₀ (pow_ne_zero _ (eigen_ne_zero θ)) hentry))

/-- Two removed powers of the common eigenvalue correspond to one polynomial power. -/
theorem eigen_sq_mul_point (θ : ℝ) : eigen θ ^ 2 * spectralPoint θ = 1 := by
  rw [spectralPoint, pow_two, eigen_mul, eigen_mul]
  rw [show θ + θ + -(2 * θ) = 0 by ring]
  simp [eigen]

/-- An equal physical word shorter by an even number loses the expected top exponents. -/
theorem spectral_eq_of_padding {u v : Word} (k : ℕ) (hq : u.queries = v.queries + 2 * k)
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, u.eval (Real.arccos x) 0 = v.eval (Real.arccos x) 0) :
    u.spectral.1 = (Polynomial.X : ℂ[X]) ^ k • v.spectral.1 := by
  apply Matrix.ext
  intro i j
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply spectralPoint_infinite.mono
  rintro _ ⟨θ, hθ, rfl⟩
  have he := h (Real.cos θ) ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  rw [Real.arccos_cos hθ.1 hθ.2] at he
  rw [← (u.spectral_physical θ).1, ← (v.spectral_physical θ).1] at he
  have hentry : eigen θ ^ u.queries * (u.spectral.1 i j).eval (spectralPoint θ) =
      eigen θ ^ v.queries * (v.spectral.1 i j).eval (spectralPoint θ) :=
    congrArg (fun M : Qubit => M i j) he
  have hpow : eigen θ ^ u.queries * spectralPoint θ ^ k = eigen θ ^ v.queries := by
    rw [hq, pow_add, pow_mul, mul_assoc, ← mul_pow, eigen_sq_mul_point, one_pow, mul_one]
  change ((u.spectral.1 i j) - Polynomial.X ^ k * v.spectral.1 i j).eval (spectralPoint θ) = 0
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  apply sub_eq_zero.mpr
  apply mul_left_cancel₀ (pow_ne_zero _ (eigen_ne_zero θ))
  rwa [← mul_assoc, hpow]

/-- A full-degree target cannot be an equal shorter word of the same parity. -/
theorem fullDegree_no_padding {u v : Word} (k : ℕ) (hk : 0 < k)
    (hq : u.queries = v.queries + 2 * k) (hf : u.FullDegree)
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, u.eval (Real.arccos x) 0 = v.eval (Real.arccos x) 0) :
    False := by
  apply hf
  rw [spectral_eq_of_padding k hq h]
  apply Matrix.ext
  intro i j
  change (Polynomial.X ^ k * v.spectral.1 i j).eval 0 = 0
  simp [zero_pow hk.ne']

/-- A fixed rank-one diagonal projection leaves only the first row. -/
theorem diag_projection_row (M : Qubit) (j : Fin 2) : (diag 1 0 * M) 1 j = 0 := by
  simp [diag, Matrix.mul_apply, Fin.sum_univ_two]

/-- A nonempty normalized tail and its derivative have zero second rows at the top coefficient. -/
theorem tailJet_top_row (p : Pulse) (ps : List Pulse) (j : Fin 2) :
    (tailJet (diag 1 0) ((p :: ps).map Pulse.jet)).1 1 j = 0 ∧
    (tailJet (diag 1 0) ((p :: ps).map Pulse.jet)).2 1 j = 0 := by
  simp [tailJet, jetMul, mul_assoc, ← Matrix.mul_add, diag_projection_row]

/-- With at least one signal, a full-degree word cannot be first-order robust. -/
theorem fullDegree_obstruction (w : Word) (hq : 0 < w.queries) (hfull : w.FullDegree)
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (w.eval (Real.arccos x)) 0 0) :
    False := by
  have hz := congrArg (fun M => M.map (Polynomial.evalRingHom (0 : ℂ)))
    (w.spectral_deriv_zero h)
  have hm := w.spectral_eval 0
  let T := tailJet (diag 1 0) (w.tail.map Pulse.jet)
  have hzero : (jetMul w.head.jet T).2 = 0 := by
    rw [← hm]
    simpa only [jetMap, Matrix.map_zero _ (map_zero (Polynomial.evalRingHom (0 : ℂ)))] using hz
  have hvalue : (jetMul w.head.jet T).1 ≠ 0 := by
    rw [← hm]
    exact hfull
  have hr (j : Fin 2) : T.1 1 j = 0 ∧ T.2 1 j = 0 := by
    unfold Word.queries at hq
    cases ht : w.tail with
    | nil => simp [ht] at hq
    | cons p ps => simpa only [T, ht] using tailJet_top_row p ps j
  have ha : phase (-w.head.angle) * phase w.head.angle = 1 := by simp [phase_mul]
  have he : (w.head.speed : ℝ) • (phaseGenerator * T.1) + T.2 = 0 := by
    have hh := congrArg (fun M : Qubit => phase (-w.head.angle) * M) hzero
    change phase (-w.head.angle) *
      (((w.head.speed : ℝ) • (phase w.head.angle * phaseGenerator)) * T.1 +
        phase w.head.angle * T.2) = phase (-w.head.angle) * 0 at hh
    simpa [Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, ← mul_assoc, ha] using hh
  have hs : (w.head.speed : ℂ) ≠ 0 := by
    unfold Pulse.speed
    cases w.head.negative <;> norm_num
  have hT : T.1 = 0 := by
    ext i j : 2
    fin_cases i
    · have hh := congrArg (fun M : Qubit => M 1 j) he
      have he' : (w.head.speed : ℂ) * T.1 0 j = 0 := by
        simpa [phaseGenerator, Matrix.mul_apply, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two, (hr j).2] using hh
      exact (mul_eq_zero.mp he').resolve_left hs
    · exact (hr j).1
  exact hvalue (by simp [jetMul, hT])

/-- A full-degree three-query input has one-query pairs of total compiled length seven. -/
theorem threeQuery_optimal (a b c d : ℝ) (hfull : (nominalWord a [b, c, d]).FullDegree) :
    (∃ w : Word, w.queries = 7 ∧ Implements w (nominalWord a [b, c, d])) ∧
      ∀ w : Word, Implements w (nominalWord a [b, c, d]) → 7 ≤ w.queries := by
  constructor
  · exact reconstruct_implements a [b, c, d] (by norm_num)
  · intro w hw
    have hd := fun x hx => (hw x hx).2
    have hm := physical_query_congruence w hd
    by_contra! hlt
    have hq : w.queries = 3 := by omega
    have he := spectral_eq_of_same_length (v := nominalWord a [b, c, d]) hq
      (fun x hx => (hw x hx).1)
    have hf : w.FullDegree := by
      unfold Word.FullDegree at *
      rwa [he]
    exact fullDegree_obstruction w (by omega) hf hd

/-- A full-degree five-query target requires at least seven robust queries. -/
theorem fiveQuery_at_least_seven (a b c d f g : ℝ)
    (hf : (nominalWord a [b, c, d, f, g]).FullDegree)
    (w : Word) (hw : Implements w (nominalWord a [b, c, d, f, g])) : 7 ≤ w.queries := by
  have hm := physical_query_congruence w (fun x hx => (hw x hx).2)
  by_contra! hlt
  have hq : w.queries = 3 := by omega
  apply fullDegree_no_padding 1 (by decide) _ hf (fun x hx => (hw x hx).1.symm)
  rw [hq]
  rfl

end QuasistaticQSP
