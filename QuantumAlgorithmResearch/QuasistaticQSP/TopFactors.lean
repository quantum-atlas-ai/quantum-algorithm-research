import QuantumAlgorithmResearch.QuasistaticQSP.Reduction

/-!

# Highest Laurent coefficient and its nondegeneracy criterion
-/

open scoped Matrix.Norms.L2Operator Polynomial
open Matrix

namespace QuasistaticQSP

/-- The neutral matrix jet. -/
def jetOne {A : Type} [Semiring A] : Jet A := (1, 0)

/-- Multiplication by the neutral jet on the left preserves the value and derivative. -/
@[simp] theorem jetOne_mul {A : Type} [Semiring A] (u : Jet A) :
    jetMul jetOne u = u := by simp [jetOne, jetMul]

/-- Multiplication by the neutral jet on the right preserves the value and derivative. -/
@[simp] theorem jetMul_one {A : Type} [Semiring A] (u : Jet A) :
    jetMul u jetOne = u := by simp [jetOne, jetMul]

/-- Insert the same query between each pair in a joined list of pulse jets. -/
theorem tailJet_append {A : Type} [Semiring A] (s : Matrix (Fin 2) (Fin 2) A)
    (xs ys : List (Jet A)) :
    tailJet s (xs ++ ys) = jetMul (tailJet s xs) (tailJet s ys) := by
  induction xs with
  | nil =>
    change tailJet s ys = jetMul jetOne (tailJet s ys)
    simp
  | cons p ps ih =>
    simp only [List.cons_append, tailJet, ih, jetMul_assoc]

/-- Top Laurent coefficients select the positive-signal eigenspace. -/
def selectTop : Qubit := diag 1 0

/-- The scalar top-factor jet of each internal pulse. -/
noncomputable def Pulse.cosJet (p : Pulse) : ℂ × ℂ :=
  ((Real.cos p.angle : ℂ), -(p.speed : ℂ) * (Real.sin p.angle : ℂ))

/-- Collect the product of cosines and its derivative over the internal pulses. -/
noncomputable def cosJetProd : List Pulse → ℂ × ℂ
  | [] => (1, 0)
  | p :: ps =>
    let c := cosJetProd ps
    (p.cosJet.1 * c.1, p.cosJet.2 * c.1 + p.cosJet.1 * c.2)

/-- The projection between two signals retains precisely one cosine factor and its derivative. -/
theorem selectTop_phase (p : Pulse) :
    jetMul (jetMul (selectTop, 0) p.jet) (selectTop, 0) =
      (p.cosJet.1 • selectTop, p.cosJet.2 • selectTop) := by
  apply Prod.ext <;> ext i j : 2 <;> fin_cases i <;> fin_cases j <;>
    simp [jetMul, selectTop, diag, phase, Pulse.jet, Pulse.cosJet, phaseGenerator]

/-- The interior part of the top coefficient is a scalar jet times one projection. -/
theorem selectTop_product (ps : List Pulse) :
    jetMul (tailJet selectTop (ps.map Pulse.jet)) (selectTop, 0) =
      ((cosJetProd ps).1 • selectTop, (cosJetProd ps).2 • selectTop) := by
  induction ps with
  | nil => change jetMul jetOne (selectTop, 0) = _; simp [cosJetProd]
  | cons p ps ih =>
    have hsv (M : Qubit) (c : ℂ) :
        M * (c • selectTop) = c • (M * selectTop) := by simp
    change jetMul (jetMul (jetMul (selectTop, 0) p.jet) (tailJet selectTop (ps.map Pulse.jet)))
      (selectTop, 0) = _
    rw [jetMul_assoc, ih]
    have hval : (selectTop * p.jet.1) * selectTop = p.cosJet.1 • selectTop :=
      congrArg Prod.fst (selectTop_phase p)
    have hder : (selectTop * p.jet.2) * selectTop = p.cosJet.2 • selectTop := by
      have h := congrArg Prod.snd (selectTop_phase p)
      simpa [jetMul] using h
    change ((selectTop * p.jet.1) * ((cosJetProd ps).1 • selectTop),
      ((0 * p.jet.1 + selectTop * p.jet.2) * ((cosJetProd ps).1 • selectTop)) +
        (selectTop * p.jet.1) * ((cosJetProd ps).2 • selectTop)) = _
    simp only [zero_mul, zero_add, hsv, hval, hder, cosJetProd, smul_smul, add_smul, mul_comm]

/-- Leading coefficient factoring retains the two endpoint phase jets. -/
theorem spectral_top_factor (w : Word) (inter : List Pulse) (last : Pulse)
    (ht : w.tail = inter ++ [last]) :
    jetMap (Polynomial.evalRingHom 0) w.spectral =
      jetMul (jetMul w.head.jet
        ((cosJetProd inter).1 • selectTop, (cosJetProd inter).2 • selectTop)) last.jet := by
  rw [Word.spectral_eval, ht]
  change jetMul w.head.jet (tailJet selectTop ((inter ++ [last]).map Pulse.jet)) = _
  rw [List.map_append, tailJet_append]
  change jetMul w.head.jet
      (jetMul (tailJet selectTop (inter.map Pulse.jet))
        (jetMul (jetMul (selectTop, 0) last.jet) jetOne)) = _
  rw [jetMul_one, ← jetMul_assoc (tailJet selectTop (inter.map Pulse.jet)),
    selectTop_product, ← jetMul_assoc]

/-- The derivative of a cosine at an internal zero is nonzero for a unit-speed physical pulse. -/
theorem cosJet_simple (p : Pulse) (h : p.cosJet.1 = 0) : p.cosJet.2 ≠ 0 := by
  change (Real.cos p.angle : ℂ) = 0 at h
  have hc : Real.cos p.angle = 0 := by
    exact_mod_cast h
  have hs : Real.sin p.angle ≠ 0 := by
    intro hz
    have hh := Real.sin_sq_add_cos_sq p.angle
    simp [hc, hz] at hh
  have hv : (p.speed : ℂ) ≠ 0 := by unfold Pulse.speed; cases p.negative <;> norm_num
  exact mul_ne_zero (neg_ne_zero.mpr hv) (by exact_mod_cast hs)

/-- If the scalar top coefficient vanishes then at least one internal cosine vanishes. -/
theorem cosJetProd_has_zero (ps : List Pulse) (h : (cosJetProd ps).1 = 0) :
    ∃ p ∈ ps, p.cosJet.1 = 0 := by
  induction ps with
  | nil => simp [cosJetProd] at h
  | cons p ps ih =>
    rcases mul_eq_zero.mp h with hp | hps
    · exact ⟨p, List.mem_cons_self, hp⟩
    · obtain ⟨q, hq, hv⟩ := ih hps
      exact ⟨q, List.mem_cons_of_mem _ hq, hv⟩

/-- Simultaneous vanishing of the value and derivative locates two distinct internal positions. -/
theorem cosJetProd_has_two_zero (ps : List Pulse)
    (h0 : (cosJetProd ps).1 = 0) (h1 : (cosJetProd ps).2 = 0) :
    ∃ pre mid post p q, ps = pre ++ p :: (mid ++ q :: post) ∧
      p.cosJet.1 = 0 ∧ q.cosJet.1 = 0 := by
  induction ps with
  | nil => simp [cosJetProd] at h0
  | cons p ps ih =>
    by_cases hp : p.cosJet.1 = 0
    · change p.cosJet.2 * (cosJetProd ps).1 + p.cosJet.1 * (cosJetProd ps).2 = 0 at h1
      rw [hp, zero_mul, add_zero] at h1
      obtain ⟨q, hq, hq0⟩ := cosJetProd_has_zero ps ((mul_eq_zero.mp h1).resolve_left (cosJet_simple p hp))
      obtain ⟨mid, post, he⟩ := List.append_of_mem hq
      exact ⟨[], mid, post, p, q, by simp only [he, List.nil_append], hp, hq0⟩
    · have hps0 : (cosJetProd ps).1 = 0 := (mul_eq_zero.mp h0).resolve_left hp
      change p.cosJet.2 * (cosJetProd ps).1 + p.cosJet.1 * (cosJetProd ps).2 = 0 at h1
      rw [hps0, mul_zero, zero_add] at h1
      obtain ⟨pre, mid, post, q, r, he, hq, hr⟩ :=
        ih hps0 ((mul_eq_zero.mp h1).resolve_left hp)
      exact ⟨p :: pre, mid, post, q, r, congrArg (List.cons p) he, hq, hr⟩

/-- Negating the angle and velocity gives the inverse jet of a phase. -/
theorem inverse_velocity_jet (p : PhaseVelocity) :
    jetMul (PhaseVelocity.mk (-p.angle) (-p.speed)).jet p.jet = jetOne ∧
      jetMul p.jet (PhaseVelocity.mk (-p.angle) (-p.speed)).jet = jetOne := by
  constructor <;> rw [phaseVelocity_mul] <;> simp [PhaseVelocity.jet, jetOne]

/-- A top Laurent jet that vanishes gives two zero-cosine internal positions. -/
theorem top_two_zero_pulses (w : Word) (inter : List Pulse) (last : Pulse)
    (ht : w.tail = inter ++ [last])
    (h0 : w.spectral.1.map (Polynomial.evalRingHom 0) = 0) (h1 : w.spectral.2 = 0) :
    ∃ pre mid post p q, inter = pre ++ p :: (mid ++ q :: post) ∧
      Real.cos p.angle = 0 ∧ Real.cos q.angle = 0 := by
  let A := w.head.velocity
  let B := last.velocity
  let ai := (PhaseVelocity.mk (-A.angle) (-A.speed)).jet
  let bi := (PhaseVelocity.mk (-B.angle) (-B.speed)).jet
  let P : Jet ℂ := ((cosJetProd inter).1 • selectTop, (cosJetProd inter).2 • selectTop)
  have hz : jetMap (Polynomial.evalRingHom 0) w.spectral = ((0 : Qubit), (0 : Qubit)) := by
    apply Prod.ext
    · exact h0
    · change w.spectral.2.map (Polynomial.evalRingHom 0) = 0
      rw [h1, Matrix.map_zero _ (map_zero (Polynomial.evalRingHom (0 : ℂ)))]
  rw [spectral_top_factor w inter last ht] at hz
  change jetMul (jetMul A.jet P) B.jet = ((0 : Qubit), (0 : Qubit)) at hz
  have hp : P = ((0 : Qubit), (0 : Qubit)) := by
    calc
      P = jetMul (jetMul ai (jetMul (jetMul A.jet P) B.jet)) bi := by
        rw [← jetMul_assoc ai, ← jetMul_assoc ai, (inverse_velocity_jet A).1, jetOne_mul,
          jetMul_assoc P, (inverse_velocity_jet B).2, jetMul_one]
      _ = _ := by rw [hz]; simp [jetMul]
  have hP0 := congrArg (fun j : Jet ℂ => j.1 0 0) hp
  have hP1 := congrArg (fun j : Jet ℂ => j.2 0 0) hp
  have hc0 : (cosJetProd inter).1 = 0 := by simpa [P, selectTop, diag] using hP0
  have hc1 : (cosJetProd inter).2 = 0 := by simpa [P, selectTop, diag] using hP1
  obtain ⟨pre, mid, post, p, q, he, hp, hq⟩ := cosJetProd_has_two_zero inter hc0 hc1
  refine ⟨pre, mid, post, p, q, he, ?_, ?_⟩
  · change (Real.cos p.angle : ℂ) = 0 at hp
    exact_mod_cast hp
  · change (Real.cos q.angle : ℂ) = 0 at hq
    exact_mod_cast hq

/-- The top Laurent coefficient is nonzero exactly when all internal cosines are nonzero. -/
theorem fullDegree_iff_internal_cos (w : Word) (inter : List Pulse) (last : Pulse)
    (ht : w.tail = inter ++ [last]) :
    w.FullDegree ↔ ∀ p ∈ inter, Real.cos p.angle ≠ 0 := by
  have hh := congrArg Prod.fst (spectral_top_factor w inter last ht)
  change w.spectral.1.map (Polynomial.evalRingHom 0) =
    phase w.head.angle * ((cosJetProd inter).1 • selectTop) * phase last.angle at hh
  have hsel : selectTop ≠ 0 := by
    intro hz
    have he := congrArg (fun M : Qubit => M 0 0) hz
    norm_num [selectTop, diag] at he
  have hp (ps : List Pulse) (p : Pulse) (hmem : p ∈ ps) (h : Real.cos p.angle = 0) :
      (cosJetProd ps).1 = 0 := by
    induction ps with
    | nil => simp at hmem
    | cons q qs ih =>
      change q.cosJet.1 * (cosJetProd qs).1 = 0
      rcases List.mem_cons.mp hmem with rfl | hmem
      · simp [Pulse.cosJet, -Complex.ofReal_cos, h]
      · rw [ih hmem, mul_zero]
  constructor
  · intro h p hm hc
    apply h
    rw [hh, hp inter p hm hc, zero_smul, mul_zero, zero_mul]
  · intro h hz
    rw [hh] at hz
    have hn := congrArg (fun M : Qubit => ‖M‖) hz
    rw [norm_unitary_right _ (phase_unitary _), norm_unitary_left (phase_unitary _) _,
      norm_smul, norm_zero] at hn
    have hc : (cosJetProd inter).1 = 0 :=
      norm_eq_zero.mp ((mul_eq_zero.mp hn).resolve_right (norm_pos_iff.mpr hsel).ne')
    obtain ⟨p, hm, hc'⟩ := cosJetProd_has_zero inter hc
    change (Real.cos p.angle : ℂ) = 0 at hc'
    exact h p hm (by exact_mod_cast hc')

end QuasistaticQSP
