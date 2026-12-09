import QuantumAlgorithmResearch.QuasistaticQSP.TopFactors

/-!

# Full-degree query lower bounds and the three- and five-query optima
-/

open scoped Matrix.Norms.L2Operator Polynomial
open Matrix

namespace QuasistaticQSP

/-- Multiply the gates of a polynomial or coefficient jet tape in execution order. -/
def jetProduct {A : Type} [Semiring A] (tape : List (Jet A)) : Jet A :=
  tape.foldr jetMul jetOne

/-- The product of consecutive portions of a tape is the product of their two jets. -/
theorem jetProduct_append {A : Type} [Semiring A] (xs ys : List (Jet A)) :
    jetProduct (xs ++ ys) = jetMul (jetProduct xs) (jetProduct ys) := by
  induction xs with
  | nil => change jetProduct ys = jetMul jetOne _; simp
  | cons p ps ih =>
    change jetMul p (jetProduct (ps ++ ys)) = _
    rw [ih, ← jetMul_assoc]
    rfl

/-- Realize the tail with a forward query before each phase. -/
noncomputable def spectralTape (ps : List Pulse) : List (Jet ℂ[X]) :=
  ps.flatMap (fun p => [queryJet, p.velocity.poly])

/-- Tape insertion preserves list joins. -/
theorem spectralTape_append (ps qs : List Pulse) :
    spectralTape (ps ++ qs) = spectralTape ps ++ spectralTape qs := by
  simp [spectralTape]

/-- The pulse tape is a literal realization of the previously verified spectral model. -/
theorem spectral_tape (w : Word) : w.spectral = jetProduct (w.head.velocity.poly :: spectralTape w.tail) := by
  have ht (ps : List Pulse) :
      tailJet transfer (ps.map (jetMap Polynomial.C ∘ Pulse.jet)) = jetProduct (spectralTape ps) := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      change jetMul (jetMul queryJet p.velocity.poly)
        (tailJet transfer (ps.map (jetMap Polynomial.C ∘ Pulse.jet))) =
        jetMul queryJet (jetMul p.velocity.poly (jetProduct (spectralTape ps)))
      rw [ih, jetMul_assoc]
  change jetMul w.head.velocity.poly
    (tailJet transfer (w.tail.map (jetMap Polynomial.C ∘ Pulse.jet))) =
    jetMul w.head.velocity.poly (jetProduct (spectralTape w.tail))
  rw [ht]

/-- Evaluating the polynomial query at zero gives its leading rank-one projection. -/
theorem queryJet_top : jetMap (Polynomial.evalRingHom 0) queryJet = (selectTop, 0) := by
  apply Prod.ext
  · ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [jetMap, queryJet, transfer, selectTop, diag]
  · exact Matrix.map_zero _ (map_zero (Polynomial.evalRingHom (0 : ℂ)))

/-- Constant phase jets are unchanged by polynomial evaluation at zero. -/
theorem pulseJet_top (p : Pulse) : jetMap (Polynomial.evalRingHom 0) p.velocity.poly = p.jet := by
  apply Prod.ext <;> apply Matrix.ext <;> intro i j <;>
    simp [PhaseVelocity.poly, jetMap, Pulse.velocity_jet]

/-- A nonzero top coefficient cannot have a zero derivative with an unchanged leading pulse. -/
theorem leading_pulse_obstruction (p : Pulse) (U : Jet ℂ)
    (h : (jetMul p.jet (jetMul (selectTop, 0) U)).2 = 0) :
    (jetMul p.jet (jetMul (selectTop, 0) U)).1 = 0 := by
  let V := jetMul (selectTop, 0) U
  have hv (j : Fin 2) : V.1 1 j = 0 ∧ V.2 1 j = 0 := by
    simp [V, jetMul, selectTop, diag_projection_row]
  have hr : phase (-p.angle) * phase p.angle = 1 := by simp [phase_mul]
  have hh := congrArg (fun M : Qubit => phase (-p.angle) * M) h
  change phase (-p.angle) * (((p.speed : ℝ) • (phase p.angle * phaseGenerator)) * V.1 +
      phase p.angle * V.2) = phase (-p.angle) * 0 at hh
  have hh' : (p.speed : ℝ) • (phaseGenerator * V.1) + V.2 = 0 := by
    simpa [Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, ← mul_assoc, hr] using hh
  have hs : (p.speed : ℂ) ≠ 0 := by
    unfold Pulse.speed
    cases p.negative <;> norm_num
  have hV : V.1 = 0 := by
    apply Matrix.ext
    intro i j
    fin_cases i
    · have hij := congrArg (fun M : Qubit => M 1 j) hh'
      have hc : (p.speed : ℂ) * V.1 0 j = 0 := by
        simpa [phaseGenerator, Matrix.mul_apply, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two, (hv j).2] using hij
      exact (mul_eq_zero.mp hc).resolve_left hs
    · exact (hv j).1
  change p.jet.1 * V.1 = 0
  simp [hV]

/-- The last column of a matrix times the top projection is zero. -/
theorem diag_projection_col (M : Qubit) (i : Fin 2) : (M * selectTop) i 1 = 0 := by
  simp [selectTop, diag, Matrix.mul_apply, Fin.sum_univ_two]

/-- A nonzero top coefficient cannot have a zero derivative with an unchanged trailing pulse. -/
theorem trailing_pulse_obstruction (p : Pulse) (U : Jet ℂ)
    (h : (jetMul (jetMul U (selectTop, 0)) p.jet).2 = 0) :
    (jetMul (jetMul U (selectTop, 0)) p.jet).1 = 0 := by
  let V := jetMul U (selectTop, 0)
  have hv (i : Fin 2) : V.1 i 1 = 0 ∧ V.2 i 1 = 0 := by
    simp [V, jetMul, diag_projection_col]
  have hr : phase p.angle * phase (-p.angle) = 1 := by simp [phase_mul]
  have hcomm : phase p.angle * phaseGenerator = phaseGenerator * phase p.angle := by
    rw [phase_expand p.angle]
    simp [Matrix.mul_add, Matrix.add_mul]
  have hh := congrArg (fun M : Qubit => M * phase (-p.angle)) h
  change (V.2 * phase p.angle +
      V.1 * ((p.speed : ℝ) • (phase p.angle * phaseGenerator))) * phase (-p.angle) =
        0 * phase (-p.angle) at hh
  have hh' : V.2 + (p.speed : ℝ) • (V.1 * phaseGenerator) = 0 := by
    simpa [hcomm, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, mul_assoc, hr] using hh
  have hs : (p.speed : ℂ) ≠ 0 := by
    unfold Pulse.speed
    cases p.negative <;> norm_num
  have hV : V.1 = 0 := by
    apply Matrix.ext
    intro i j
    fin_cases j
    · have hij := congrArg (fun M : Qubit => M i 1) hh'
      have hc : (p.speed : ℂ) * (-V.1 i 0) = 0 := by
        simpa [phaseGenerator, Matrix.mul_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, (hv i).2] using hij
      have hc' := (mul_eq_zero.mp hc).resolve_left hs
      simpa using hc'
    · exact (hv i).1
  change V.1 * p.jet.1 = 0
  simp [hV]

/-- One polynomial indeterminate can be cancelled from an equality of polynomial matrices. -/
theorem poly_smul_cancel {c : ℂ[X]} (hc : c ≠ 0)
    {A B : Matrix (Fin 2) (Fin 2) ℂ[X]} (h : c • A = c • B) : A = B := by
  apply Matrix.ext
  intro i j
  exact mul_left_cancel₀ hc (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ[X] => M i j) h)

/-- The empty tail has no gates. -/
@[simp] theorem spectralTape_nil : spectralTape [] = [] := rfl

/-- The normalized tape grows by a literal query and a constant phase jet. -/
@[simp] theorem spectralTape_cons (p : Pulse) (ps : List Pulse) :
    spectralTape (p :: ps) = queryJet :: p.velocity.poly :: spectralTape ps := rfl

/-- The nominal component of a lifted pulse is its constant phase polynomial. -/
theorem physical_poly_value (p : Pulse) : p.velocity.poly.1 = phasePoly p.angle := rfl

/-- Two non-adjacent off-diagonal pulses cause two factors of the Laurent variable. -/
theorem nonadjacent_top_loss (w : Word) (pre mid post : List Pulse) (p r q s : Pulse)
    (ht : w.tail = pre ++ p :: r :: (mid ++ q :: s :: post))
    (hp : Real.cos p.angle = 0) (hq : Real.cos q.angle = 0) :
    ∃ D : Matrix (Fin 2) (Fin 2) ℂ[X],
      w.spectral.1 = (Polynomial.X : ℂ[X]) ^ 2 • D := by
  let head := jetProduct (w.head.velocity.poly :: spectralTape pre)
  let between := jetProduct (r.velocity.poly :: spectralTape mid)
  let after := jetProduct (s.velocity.poly :: spectralTape post)
  let x : ℂ[X] := Polynomial.X
  have hspec : w.spectral.1 =
      head.1 * (transfer * phasePoly p.angle * transfer) * between.1 *
        (transfer * phasePoly q.angle * transfer) * after.1 := by
    rw [spectral_tape, ht]
    simp only [spectralTape_append, spectralTape_cons]
    have h : (w.head.velocity.poly :: (spectralTape pre ++
        queryJet :: p.velocity.poly :: queryJet :: r.velocity.poly ::
        (spectralTape mid ++ queryJet :: q.velocity.poly :: queryJet :: s.velocity.poly :: spectralTape post))) =
        (w.head.velocity.poly :: spectralTape pre) ++ [queryJet, p.velocity.poly, queryJet] ++
          (r.velocity.poly :: spectralTape mid) ++ [queryJet, q.velocity.poly, queryJet] ++
          (s.velocity.poly :: spectralTape post) := by simp [List.append_assoc]
    rw [h]
    simp only [head, between, after, jetProduct_append, jetMul]
    simp only [jetProduct, List.foldr_cons, List.foldr_nil, jetOne, jetMul, queryJet,
      physical_poly_value, mul_one, mul_assoc]
  refine ⟨head.1 * phasePoly p.angle * between.1 * phasePoly q.angle * after.1, ?_⟩
  rw [hspec, show transfer * phasePoly p.angle * transfer = x • phasePoly p.angle from
      transfer_phase_of_cos_zero p.angle hp,
    show transfer * phasePoly q.angle * transfer = x • phasePoly q.angle from
      transfer_phase_of_cos_zero q.angle hq]
  simp only [x, Matrix.mul_smul, Matrix.smul_mul, smul_smul, pow_two]

/-- The shorter jet obtained by replacing the central adjacent off-diagonal pair. -/
noncomputable def adjTape (p q : Pulse) : List (Jet ℂ[X]) :=
  [(PhaseVelocity.mk (p.angle + q.angle) (q.speed : ℝ)).poly, queryJet,
    (PhaseVelocity.mk 0 (p.speed : ℝ)).poly]

/-- The whole adjacent-degenerate jet loses precisely a polynomial factor. -/
theorem adjacent_tape_collapse (w : Word) (pre post : List Pulse) (p q r : Pulse)
    (ht : w.tail = pre ++ p :: q :: r :: post)
    (hp : Real.cos p.angle = 0) (hq : Real.cos q.angle = 0) :
    w.spectral = jetScale (Polynomial.X : ℂ[X])
      (jetProduct ((w.head.velocity.poly :: spectralTape pre) ++
        adjTape p q ++ r.velocity.poly :: spectralTape post)) := by
  rw [spectral_tape, ht, spectralTape_append]
  simp only [spectralTape_cons]
  have h : (w.head.velocity.poly :: (spectralTape pre ++
      queryJet :: p.velocity.poly :: queryJet :: q.velocity.poly ::
      queryJet :: r.velocity.poly :: spectralTape post)) =
      (w.head.velocity.poly :: spectralTape pre) ++
        [queryJet, p.velocity.poly, queryJet, q.velocity.poly, queryJet] ++
        r.velocity.poly :: spectralTape post := by simp [List.append_assoc]
  rw [h]
  simp only [jetProduct_append]
  have hcentral :
      jetProduct [queryJet, p.velocity.poly, queryJet, q.velocity.poly, queryJet] =
        jetScale (Polynomial.X : ℂ[X]) (jetProduct (adjTape p q)) := by
    have hr := adjacent_zero_collapse p.velocity q.velocity hp hq
    simpa only [adjTape, Pulse.velocity, jetProduct, List.foldr_cons, List.foldr_nil,
      jetMul_one, jetMul_assoc] using hr
  rw [hcentral, jetMul_scale, jetScale_mul]

/-- The top coefficient vanishes for a tape with zero derivative and one retained endpoint. -/
theorem lead_tape_top_zero (p : Pulse) (js : List (Jet ℂ[X]))
    (h : (jetProduct (p.velocity.poly :: queryJet :: js)).2 = 0) :
    (jetProduct (p.velocity.poly :: queryJet :: js)).1.map (Polynomial.evalRingHom 0) = 0 := by
  let f := Polynomial.evalRingHom (0 : ℂ)
  have he : jetMap f (jetProduct (p.velocity.poly :: queryJet :: js)) =
      jetMul p.jet (jetMul (selectTop, 0) (jetMap f (jetProduct js))) := by
    change jetMap f (jetMul p.velocity.poly (jetMul queryJet (jetProduct js))) = _
    rw [jetMap_mul, jetMap_mul, pulseJet_top, queryJet_top]
  have hd := congrArg Prod.snd he
  change (jetProduct (p.velocity.poly :: queryJet :: js)).2.map f = _ at hd
  rw [h, Matrix.map_zero _ (map_zero f)] at hd
  exact (congrArg Prod.fst he).trans (leading_pulse_obstruction _ _ hd.symm)

/-- The local obstruction also applies to the trailing endpoint of a tape. -/
theorem trail_tape_top_zero (p : Pulse) (js : List (Jet ℂ[X]))
    (h : (jetProduct (js ++ [queryJet, p.velocity.poly])).2 = 0) :
    (jetProduct (js ++ [queryJet, p.velocity.poly])).1.map (Polynomial.evalRingHom 0) = 0 := by
  let f := Polynomial.evalRingHom (0 : ℂ)
  have he : jetMap f (jetProduct (js ++ [queryJet, p.velocity.poly])) =
      jetMul (jetMul (jetMap f (jetProduct js)) (selectTop, 0)) p.jet := by
    rw [jetProduct_append]
    change jetMap f (jetMul (jetProduct js) (jetMul queryJet (jetMul p.velocity.poly jetOne))) = _
    rw [jetMul_one, jetMap_mul, jetMap_mul, pulseJet_top, queryJet_top, jetMul_assoc]
  have hd := congrArg Prod.snd he
  change (jetProduct (js ++ [queryJet, p.velocity.poly])).2.map f = _ at hd
  rw [h, Matrix.map_zero _ (map_zero f)] at hd
  exact (congrArg Prod.fst he).trans (trailing_pulse_obstruction _ _ hd.symm)

/-- A full-degree nominal word with at least three queries admits no robust word two queries longer. -/
theorem robust_extra_two_impossible (w nominal : Word) (hminimum : 3 ≤ nominal.queries)
    (hfull : nominal.FullDegree) (hcount : w.queries = nominal.queries + 2)
    (hw : Implements w nominal) : False := by
  have htail : w.tail ≠ [] := by
    intro hz
    have he : w.queries = 0 := by simp [Word.queries, hz]
    omega
  let inter := w.tail.dropLast
  let last := w.tail.getLast htail
  have ht : w.tail = inter ++ [last] := (List.dropLast_append_getLast htail).symm
  have hpad : w.spectral.1 = (Polynomial.X : ℂ[X]) • nominal.spectral.1 := by
    simpa only [pow_one] using spectral_eq_of_padding 1 (by simpa using hcount)
      (fun x hx => (hw x hx).1)
  have hd := w.spectral_deriv_zero (fun x hx => (hw x hx).2)
  have top_zero (D : Matrix (Fin 2) (Fin 2) ℂ[X]) :
      ((Polynomial.X : ℂ[X]) • D).map (Polynomial.evalRingHom 0) = 0 := by
    apply Matrix.ext
    intro i j
    change (Polynomial.X * D i j).eval 0 = 0
    simp
  obtain ⟨pre, mid, post, p, q, hi, hp, hq⟩ := top_two_zero_pulses w inter last ht
    (by rw [hpad]; exact top_zero _) hd
  obtain ⟨r, rs, hs⟩ : ∃ r rs, post ++ [last] = r :: rs :=
    List.exists_cons_of_ne_nil (by simp)
  cases mid with
  | cons m ms =>
    have ht' : w.tail = pre ++ p :: m :: (ms ++ q :: r :: rs) := by
      rw [ht, hi]
      simp only [List.append_assoc, List.cons_append, hs]
    obtain ⟨D, hD⟩ := nonadjacent_top_loss w pre ms rs p m q r ht' hp hq
    have hnom : nominal.spectral.1 = (Polynomial.X : ℂ[X]) • D := by
      apply poly_smul_cancel Polynomial.X_ne_zero
      rw [← hpad, hD, smul_smul, pow_two]
    apply hfull
    rw [hnom]
    exact top_zero D
  | nil =>
    have ht' : w.tail = pre ++ p :: q :: r :: rs := by
      rw [ht, hi]
      simp only [List.nil_append, List.append_assoc, List.cons_append, hs]
    let tape := (w.head.velocity.poly :: spectralTape pre) ++ adjTape p q ++ r.velocity.poly :: spectralTape rs
    have hc : w.spectral = jetScale (Polynomial.X : ℂ[X]) (jetProduct tape) :=
      adjacent_tape_collapse w pre rs p q r ht' hp hq
    have hnom : nominal.spectral.1 = (jetProduct tape).1 := by
      apply poly_smul_cancel Polynomial.X_ne_zero
      rw [← hpad]
      exact congrArg Prod.fst hc
    have hz : (jetProduct tape).2 = 0 := by
      apply poly_smul_cancel (c := (Polynomial.X : ℂ[X])) Polynomial.X_ne_zero
      rw [smul_zero]
      exact (congrArg Prod.snd hc).symm.trans hd
    apply hfull
    rw [hnom]
    cases pre with
    | cons first rest =>
      exact lead_tape_top_zero w.head _ hz
    | nil =>
      cases post with
      | nil =>
        have he : w.queries = 3 := by simp [Word.queries, ht, hi]
        omega
      | cons first rest =>
        have he := List.cons.inj (show first :: (rest ++ [last]) = r :: rs from hs)
        have hshape : tape = (([w.head.velocity.poly] ++ adjTape p q ++
            first.velocity.poly :: spectralTape rest)) ++ [queryJet, last.velocity.poly] := by
          simp only [tape, ← he.1, ← he.2, spectralTape_append, spectralTape_cons,
            spectralTape_nil, List.nil_append, List.append_assoc, List.cons_append]
        rw [hshape] at hz ⊢
        exact trail_tape_top_zero last _ hz

/-- Odd full-degree targets require a strict query increase, of at least four when the degree is at least three. -/
theorem fullDegree_robust_gap (w nominal : Word)
    (hodd : nominal.queries % 2 = 1) (hf : nominal.FullDegree) (hw : Implements w nominal) :
    nominal.queries < w.queries ∧ (3 ≤ nominal.queries → nominal.queries + 4 ≤ w.queries) := by
  have hder := fun x hx => (hw x hx).2
  have hm := physical_query_congruence w hder
  have hn : nominal.queries < w.queries := by
    by_contra! h
    rcases lt_or_eq_of_le h with hlt | he
    · let k := (nominal.queries - w.queries) / 2
      have hk : 0 < k := by dsimp [k]; omega
      have hq : nominal.queries = w.queries + 2 * k := by dsimp [k]; omega
      exact fullDegree_no_padding k hk hq hf (fun x hx => (hw x hx).1.symm)
    · have hv := spectral_eq_of_same_length he (fun x hx => (hw x hx).1)
      have hfull : w.FullDegree := by unfold Word.FullDegree at *; rwa [hv]
      exact fullDegree_obstruction w (by omega) hfull hder
  refine ⟨hn, fun hmin => ?_⟩
  by_contra! hlt
  have hq : w.queries = nominal.queries + 2 := by omega
  exact robust_extra_two_impossible w nominal hmin hf hq hw

/-- Eleven queries are necessary and sufficient for a full-degree five-query input. -/
theorem fiveQuery_optimal (a b c d f g : ℝ)
    (hf : (nominalWord a [b, c, d, f, g]).FullDegree) :
    (∃ w : Word, w.queries = 11 ∧ Implements w (nominalWord a [b, c, d, f, g])) ∧
      ∀ w : Word, Implements w (nominalWord a [b, c, d, f, g]) → 11 ≤ w.queries := by
  refine ⟨fiveQuery_at_most_eleven a b c d f g, ?_⟩
  intro w hw
  have hmod := physical_query_congruence w (fun x hx => (hw x hx).2)
  have hlow := fiveQuery_at_least_seven a b c d f g hf w hw
  by_contra! hlt
  have hq : w.queries = 7 := by omega
  exact robust_extra_two_impossible w (nominalWord a [b, c, d, f, g])
    (by change 3 ≤ 5; decide) hf (by change w.queries = 7; exact hq) hw

end QuasistaticQSP
