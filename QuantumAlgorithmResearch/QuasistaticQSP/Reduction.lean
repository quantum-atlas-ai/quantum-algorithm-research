import QuantumAlgorithmResearch.QuasistaticQSP.Spectral

/-!

# First-order reduction of adjacent zero-cosine phases
-/

open scoped Matrix.Norms.L2Operator Polynomial
open Matrix

namespace QuasistaticQSP

/-- A phase with a general first-order velocity, used to describe a shortened jet. -/
structure PhaseVelocity where
  angle : ℝ
  speed : ℝ

/-- The constant coefficient phase jet before polynomial lifting. -/
noncomputable def PhaseVelocity.jet (p : PhaseVelocity) : Jet ℂ :=
  (phase p.angle, p.speed • (phase p.angle * phaseGenerator))

/-- Embed a physical drift sign in the general velocity model. -/
def Pulse.velocity (p : Pulse) : PhaseVelocity := ⟨p.angle, p.speed⟩

/-- The velocity model is literally the physical pulse jet on a unit sign. -/
theorem Pulse.velocity_jet (p : Pulse) : p.velocity.jet = p.jet := rfl

/-- Constant first-order data as a polynomial jet. -/
noncomputable def PhaseVelocity.poly (p : PhaseVelocity) : Jet ℂ[X] := jetMap Polynomial.C p.jet

/-- The fixed query is constant in the drift variable. -/
noncomputable def queryJet : Jet ℂ[X] := (transfer, 0)

/-- Left/right association of a product of matrix jets is immaterial. -/
theorem jetMul_assoc {A : Type} [Semiring A] (u v w : Jet A) :
    jetMul (jetMul u v) w = jetMul u (jetMul v w) := by
  apply Prod.ext
  · exact mul_assoc _ _ _
  · change (u.2 * v.1 + u.1 * v.2) * w.1 + (u.1 * v.1) * w.2 =
      u.2 * (v.1 * w.1) + u.1 * (v.2 * w.1 + v.1 * w.2)
    simp only [add_mul, mul_add, mul_assoc, add_assoc]

/-- Simultaneously scale the value and derivative of a jet. -/
def jetScale {A : Type} [CommSemiring A] (c : A) (u : Jet A) : Jet A :=
  (c • u.1, c • u.2)

/-- A scalar factor in the left jet factors out of the product. -/
theorem jetScale_mul {A : Type} [CommSemiring A] (c : A) (u v : Jet A) :
    jetMul (jetScale c u) v = jetScale c (jetMul u v) := by
  simp [jetScale, jetMul, smul_add]

/-- A scalar factor in the right jet factors out of the product. -/
theorem jetMul_scale {A : Type} [CommSemiring A] (c : A) (u v : Jet A) :
    jetMul u (jetScale c v) = jetScale c (jetMul u v) := by
  simp [jetScale, jetMul, smul_add]

/-- The standard phase generator squares to minus the identity. -/
theorem phaseGenerator_sq : phaseGenerator * phaseGenerator = -(1 : Qubit) := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [phaseGenerator, Matrix.mul_apply, Fin.sum_univ_two]

/-- A vanishing cosine makes the corresponding phase a scalar generator. -/
theorem phase_of_cos_zero {a : ℝ} (ha : Real.cos a = 0) :
    phase a = (Real.sin a : ℂ) • phaseGenerator := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [phase, phaseGenerator, -Complex.ofReal_cos, ha]

/-- The constant-coefficient generator in the polynomial model. -/
noncomputable def polyGenerator : Matrix (Fin 2) (Fin 2) ℂ[X] := phaseGenerator.map Polynomial.C

/-- Applying two polynomial queries on the sides of the generator extracts one variable. -/
theorem transfer_generator : transfer * polyGenerator * transfer = (Polynomial.X : ℂ[X]) • polyGenerator := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [transfer, polyGenerator, phaseGenerator, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]

/-- A zero-cosine interior pulse can remove two nominal queries after one Laurent shift. -/
theorem transfer_phase_of_cos_zero (a : ℝ) (ha : Real.cos a = 0) :
    transfer * (phase a).map Polynomial.C * transfer =
      (Polynomial.X : ℂ[X]) • (phase a).map Polynomial.C := by
  have hh : (phase a).map Polynomial.C = Polynomial.C (Real.sin a : ℂ) • polyGenerator := by
    rw [phase_of_cos_zero ha]
    apply Matrix.ext
    intro i j
    exact map_mul (Polynomial.C : ℂ →+* ℂ[X]) _ _
  rw [hh, Matrix.mul_smul, Matrix.smul_mul, transfer_generator, smul_smul, smul_smul, mul_comm]

/-- Adjacent off-diagonal phases have a scalar product. -/
theorem pair_phase_scalar (a b : ℝ) (ha : Real.cos a = 0) (hb : Real.cos b = 0) :
    phase (a + b) = (-(Real.sin a : ℂ) * (Real.sin b : ℂ)) • (1 : Qubit) := by
  rw [← phase_mul, phase_of_cos_zero ha, phase_of_cos_zero hb, Matrix.smul_mul, Matrix.mul_smul,
    phaseGenerator_sq]
  simp [smul_smul]

/-- The analytic jet of two adjacent rotations adds the angles and velocities. -/
theorem phaseVelocity_mul (p q : PhaseVelocity) :
    jetMul p.jet q.jet = (PhaseVelocity.mk (p.angle + q.angle) (p.speed + q.speed)).jet := by
  have hc : phaseGenerator * phase q.angle = phase q.angle * phaseGenerator := by
    rw [phase_expand q.angle]
    simp [mul_add, add_mul]
  apply Prod.ext
  · exact phase_mul _ _
  · change (p.speed • (phase p.angle * phaseGenerator)) * phase q.angle +
      phase p.angle * (q.speed • (phase q.angle * phaseGenerator)) =
      (p.speed + q.speed) • (phase (p.angle + q.angle) * phaseGenerator)
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_assoc, hc, ← mul_assoc, phase_mul, add_smul]

/-- The polynomial containing a single constant phase matrix. -/
noncomputable def phasePoly (a : ℝ) : Matrix (Fin 2) (Fin 2) ℂ[X] :=
  (phase a).map Polynomial.C

/-- The temporal jet has the standard phase generator with its given real velocity. -/
theorem phaseVelocity_poly_derivative (p : PhaseVelocity) :
    p.poly.2 = Polynomial.C (p.speed : ℂ) • (phasePoly p.angle * polyGenerator) := by
  change (p.speed • (phase p.angle * phaseGenerator)).map Polynomial.C = _
  unfold phasePoly polyGenerator
  rw [← Matrix.map_mul (f := Polynomial.C)]
  apply Matrix.ext
  intro i j
  change Polynomial.C (p.speed • (phase p.angle * phaseGenerator) i j) =
    Polynomial.C (p.speed : ℂ) * Polynomial.C ((phase p.angle * phaseGenerator) i j)
  rw [Complex.real_smul, map_mul]

/-- Constant phase polynomials compose by angle addition. -/
theorem phasePoly_mul (a b : ℝ) : phasePoly a * phasePoly b = phasePoly (a + b) := by
  unfold phasePoly
  rw [← Matrix.map_mul (f := Polynomial.C), phase_mul]

/-- The zero-angle phase polynomial is the identity matrix. -/
@[simp] theorem phasePoly_zero : phasePoly 0 = 1 := by
  rw [phasePoly, phase_zero, Matrix.map_one _ (map_zero Polynomial.C) (map_one Polynomial.C)]

/-- All constant phase polynomials commute with the phase generator. -/
theorem polyGenerator_commute (a : ℝ) : polyGenerator * phasePoly a = phasePoly a * polyGenerator := by
  unfold polyGenerator phasePoly
  rw [← Matrix.map_mul (f := Polynomial.C), ← Matrix.map_mul (f := Polynomial.C)]
  congr 1
  rw [phase_expand a]
  simp [mul_add, add_mul]

/-- A sum of two off-diagonal phases commutes with the normalized signal. -/
theorem transfer_commute_pair (a b : ℝ) (ha : Real.cos a = 0) (hb : Real.cos b = 0) :
    transfer * (phasePoly a * phasePoly b) = (phasePoly a * phasePoly b) * transfer := by
  rw [phasePoly_mul]
  have h : phasePoly (a + b) =
      Polynomial.C (-(Real.sin a : ℂ) * (Real.sin b : ℂ)) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ[X]) := by
    unfold phasePoly
    rw [pair_phase_scalar a b ha hb, ← Matrix.map_one _ (map_zero Polynomial.C) (map_one Polynomial.C)]
    apply Matrix.ext
    intro i j
    exact map_mul (Polynomial.C : ℂ →+* ℂ[X]) _ _
  simp [h]

/-- Adjacent off-diagonal phases collapse to a one-query jet, adding the two velocities to its ends. -/
theorem adjacent_zero_collapse (a b : PhaseVelocity)
    (ha : Real.cos a.angle = 0) (hb : Real.cos b.angle = 0) :
    jetMul (jetMul (jetMul (jetMul queryJet a.poly) queryJet) b.poly) queryJet =
      jetScale Polynomial.X
        (jetMul (jetMul (PhaseVelocity.mk (a.angle + b.angle) b.speed).poly queryJet)
          (PhaseVelocity.mk 0 a.speed).poly) := by
  let A := phasePoly a.angle
  let B := phasePoly b.angle
  let T := transfer
  let J := polyGenerator
  have hA : T * A * T = (Polynomial.X : ℂ[X]) • A := transfer_phase_of_cos_zero a.angle ha
  have hB : T * B * T = (Polynomial.X : ℂ[X]) • B := transfer_phase_of_cos_zero b.angle hb
  have hT : T * (A * B) = (A * B) * T := transfer_commute_pair a.angle b.angle ha hb
  have hJ : J * B = B * J := polyGenerator_commute b.angle
  have hs : phasePoly (a.angle + b.angle) = A * B := (phasePoly_mul _ _).symm
  have hv : T * A * T * B * T = (Polynomial.X : ℂ[X]) • (A * B * T) := by
    rw [hA, Matrix.smul_mul, Matrix.smul_mul]
  have hd₁ : T * (A * J) * T * B * T = (Polynomial.X : ℂ[X]) • (A * B * T * J) := by
    calc
      _ = T * (A * J) * (T * B * T) := by simp only [mul_assoc]
      _ = (Polynomial.X : ℂ[X]) • (T * A * (J * B)) := by
        rw [hB, Matrix.mul_smul]
        simp only [mul_assoc]
      _ = _ := by
        rw [hJ]
        have he : T * A * (B * J) = T * (A * B) * J := by simp only [mul_assoc]
        rw [he, hT]
  have hd₂ : T * A * T * (B * J) * T = (Polynomial.X : ℂ[X]) • (A * B * J * T) := by
    rw [hA, Matrix.smul_mul, Matrix.smul_mul]
    simp only [mul_assoc]
  apply Prod.ext
  · change T * A * T * B * T = (Polynomial.X : ℂ[X]) • (phasePoly (a.angle + b.angle) * T * phasePoly 0)
    rw [phasePoly_zero, mul_one, hs, hv]
  · simp only [jetScale, jetMul, queryJet, zero_mul, mul_zero, zero_add, add_zero,
      phaseVelocity_poly_derivative]
    change ((T * (Polynomial.C (a.speed : ℂ) • (A * J)) * T) * B +
        (T * A * T) * (Polynomial.C (b.speed : ℂ) • (B * J))) * T =
      (Polynomial.X : ℂ[X]) •
        ((Polynomial.C (b.speed : ℂ) • (phasePoly (a.angle + b.angle) * J)) * T * phasePoly 0 +
          (phasePoly (a.angle + b.angle) * T) *
            (Polynomial.C (a.speed : ℂ) • (phasePoly 0 * J)))
    simp only [phasePoly_zero, hs, mul_one, one_mul, add_mul, Matrix.mul_smul, Matrix.smul_mul,
      hd₁, hd₂, smul_add, smul_smul, mul_comm Polynomial.X, add_comm]

end QuasistaticQSP
