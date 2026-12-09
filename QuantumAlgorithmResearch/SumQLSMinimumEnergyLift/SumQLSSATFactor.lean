module

public import QuantumAlgorithmResearch.SumQLSMinimumEnergyLift.SumQLSLocalSAT
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Positivity

/-!

# Rectangular SAT lift and decoded verification
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

noncomputable section

open scoped Matrix BigOperators

namespace SumQLSSat

open SumQLSRound2 (columnMass columnMass_eq_gram rowProjection)

/-- The direct sum of the factor registers, indexed by the measured clause label. -/
def block {J S : Type*} [DecidableEq J] (U : J → Matrix S S ℂ) : Matrix (J × S) (J × S) ℂ :=
  fun j k => if j.1 = k.1 then U j.1 j.2 k.2 else 0

/-- Adjoint acts separately on the clause blocks. -/
theorem block_adj {J S : Type*} [DecidableEq J] (U : J → Matrix S S ℂ) :
    (block U)ᴴ = block (fun j => (U j)ᴴ) := by
  ext ⟨j, s⟩ ⟨k, t⟩
  by_cases h : j = k
  · subst k
    simp [block, Matrix.conjTranspose_apply]
  · simp [block, Matrix.conjTranspose_apply, h, Ne.symm h]

/-- Composing clause-controlled operations composes the corresponding blocks. -/
theorem block_mul {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S]
    (U V : J → Matrix S S ℂ) :
    block U * block V = block (fun j => U j * V j) := by
  classical
  ext ⟨j, s⟩ ⟨k, t⟩
  simp only [Matrix.mul_apply, block, Fintype.sum_prod_type]
  have h (p : J) : (∑ z : S, (if j = p then U j s z else 0) *
      (if p = k then V p z t else 0)) =
      if j = p then ∑ z : S, U j s z * (if j = k then V j z t else 0) else 0 := by
    by_cases hj : j = p
    · subst p
      simp
    · simp [hj]
  simp only [h, Fintype.sum_ite_eq]
  by_cases hj : j = k <;> simp [hj]

/-- The identity on every block is the joint identity. -/
theorem block_one {J S : Type*} [DecidableEq J] [DecidableEq S] :
    block (fun _ : J => (1 : Matrix S S ℂ)) = 1 := by
  ext ⟨j, s⟩ ⟨k, t⟩
  simp [block, Matrix.one_apply, Prod.mk.injEq, ite_and]

/-- The inverse positive square root followed by any local factor gives its polar unitary. -/
def polar {n : ℕ} (δ : ℝ) (c : Clause n) (B : Matrix (Assignment n) (Assignment n) ℂ) :
    Matrix (Assignment n) (Assignment n) ℂ :=
  xDiagonal (fun s => (Real.sqrt (δ + badWeight c s))⁻¹) * B

/-- The factorization identity alone makes the polar decoder a unitary. -/
theorem polar_unitary {n : ℕ} (δ : ℝ) (hδ : 0 < δ) (c : Clause n)
    (B : Matrix (Assignment n) (Assignment n) ℂ) (hB : B * Bᴴ = localTerm δ c) :
    polar δ c B * (polar δ c B)ᴴ = 1 ∧ (polar δ c B)ᴴ * polar δ c B = 1 := by
  let f (s : Assignment n) := (Real.sqrt (δ + badWeight c s))⁻¹
  have hpos (s : Assignment n) : 0 < δ + badWeight c s := by
    unfold badWeight
    split <;> positivity
  have hv (s : Assignment n) : f s * (δ + badWeight c s) * f s = 1 := by
    have hs := Real.sqrt_pos.2 (hpos s)
    have hsq := Real.mul_self_sqrt (hpos s).le
    unfold f
    rw [← hsq]
    simp [ne_of_gt hs]
  have hu : polar δ c B * (polar δ c B)ᴴ = 1 := by
    change (xDiagonal f * B) * (xDiagonal f * B)ᴴ = 1
    calc
      _ = xDiagonal f * (B * Bᴴ) * xDiagonal f := by
        simp only [Matrix.conjTranspose_mul, xDiagonal_adjoint, Matrix.mul_assoc]
      _ = _ := by simp [hB, localTerm, xDiagonal_mul, hv, xDiagonal_one]
  exact ⟨hu, mul_eq_one_comm.mp hu⟩

/-- The rectangular factor in label and X-assignment coordinates. -/
def diagonalFactor {n m : ℕ} (F : Formula n m) (δ : ℝ) :
    Matrix (Assignment n) (Fin m × Assignment n) ℂ :=
  fun s js => if s = js.2 then (Real.sqrt (δ + badWeight (F js.1) s) : ℂ) else 0

/-- Per-label polar decoding first applies the local factor unitary, then the Walsh transform. -/
def decoder {n m : ℕ} (U : Fin m → Matrix (Assignment n) (Assignment n) ℂ) :
    Matrix (Fin m × Assignment n) (Fin m × Assignment n) ℂ :=
  block (fun j => walsh n * U j)

/-- The decoder is unitary when the individual polar factors are unitary. -/
theorem decoder_unitary {n m : ℕ} (U : Fin m → Matrix (Assignment n) (Assignment n) ℂ)
    (hU : ∀ j, U j * (U j)ᴴ = 1 ∧ (U j)ᴴ * U j = 1) :
    decoder U * (decoder U)ᴴ = 1 ∧ (decoder U)ᴴ * decoder U = 1 := by
  have h₁ (j : Fin m) : (walsh n * U j) * (walsh n * U j)ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, walsh_adjoint, ← Matrix.mul_assoc _ (U j)ᴴ,
      Matrix.mul_assoc (walsh n), (hU j).1, Matrix.mul_one, walsh_square]
  have h₂ (j : Fin m) : (walsh n * U j)ᴴ * (walsh n * U j) = 1 := by
    rw [Matrix.conjTranspose_mul, walsh_adjoint, Matrix.mul_assoc, ← Matrix.mul_assoc (walsh n),
      walsh_square, Matrix.one_mul, (hU j).2]
  simp only [decoder, block_adj, block_mul, h₁, h₂, block_one, and_self]

/-- The computational-basis horizontal concatenation of all clause factors. -/
def factor {n m : ℕ} (F : Formula n m) (δ : ℝ)
    (U : Fin m → Matrix (Assignment n) (Assignment n) ℂ) :
    Matrix (Assignment n) (Fin m × Assignment n) ℂ :=
  walsh n * diagonalFactor F δ * decoder U

/-- Each block of the rectangular factor is the positive local square root times its polar unitary. -/
theorem factor_block {n m : ℕ} (F : Formula n m) (δ : ℝ)
    (U : Fin m → Matrix (Assignment n) (Assignment n) ℂ) (j : Fin m) (s t : Assignment n) :
    factor F δ U s (j, t) =
      (xDiagonal (fun v => Real.sqrt (δ + badWeight (F j) v)) * U j) s t := by
  classical
  have hinter (v : Assignment n) :
      (diagonalFactor F δ * decoder U) v (j, t) =
        (Real.sqrt (δ + badWeight (F j) v) : ℂ) * (walsh n * U j) v t := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [diagonalFactor, decoder, block, ite_mul, zero_mul]
    have hterm (p : Fin m) :
        (∑ w : Assignment n, if v = w then (Real.sqrt (δ + badWeight (F p) v) : ℂ) *
          (if p = j then (walsh n * U p) w t else 0) else 0) =
        if p = j then (Real.sqrt (δ + badWeight (F j) v) : ℂ) *
          (walsh n * U j) v t else 0 := by
      by_cases hp : p = j
      · subst p
        simp
      · simp [hp]
    simp only [hterm, Fintype.sum_ite_eq']
  simp only [factor, xDiagonal, Matrix.mul_assoc]
  simp only [Matrix.mul_apply (M := walsh n), Matrix.diagonal_mul, diag, hinter]

/-- The polar unitary recovers each fixed factor from its positive square root. -/
theorem factor_of_polar_block {n m : ℕ} (F : Formula n m) (δ : ℝ) (hδ : 0 < δ)
    (B : Fin m → Matrix (Assignment n) (Assignment n) ℂ) (j : Fin m) (s t : Assignment n) :
    factor F δ (fun k => polar δ (F k) (B k)) s (j, t) = B j s t := by
  have hs (v : Assignment n) : Real.sqrt (δ + badWeight (F j) v) ≠ 0 := by
    apply ne_of_gt
    apply Real.sqrt_pos.2
    unfold badWeight
    split <;> positivity
  rw [factor_block]
  simp [polar, ← Matrix.mul_assoc, xDiagonal_mul, mul_inv_cancel₀ (hs _), xDiagonal_one]

/-- Summing the weights over the factor labels gives the promised violation-count spectrum. -/
theorem diagonalFactor_gram {n m : ℕ} (F : Formula n m) (δ : ℝ) (hδ : 0 ≤ δ) :
    diagonalFactor F δ * (diagonalFactor F δ)ᴴ = diag (eigenvalue F δ) := by
  classical
  ext s t
  have hn (j : Fin m) (v : Assignment n) : 0 ≤ δ + badWeight (F j) v := by
    unfold badWeight
    split <;> positivity
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, diagonalFactor,
    Matrix.conjTranspose_apply, Complex.star_def, ite_mul, zero_mul, Fintype.sum_ite_eq]
  by_cases h : s = t
  · subst t
    have hterm (j : Fin m) : (Real.sqrt (δ + badWeight (F j) s) : ℂ) *
        (Real.sqrt (δ + badWeight (F j) s) : ℂ) = ((δ + badWeight (F j) s : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hn j s)]
    simp [diag, hterm, Finset.sum_add_distrib, eigenvalue, Complex.ofReal_mul]
  · simp [diag, h, Ne.symm h]

/-- The rectangular factor realizes the actual sum of local terms. -/
theorem factor_gram {n m : ℕ} (F : Formula n m) (δ : ℝ) (hδ : 0 ≤ δ)
    (U : Fin m → Matrix (Assignment n) (Assignment n) ℂ)
    (hU : ∀ j, U j * (U j)ᴴ = 1 ∧ (U j)ᴴ * U j = 1) :
    factor F δ U * (factor F δ U)ᴴ = hamiltonian F δ := by
  have hD := (decoder_unitary U hU).1
  rw [hamiltonian_diagonal]
  unfold factor xDiagonal
  calc
    _ = walsh n * (diagonalFactor F δ * (decoder U * (decoder U)ᴴ) *
        (diagonalFactor F δ)ᴴ) * (walsh n)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by simp [hD, diagonalFactor_gram F δ hδ, walsh_adjoint]

/-- The inverse of the Hamiltonian, given explicitly in its Walsh basis. -/
def inverse {n m : ℕ} (F : Formula n m) (δ : ℝ) : Matrix (Assignment n) (Assignment n) ℂ :=
  xDiagonal (fun s => (eigenvalue F δ s)⁻¹)

/-- A positive common floor makes the explicit inverse a two-sided inverse. -/
theorem inverse_spec {n m : ℕ} (F : Formula n m) (δ : ℝ) (h : 0 < (m : ℝ) * δ) :
    (inverse F δ)ᴴ = inverse F δ ∧
    inverse F δ * hamiltonian F δ = 1 ∧ hamiltonian F δ * inverse F δ = 1 := by
  have hn (s : Assignment n) : eigenvalue F δ s ≠ 0 :=
    ne_of_gt (h.trans_le (eigenvalue_bounds F δ s).1)
  rw [hamiltonian_diagonal]
  simp [inverse, xDiagonal_adjoint, xDiagonal_mul, hn, xDiagonal_one]

/-- The indicator of a satisfying measured assignment. -/
def satIndicator {n m : ℕ} (F : Formula n m) (s : Assignment n) : ℝ :=
  if Satisfies F s then 1 else 0

/-- The system-space orthogonal projector testing satisfiability in the X basis. -/
def witness {n m : ℕ} (F : Formula n m) : Matrix (Assignment n) (Assignment n) ℂ :=
  xDiagonal (satIndicator F)

/-- Computational-basis filter performing the last classical verification on the measured bits. -/
def verifier {n m : ℕ} (F : Formula n m) :
    Matrix (Fin m × Assignment n) (Fin m × Assignment n) ℂ :=
  Matrix.diagonal fun js => (satIndicator F js.2 : ℂ)

/-- The exact Born acceptance projector acting on the un-decoded lift. -/
def measurement {n m : ℕ} (F : Formula n m)
    (U : Fin m → Matrix (Assignment n) (Assignment n) ℂ) :
    Matrix (Fin m × Assignment n) (Fin m × Assignment n) ℂ :=
  (decoder U)ᴴ * verifier F * decoder U

/-- The factor transports classical acceptance to the system witness. -/
theorem diagonalFactor_intertwine {n m : ℕ} (F : Formula n m) (δ : ℝ) :
    verifier F * (diagonalFactor F δ)ᴴ = (diagonalFactor F δ)ᴴ * diag (satIndicator F) := by
  classical
  ext ⟨j, s⟩ t
  rw [verifier, Matrix.diagonal_mul, diag, Matrix.mul_diagonal]
  by_cases h : t = s
  · subst t
    exact mul_comm _ _
  · simp [Matrix.conjTranspose_apply, diagonalFactor, h]

/-- The Born projector is the pullback of the Boolean verifier and intertwines the adjoint. -/
theorem measurement_intertwine {n m : ℕ} (F : Formula n m) (δ : ℝ)
    (U : Fin m → Matrix (Assignment n) (Assignment n) ℂ)
    (hU : ∀ j, U j * (U j)ᴴ = 1 ∧ (U j)ᴴ * U j = 1) :
    measurement F U * (factor F δ U)ᴴ = (factor F δ U)ᴴ * witness F := by
  have hD := (decoder_unitary U hU).1
  unfold measurement factor witness xDiagonal
  simp only [Matrix.conjTranspose_mul, walsh_adjoint]
  calc
    _ = (decoder U)ᴴ * verifier F * (decoder U * (decoder U)ᴴ) *
        (diagonalFactor F δ)ᴴ * walsh n := by simp only [Matrix.mul_assoc]
    _ = (decoder U)ᴴ * (verifier F * (diagonalFactor F δ)ᴴ) * walsh n := by
      simp [hD, Matrix.mul_assoc]
    _ = _ := by
      rw [diagonalFactor_intertwine]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (walsh n) (walsh n),
        walsh_square, Matrix.one_mul]

/-- The transported witness projector commutes with the actual row-space projection. -/
theorem measurement_commutes_projection {n m : ℕ} (F : Formula n m) (δ : ℝ)
    (U : Fin m → Matrix (Assignment n) (Assignment n) ℂ)
    (hU : ∀ j, U j * (U j)ᴴ = 1 ∧ (U j)ᴴ * U j = 1) :
    measurement F U * rowProjection (factor F δ U) (inverse F δ) =
      rowProjection (factor F δ U) (inverse F δ) * measurement F U := by
  have hleft := measurement_intertwine F δ U hU
  have hM : (measurement F U)ᴴ = measurement F U := by
    have hw : star (fun js : Fin m × Assignment n => (satIndicator F js.2 : ℂ)) =
        fun js => (satIndicator F js.2 : ℂ) := funext fun _ => Complex.conj_ofReal _
    simp [measurement, verifier, hw, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hQ : (witness F)ᴴ = witness F := xDiagonal_adjoint _
  have hright : witness F * factor F δ U = factor F δ U * measurement F U := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hM, hQ] using
      (congrArg Matrix.conjTranspose hleft).symm
  have hc : witness F * inverse F δ = inverse F δ * witness F := by
    simp [witness, inverse, xDiagonal_mul, mul_comm]
  exact SumQLSRound2.witness_commutes_rowProjection _ _ _ _ hleft hright hc

/-- A single run adds Born weights over all verified outcomes of the decoded state. -/
def verifyMass {n m : ℕ} (F : Formula n m) (v : Matrix (Fin m × Assignment n) (Fin 1) ℂ) : ℝ :=
  ∑ js, if Satisfies F js.2 then Complex.normSq (v js 0) else 0

/-- Squared mass under the verifier is exactly the classical acceptance event. -/
theorem verifyMass_eq_columnMass {n m : ℕ} (F : Formula n m)
    (v : Matrix (Fin m × Assignment n) (Fin 1) ℂ) :
    verifyMass F v = columnMass (verifier F * v) := by
  simp only [verifyMass, columnMass, verifier, Matrix.diagonal_mul, satIndicator]
  exact Finset.sum_congr rfl fun js _ => by split <;> simp_all

/-- No assignment can pass an unsatisfiable formula's verifier, for any decoded state. -/
theorem verifyMass_unsat {n m : ℕ} (F : Formula n m) (h : ¬ ∃ s, Satisfies F s)
    (v : Matrix (Fin m × Assignment n) (Fin 1) ℂ) :
    verifyMass F v = 0 := by
  have hn (s : Assignment n) : ¬ Satisfies F s := fun hs => h ⟨s, hs⟩
  simp [verifyMass, hn]

/-- The physical event after polar decoding equals the Born mass of the pulled-back projector. -/
theorem verifyMass_decoder {n m : ℕ} (F : Formula n m)
    (U : Fin m → Matrix (Assignment n) (Assignment n) ℂ)
    (hU : ∀ j, U j * (U j)ᴴ = 1 ∧ (U j)ᴴ * U j = 1)
    (y : Matrix (Fin m × Assignment n) (Fin 1) ℂ) :
    verifyMass F (decoder U * y) = columnMass (measurement F U * y) := by
  have hD := (decoder_unitary U hU).1
  have preserve (v : Matrix (Fin m × Assignment n) (Fin 1) ℂ) :
      columnMass ((decoder U)ᴴ * v) = columnMass v := by
    simp only [columnMass_eq_gram, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc (decoder U) (decoder U)ᴴ v, Matrix.mul_assoc vᴴ, hD, Matrix.one_mul]
  rw [verifyMass_eq_columnMass, measurement, Matrix.mul_assoc, Matrix.mul_assoc, preserve]

end SumQLSSat
