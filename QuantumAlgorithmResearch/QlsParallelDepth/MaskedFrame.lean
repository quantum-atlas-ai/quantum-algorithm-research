module

public import QuantumAlgorithmResearch.QlsParallelDepth.ActiveFrame
public import QuantumAlgorithmResearch.QlsParallelDepth.CarrierSpectrum
public import QuantumAlgorithmResearch.QlsParallelDepth.MaskedAccess

/-!

The active spectral frame of the actual masked point walk in carrier
sector order.
-/

@[expose] public section

open Matrix
open scoped Classical Matrix.Norms.L2Operator
open scoped QuantumAlgorithmResearch.QlsParallelDepth.RoutedFrames

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.MaskedFrame

open MaskedAccess SeedPreparation RoutedFrames SparsePointWalk

/-- The one-bit sector encoding is a bijection, so reordering the signal
columns does not change the full-space reflection. -/
theorem sector_bijective (aw : ℕ) : Function.Bijective (sectorIndex aw) := by
  constructor
  · intro i j h
    have hh := congrArg (address aw) h
    cases i <;> cases j <;> simp [sectorIndex] at hh ⊢ <;> exact hh
  · intro w
    rcases htag : address aw w with ⟨i, t⟩
    have h := (address aw).symm_apply_apply w
    rw [htag] at h
    cases t
    · exact ⟨Sum.inl i, h⟩
    · exact ⟨Sum.inr i, h⟩

/-- Reorder the literal signal columns into upper and lower carrier sectors. -/
noncomputable def signal (aw slots ticks : ℕ) :=
  (plusSignal (seedSignal (aw + 1) slots ticks)).submatrix id (sectorIndex aw)

/-- The full-space involution of the original sparse point input. -/
noncomputable def involution {aw slots ticks vw : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw) :=
  hermitianDilation (relativePrep (access D b) (seedMixer (aw + 1) slots ticks))

/-- The reindexed signal and the same involution yield the original walk
and exactly the normalized Hermitian carrier. -/
theorem walk_in_sector_order {aw slots ticks vw : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw)
    (he : D.encode = id) (zero : ∀ c, D.threshold 0 c = 0)
    (cover : ∀ i j, decodedMatrix D i j ≠ 0 → D.matched i j = true)
    (hD : (decodedMatrix D)ᴴ = decodedMatrix D) :
    let S := signal aw slots ticks
    let U := involution D b
    Sᴴ * S = 1 ∧ Uᴴ = U ∧ U * U = 1 ∧
      ActiveFrame.walk S U = MaskedAccess.walk D b ∧
      Sᴴ * U * S = ((4 : ℂ) * (2 ^ slots : ℕ))⁻¹ • WalkSpectrum.carrierMatrix (decodedMatrix D) b := by
  let J := plusSignal (seedSignal (aw + 1) slots ticks)
  let S := signal aw slots ticks
  let U := involution D b
  obtain ⟨_, hJ, hU, hUU, _, _, hC⟩ := walk_semantics D b he zero cover hD
  have hS : Sᴴ * S = 1 := by
    change (J.submatrix id (sectorIndex aw))ᴴ * J.submatrix id (sectorIndex aw) = 1
    rw [Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, hJ,
      Matrix.submatrix_one _ (sector_bijective aw).1]
  have hP : S * Sᴴ = J * Jᴴ := by
    change J.submatrix id (sectorIndex aw) * (J.submatrix id (sectorIndex aw))ᴴ = _
    rw [Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ (sector_bijective aw)]
    rfl
  have hw : ActiveFrame.walk S U = MaskedAccess.walk D b := by
    unfold ActiveFrame.walk
    rw [hP]
    rfl
  have hc : Sᴴ * U * S = (Jᴴ * U * J).submatrix (sectorIndex aw) (sectorIndex aw) := by
    change (J.submatrix id (sectorIndex aw))ᴴ * U * J.submatrix id (sectorIndex aw) = _
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul (_ * _) J _ id _ Function.bijective_id,
      Matrix.submatrix_mul Jᴴ U _ id id Function.bijective_id]
    rfl
  exact ⟨hS, hU, hUU, hw, hc.trans hC⟩

/-- Hermiticity of the signal compression follows from the executed
involution, so there is no externally supplied compression matrix. -/
theorem compression_hermitian {aw slots ticks vw : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw)
    (he : D.encode = id) (zero : ∀ c, D.threshold 0 c = 0)
    (cover : ∀ i j, decodedMatrix D i j ≠ 0 → D.matched i j = true)
    (hD : (decodedMatrix D)ᴴ = decodedMatrix D) :
    ((signal aw slots ticks)ᴴ * involution D b * signal aw slots ticks).IsHermitian := by
  have hU := (walk_in_sector_order D b he zero cover hD).2.1
  change (_ : Matrix _ _ ℂ)ᴴ = _
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hU]

/-- The normalization of the point-query preparation is fixed by its slot count. -/
noncomputable def scale (slots : ℕ) : ℝ := (4 * (2 : ℝ) ^ slots)⁻¹

/-- Unless its mode is stationary, the phase comes from an eigenvalue
outside the normalized inverse-gap window of the original point table. -/
theorem active_walk_data {aw slots ticks vw : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw)
    (he : D.encode = id) (zero : ∀ c, D.threshold 0 c = 0)
    (cover : ∀ i j, decodedMatrix D i j ≠ 0 → D.matched i j = true)
    (hD : (decodedMatrix D)ᴴ = decodedMatrix D)
    (γ : ℝ) (hupper : ‖decodedMatrix D‖ ≤ 1)
    (hlower : ∀ v : EuclideanSpace ℂ (BitVec aw),
      γ * ‖v‖ ≤ ‖(decodedMatrix D).toEuclideanLin v‖) :
    let S := signal aw slots ticks
    let U := involution D b
    let hH := compression_hermitian D b he zero cover hD
    let eigen := hH.eigenvalues
    let Z := (hH.eigenvectorUnitary : Matrix (BitVec aw ⊕ BitVec aw) (BitVec aw ⊕ BitVec aw) ℂ)
    let B := ActiveFrame.frame (S * Z) (ActiveFrame.complement (S * Z) U eigen)
    let E := ActiveFrame.coordinates Z
    (∀ i, |eigen i| ≤ scale slots ∧ (eigen i = 0 ∨ scale slots * γ ≤ |eigen i|)) ∧
      Bᴴ * B = 1 ∧ B * E = S ∧ Eᴴ * E = 1 ∧
      MaskedAccess.walk D b * B = B * diagonal (ActiveFrame.labels eigen) ∧
      (MaskedAccess.walk D b)ᴴ * B = B * diagonal (fun i => star (ActiveFrame.labels eigen i)) := by
  let S := signal aw slots ticks
  let U := involution D b
  let hH := compression_hermitian D b he zero cover hD
  let α := scale slots
  let Q := (α : ℂ) • decodedMatrix D
  obtain ⟨hS, hU, hUU, hWalk, hCarrier⟩ := walk_in_sector_order D b he zero cover hD
  have hα0 : 0 < α := by unfold α scale; positivity
  have hα1 : α < 1 := by
    have hp : (1 : ℝ) ≤ 2 ^ slots := one_le_pow₀ (by norm_num)
    change (4 * (2 : ℝ) ^ slots)⁻¹ < 1
    exact (inv_lt_one₀ (by positivity)).2 (by linarith)
  have hQ : Q.IsHermitian := by
    change ((α : ℂ) • decodedMatrix D)ᴴ = _
    rw [Matrix.conjTranspose_smul, show star (α : ℂ) = (α : ℂ) from Complex.conj_ofReal _, hD]
  have hQupper : ‖Q‖ ≤ α := by
    rw [show ‖Q‖ = α * ‖decodedMatrix D‖ by
      simp [Q, norm_smul, abs_of_pos hα0]]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hupper hα0.le
  have hQlower (v : EuclideanSpace ℂ (BitVec aw)) :
      (α * γ) * ‖v‖ ≤ ‖Q.toEuclideanLin v‖ := by
    change (α * γ) * ‖v‖ ≤ ‖(((α : ℂ) • decodedMatrix D).toEuclideanLin) v‖
    rw [map_smul, LinearMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hα0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlower v) hα0.le
  have hh : Sᴴ * U * S = WalkSpectrum.carrierMatrix Q b := by
    rw [CarrierSpectrum.carrier_smul]
    simpa only [α, scale, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_pow, Nat.cast_pow, Nat.cast_ofNat] using hCarrier
  have hSpectral := CarrierSpectrum.carrier_eigenvalues Q b hQ _ hH hh
    (α * γ) α hα0.le hQupper hQlower
  have hl (i : BitVec aw ⊕ BitVec aw) : -1 < hH.eigenvalues i := by
    have h := neg_le_of_abs_le (hSpectral i).1
    linarith
  have hu (i : BitVec aw ⊕ BitVec aw) : hH.eigenvalues i < 1 :=
    (le_of_abs_le (hSpectral i).1).trans_lt hα1
  have hV := (walk_semantics D b he zero cover hD).1
  rw [← hWalk] at hV
  have hframe := ActiveFrame.spectral_frame S U hS hU hUU hV hH hl hu
  rw [hWalk] at hframe
  exact ⟨hSpectral, hframe⟩

end QuantumAlgorithmResearch.QlsParallelDepth.MaskedFrame
