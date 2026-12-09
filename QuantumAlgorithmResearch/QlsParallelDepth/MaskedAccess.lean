module

public import QuantumAlgorithmResearch.QlsParallelDepth.SeedPreparation
public import QuantumAlgorithmResearch.QlsParallelDepth.WalkSpectrum

/-!

A basis-state mask on the two-sector carrier uses the address tag and an
equality comparison. The nonzero entries retain the original location
slots and exact dyadic values.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped QuantumAlgorithmResearch.QlsParallelDepth.RoutedFrames

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.MaskedAccess

open SparsePointWalk

/-- Split off the carrier sector as one binary address bit. -/
def address (aw : ℕ) : BitVec (aw + 1) ≃ BitVec aw × Bool :=
  (BitVec.equivFin (m := aw + 1)).toEquiv.trans
    ((bitVecEquiv (aw + 1)).symm.trans ((regSuccEquiv aw).trans
      (((bitVecEquiv aw).trans (BitVec.equivFin (m := aw)).toEquiv.symm).prodCongr (Equiv.refl Bool))))

/-- The upper column and lower row cannot be the masked basis address. -/
def enabled {aw : ℕ} (b : BitVec aw) (i j : BitVec aw × Bool) : Bool :=
  decide (i.2 ≠ j.2 ∧ if i.2 then i.1 ≠ b else j.1 ≠ b)

/-- Use the original row and column slots with the opposite sector tag.
The value reply is zero where the sector or mask check rejects the pair. -/
def access {aw s T vw : ℕ} (D : PointRouting.Access aw s T vw) (b : BitVec aw) :
    PointRouting.Access (aw + 1) s T vw where
  encode := id
  row := fun (i, k) =>
    let (src, sector) := address aw i
    (address aw).symm (D.row (src, k), !sector)
  col := fun (j, k) =>
    let (src, sector) := address aw j
    (address aw).symm (D.col (src, k), !sector)
  value := fun (i, j) =>
    let x := address aw i
    let y := address aw j
    if enabled b x y then D.value (x.1, y.1) else 0
  threshold := D.threshold

/-- Before applying the mask, exactly the listed original addresses are
available with the required opposite sector tag. -/
private theorem listed_address {aw s : ℕ} (table : BitVec aw × Fin s → BitVec aw)
    (i j : BitVec (aw + 1)) (h : (address aw j).2 = !(address aw i).2) :
    listed (fun (k, slot) =>
      (address aw).symm (table ((address aw k).1, slot), !(address aw k).2)) id i j =
    listed table id (address aw i).1 (address aw j).1 := by
  apply Bool.eq_iff_iff.mpr
  simp [listed, pointXor, List.mem_ofFn, ← Equiv.apply_eq_iff_eq (address aw)]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, congrArg Prod.fst hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, Prod.ext hk h.symm⟩

/-- The block entry is the original matrix entry on the allowed sector
and mask and is zero on all other pairs. -/
theorem decoded_access {aw s T vw : ℕ} (D : PointRouting.Access aw s T vw)
    (b : BitVec aw) (zero : ∀ c, D.threshold 0 c = 0) (i j : BitVec (aw + 1)) :
    decodedMatrix (access D b) i j =
      if enabled b (address aw i) (address aw j) then
        decodedMatrix D (address aw i).1 (address aw j).1 else 0 := by
  unfold decodedMatrix
  split
  · simp [PointAccess.thresholdRead, access, pointXor, *]
  · rename_i h
    have hz (c : Fin 4) : (D.threshold (0#vw) c).val = 0 := by
      change (D.threshold 0 c).val = 0
      rw [zero]
      rfl
    simp [PointAccess.thresholdRead, access, pointXor, h, hz]

/-- The enlarged table still covers each nonzero entry in both directions. -/
theorem access_cover {aw s T vw : ℕ} (D : PointRouting.Access aw s T vw)
    (b : BitVec aw) (he : D.encode = id) (zero : ∀ c, D.threshold 0 c = 0)
    (cover : ∀ i j, decodedMatrix D i j ≠ 0 → D.matched i j = true) :
    ∀ i j, decodedMatrix (access D b) i j ≠ 0 → (access D b).matched i j = true := by
  intro i j hn
  rw [decoded_access D b zero] at hn
  split at hn
  · rename_i h
    have hb : (address aw i).2 ≠ (address aw j).2 := (of_decide_eq_true h).1
    have hrow : (address aw j).2 = !(address aw i).2 := by
      cases hi : (address aw i).2 <;> cases hj : (address aw j).2 <;> simp_all
    have hcol : (address aw i).2 = !(address aw j).2 := by simp [hrow]
    have hm := cover _ _ hn
    simp only [PointAccess.matched, he] at hm
    change (listed _ id i j && listed _ id j i) = true
    simp only [access, listed_address D.row i j hrow, listed_address D.col j i hcol]
    exact hm
  · exact (hn rfl).elim

/-- The sector mask preserves Hermiticity of a Hermitian point table. -/
theorem access_hermitian {aw s T vw : ℕ} (D : PointRouting.Access aw s T vw)
    (b : BitVec aw) (zero : ∀ c, D.threshold 0 c = 0)
    (hermitian : (decodedMatrix D)ᴴ = decodedMatrix D) :
    (decodedMatrix (access D b))ᴴ = decodedMatrix (access D b) := by
  ext i j
  rw [Matrix.conjTranspose_apply, decoded_access D b zero, decoded_access D b zero]
  have h := congrFun (congrFun hermitian (address aw i).1) (address aw j).1
  rw [Matrix.conjTranspose_apply] at h
  have hm : enabled b (address aw j) (address aw i) = enabled b (address aw i) (address aw j) := by
    apply Bool.eq_iff_iff.mpr
    cases hi : (address aw i).2 <;> cases hj : (address aw j).2 <;> simp [enabled, hi, hj]
  rw [hm]
  split <;> simp [h]

/-- The left and right summands are the zero and one sector bits. -/
def sectorIndex (aw : ℕ) : BitVec aw ⊕ BitVec aw → BitVec (aw + 1) :=
  Sum.elim (fun i => (address aw).symm (i, false)) (fun i => (address aw).symm (i, true))

/-- In sector order the point table is precisely the carrier used to define
the linear-system solution line. -/
theorem decoded_carrier {aw s T vw : ℕ} (D : PointRouting.Access aw s T vw)
    (b : BitVec aw) (zero : ∀ c, D.threshold 0 c = 0) :
    (decodedMatrix (access D b)).submatrix (sectorIndex aw) (sectorIndex aw) =
      WalkSpectrum.carrierMatrix (decodedMatrix D) b := by
  ext i j
  rw [Matrix.submatrix_apply, decoded_access D b zero]
  cases i <;> cases j <;>
    simp [sectorIndex, enabled, WalkSpectrum.carrierMatrix, WalkSpectrum.maskMatrix,
      Matrix.mul_diagonal, Matrix.diagonal_mul, mul_ite, ite_mul]

/-- An instruction of the exact value interface. Oracle instructions and
locally controlled copies have different costs. -/
inductive ValueOp where
  | query
  | copy
  deriving DecidableEq

/-- Compute the original value, mask-copy the result, then uncompute the value. -/
def valueProgram : List ValueOp := [.query, .copy, .query]

/-- These operations act on the scratch and caller answer registers. The
known address and mask bit remain unchanged. -/
def runValue {aw s T vw : ℕ} (D : PointRouting.Access aw s T vw)
    (b : BitVec aw) (i j : BitVec (aw + 1)) (word : List ValueOp)
    (state : BitVec vw × BitVec vw) : BitVec vw × BitVec vw :=
  let x := address aw i
  let y := address aw j
  word.foldl (fun (scratch, answer) cmd => match cmd with
    | .query => (pointXor D.value (x.1, y.1) scratch, answer)
    | .copy => (scratch, if enabled b x y then answer ^^^ scratch else answer)) state

/-- The two charged operations use the original value interface; the answer
matches the masked XOR oracle for arbitrary caller answer bits. -/
theorem valueProgram_correct {aw s T vw : ℕ} (D : PointRouting.Access aw s T vw)
    (b : BitVec aw) (i j : BitVec (aw + 1)) (answer : BitVec vw) :
    runValue D b i j valueProgram (0, answer) = (0, pointXor (access D b).value (i, j) answer) ∧
      (valueProgram.filter (· == ValueOp.query)).length = 2 := by
  constructor
  · by_cases h : enabled b (address aw i) (address aw j) = true <;>
      simp [runValue, valueProgram, access, pointXor, h]
  · decide

open SeedPreparation RoutedFrames
open scoped Classical

/-- The full shifted walk is fixed by the original point table, the known
right-hand address and the literal seed word. -/
noncomputable def walk {aw slots ticks vw : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw) :=
  shiftedPointWalk (relativePrep (access D b) (seedMixer (aw + 1) slots ticks))
    (seedSignal (aw + 1) slots ticks)

/-- The literal seeded walk is unitary on the whole workspace and the
compression of its involution is the normalized masked carrier. -/
theorem walk_semantics {aw slots ticks vw : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw)
    (he : D.encode = id) (zero : ∀ c, D.threshold 0 c = 0)
    (cover : ∀ i j, decodedMatrix D i j ≠ 0 → D.matched i j = true)
    (hD : (decodedMatrix D)ᴴ = decodedMatrix D) :
    let S := plusSignal (seedSignal (aw + 1) slots ticks)
    let F := relativePrep (access D b) (seedMixer (aw + 1) slots ticks)
    let U := hermitianDilation F
    let P := S * Sᴴ
    walk D b ∈ Matrix.unitaryGroup _ ℂ ∧
      Sᴴ * S = 1 ∧ Uᴴ = U ∧ U * U = 1 ∧ Pᴴ = P ∧ P * P = P ∧
      (Sᴴ * U * S).submatrix (sectorIndex aw) (sectorIndex aw) =
        ((4 : ℂ) * (2 ^ slots : ℕ))⁻¹ • WalkSpectrum.carrierMatrix (decodedMatrix D) b := by
  dsimp only
  let S := plusSignal (seedSignal (aw + 1) slots ticks)
  let F := relativePrep (access D b) (seedMixer (aw + 1) slots ticks)
  let U := hermitianDilation F
  let P := S * Sᴴ
  let R := (2 : ℂ) • P - 1
  have hS : Sᴴ * S = 1 := plusSignal_gram (aw + 1) slots ticks
  have hP : Pᴴ = P := by simp [P]
  have hPP : P * P = P := by
    change (S * Sᴴ) * (S * Sᴴ) = S * Sᴴ
    calc
      (S * Sᴴ) * (S * Sᴴ) = (S * (Sᴴ * S)) * Sᴴ := by simp only [Matrix.mul_assoc]
      _ = S * Sᴴ := by rw [hS, Matrix.mul_one]
  have hF : F ∈ Matrix.unitaryGroup _ ℂ := by
    apply relativePrep_unitary
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, seedMixer_unitary]
    ext x y
    simp [Matrix.one_apply]
  have ⟨hU, hUU⟩ : Uᴴ = U ∧ U * U = 1 :=
    dilation_involution F (by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hF)
      (by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hF)
  have hR : R ∈ Matrix.unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have hHerm : Rᴴ = R := by simp [R, hP]
    rw [hHerm]
    dsimp only [R]
    simp only [two_smul, sub_mul, mul_sub, add_mul, mul_add, hPP, one_mul, mul_one]
    abel
  have hU' : U ∈ Matrix.unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hU, hUU]
  have hV : walk D b ∈ Matrix.unitaryGroup _ ℂ := by
    have hpow := Matrix.mem_unitaryGroup_iff'.mp (pow_mem (mul_mem hR hU') 2)
    change -((R * U) ^ 2) ∈ Matrix.unitaryGroup _ ℂ
    rw [Matrix.mem_unitaryGroup_iff', star_neg, neg_mul_neg]
    exact hpow
  refine ⟨hV, hS, hU, hUU, hP, hPP, ?_⟩
  change (Sᴴ * U * S).submatrix _ _ = _
  rw [show Sᴴ * U * S = _ from prepared_dilation_corner (access D b) rfl
    (access_cover D b he zero cover) (access_hermitian D b zero hD)]
  exact congrArg (((4 : ℂ) * (2 ^ slots : ℕ))⁻¹ • ·) (decoded_carrier D b zero)

end QuantumAlgorithmResearch.QlsParallelDepth.MaskedAccess
