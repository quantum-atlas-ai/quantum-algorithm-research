module

public import QuantumAlgorithmResearch.QlsParallelDepth.PointRouting
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.BitVec
import Qatlib.Foundations.QueryWordCore.Circuit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

The point-query router is promoted to a signed permutation on the entire
workspace. Its clean input columns recover the normalized sparse overlap,
including disjoint padding and failed threshold keys.
-/

@[expose] public section

open Matrix
open scoped Classical

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.RoutedFrames

open SparsePointWalk PointRouting

/-- Enumerate every address by its underlying finite binary value. -/
noncomputable scoped instance bitVecFintype (aw : ℕ) : Fintype (BitVec aw) :=
  Fintype.ofInjective BitVec.toFin BitVec.toFin_injective

/-- The preparation workspace includes both source and key banks. -/
abbrev Workspace (aw s T : ℕ) := Source aw s T ⊕ Key aw s T

/-- Only public column keys acquire the exact quadrature phase. -/
def outputPhase {aw s T : ℕ} (side : Bool) : Workspace aw s T → ℂ
  | .inr (.inl (_, _, c, _)) => if side then channelPhase c else 1
  | _ => 1

private theorem outputPhase_norm {aw s T : ℕ} (side : Bool) (v : Workspace aw s T) :
    ‖outputPhase side v‖ = 1 := by
  rcases v with src | key
  · simp [outputPhase]
  · rcases key with ⟨i, j, c, t⟩ | key
    · cases side
      · simp [outputPhase]
      · simp only [outputPhase, ite_true, channelPhase]
        split_ifs <;> simp
    · simp [outputPhase]

/-- Matrix of the addressed full-space router with its output phase. -/
noncomputable def routedUnitary {aw s T vw : ℕ} (D : Access aw s T vw) (side : Bool) :
    Matrix (Workspace aw s T) (Workspace aw s T) ℂ :=
  Matrix.of fun y x => if y = router D side x then outputPhase side y else 0

/-- The entire routing matrix is unitary, including on unallocated keys. -/
theorem routedUnitary_unitary {aw s T vw : ℕ} (D : Access aw s T vw) (side : Bool) :
    routedUnitary D side ∈ Matrix.unitaryGroup (Workspace aw s T) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, routedUnitary, Matrix.of_apply]
  rw [Fintype.sum_eq_single (router D side y)]
  · by_cases he : x = y
    · subst y
      simp [Complex.conj_mul', outputPhase_norm]
    · have hn : router D side y ≠ router D side x := fun hn => he ((router D side).injective hn.symm)
      simp [he, hn]
  · intro z hz
    simp [hz]

/-- Before uniform normalization all legal slot-channel-tick seeds have unit
amplitude in their source bank. -/
noncomputable def sourceSeeds (aw s T : ℕ) : Matrix (Workspace aw s T) (BitVec aw) ℂ :=
  Matrix.of fun v i => match v with
    | .inl src => if src.1 = i then 1 else 0
    | .inr _ => 0

/-- The prepared columns before the common seed normalization. -/
noncomputable def routedSeeds {aw s T vw : ℕ} (D : Access aw s T vw) (side : Bool) :
    Matrix (Workspace aw s T) (BitVec aw) ℂ :=
  routedUnitary D side * sourceSeeds aw s T

/-- A router output selects its unique inverse source, at unit amplitude
times the assigned output phase. -/
theorem routedSeeds_apply {aw s T vw : ℕ} (D : Access aw s T vw) (side : Bool)
    (v : Workspace aw s T) (i : BitVec aw) :
    routedSeeds D side v i = outputPhase side v * sourceSeeds aw s T ((router D side).symm v) i := by
  simp only [routedSeeds, Matrix.mul_apply, routedUnitary, Matrix.of_apply]
  rw [Fintype.sum_eq_single ((router D side).symm v)]
  · simp
  · intro y hy
    have hn : v ≠ router D side y := fun he => hy (by rw [he]; simp)
    simp [hn]

private theorem list_available {aw s : ℕ} (table : BitVec aw × Fin s → BitVec aw)
    (i j : BitVec aw) :
    (∃ slot, firstSlot table i j = some slot) ↔ listed table id i j = true := by
  simp only [listed, List.contains_iff_mem, List.mem_ofFn, id_eq]
  constructor
  · rintro ⟨slot, hslot⟩
    exact ⟨slot, firstSlot_answer _ _ _ _ hslot⟩
  · rintro ⟨slot, hslot⟩
    cases he : firstSlot table i j with
    | some v => exact ⟨v, rfl⟩
    | none =>
      exfalso
      unfold firstSlot at he
      have hz := (List.find?_eq_none.mp he) slot (by simp)
      simp only [scan_answer, beq_iff_eq] at hz
      exact hz (by exact hslot)

private theorem unroute_left_common {aw s T vw : ℕ} (D : Access aw s T vw)
    (i j : BitVec aw) (c : Fin 4) (t : Fin T) :
    unroute D false (.inl (i, j, c, t)) =
      (firstSlot D.row i j).map (fun slot => (i, slot, c, t)) := by
  unfold unroute
  cases h : firstSlot D.row i j with
  | none => simp [candidate, location, h]
  | some slot =>
    have hread := firstSlot_answer _ _ _ _ h
    simp [candidate, route, location, hread, h]

private theorem unroute_right_common {aw s T vw : ℕ} (D : Access aw s T vw)
    (i j : BitVec aw) (c : Fin 4) (t : Fin T) :
    unroute D true (.inl (i, j, c, t)) =
      if t.val < (D.thresholdRead i j c).val then
        (firstSlot D.col j i).map (fun slot => (j, slot, c, t))
      else none := by
  unfold unroute
  cases h : firstSlot D.col j i with
  | none => simp [candidate, location, h]
  | some slot =>
    have hread := firstSlot_answer _ _ _ _ h
    by_cases ht : t.val < (D.thresholdRead i j c).val <;>
      simp [candidate, route, location, hread, h, ht]

private theorem router_symm_eq {aw s T vw : ℕ} (D : Access aw s T vw) (side : Bool)
    (v : Workspace aw s T) : (router D side).symm v = basisStep D side v := rfl

/-- The row amplitude on a common key agrees with the sparse row frame. -/
theorem routedLeft_shared {aw s T vw : ℕ} (D : Access aw s T vw) (he : D.encode = id)
    (key : BitVec aw × BitVec aw × Fin 4 × Fin T) (i : BitVec aw) :
    routedSeeds D false (.inr (.inl key)) i = leftShared D key i := by
  rcases key with ⟨r, j, c, t⟩
  have hav := list_available D.row r j
  rw [routedSeeds_apply, router_symm_eq]
  cases h : firstSlot D.row r j with
  | none =>
    have hn : listed D.row id r j = false := by simpa [h] using hav.symm
    by_cases hr : r = i
    · subst i
      simp [basisStep, unroute_left_common, h, sourceSeeds, leftShared, he, hn]
    · simp [basisStep, unroute_left_common, h, sourceSeeds, leftShared, he, hr]
  | some slot =>
    have hh : listed D.row id r j = true := hav.1 ⟨slot, h⟩
    by_cases hr : r = i
    · subst i
      simp [basisStep, unroute_left_common, h, sourceSeeds, leftShared, he, hh, outputPhase]
    · simp [basisStep, unroute_left_common, h, sourceSeeds, leftShared, he, hr]

/-- The column amplitude on a common key agrees with the sparse column frame. -/
theorem routedRight_shared {aw s T vw : ℕ} (D : Access aw s T vw) (he : D.encode = id)
    (key : BitVec aw × BitVec aw × Fin 4 × Fin T) (j : BitVec aw) :
    routedSeeds D true (.inr (.inl key)) j = rightShared D key j := by
  rcases key with ⟨r, q, c, t⟩
  have hav := list_available D.col q r
  rw [routedSeeds_apply, router_symm_eq]
  by_cases ht : t.val < (D.thresholdRead r q c).val
  · cases h : firstSlot D.col q r with
    | none =>
      have hh : ¬listed D.col id q r = true := by simpa [h] using hav.symm
      by_cases hj : q = j
      · subst j
        simp [basisStep, unroute_right_common, ht, h, sourceSeeds, rightShared, he, hh]
      · simp [basisStep, unroute_right_common, ht, h, sourceSeeds, rightShared, he, hj]
    | some slot =>
      have hh : listed D.col id q r = true := hav.1 ⟨slot, h⟩
      by_cases hj : q = j
      · subst j
        simp [basisStep, unroute_right_common, ht, h, sourceSeeds, rightShared, he, hh, outputPhase]
      · simp [basisStep, unroute_right_common, ht, h, sourceSeeds, rightShared, he, hj]
  · by_cases hj : q = j
    · subst j
      simp [basisStep, unroute_right_common, ht, sourceSeeds, rightShared, he]
    · simp [basisStep, unroute_right_common, ht, sourceSeeds, rightShared, he, hj]

/-- The disjoint failure banks are eliminated from the inner product of the
actual routed columns. Its remaining term is the public-key overlap. -/
theorem routedSeeds_overlap {aw s T vw : ℕ} (D : Access aw s T vw) (he : D.encode = id) :
    (routedSeeds D false)ᴴ * routedSeeds D true = (leftShared D)ᴴ * rightShared D := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type]
  have hsrc (v : Source aw s T) (side : Bool) (i : BitVec aw) :
      routedSeeds D side (.inl v) i = 0 := by
    simp [routedSeeds_apply, router_symm_eq, basisStep, sourceSeeds]
  have hfail (k : Bool × Source aw s T) :
      (starRingEnd ℂ) (routedSeeds D false (.inr (.inr k)) i) * routedSeeds D true (.inr (.inr k)) j = 0 := by
    rcases k with ⟨side, src⟩
    cases side
    · have hzero : routedSeeds D true (.inr (.inr (false, src))) j = 0 := by
        simp [routedSeeds_apply, router_symm_eq, basisStep, unroute, candidate, sourceSeeds]
      rw [hzero, mul_zero]
    · have hzero : routedSeeds D false (.inr (.inr (true, src))) i = 0 := by
        simp [routedSeeds_apply, router_symm_eq, basisStep, unroute, candidate, sourceSeeds]
      rw [hzero, map_zero, zero_mul]
  simp [hsrc, hfail, routedLeft_shared D he, routedRight_shared D he]

/-- The actual routed row and column columns, weighted by one over their
common number of seeds, encode the given sparse matrix. -/
theorem routed_overlap_normalized {aw s T vw : ℕ} (D : Access aw s T vw) (he : D.encode = id)
    (hcover : ∀ i j, decodedMatrix D i j ≠ 0 → D.matched i j = true) :
    (((4 : ℂ) * s * T)⁻¹) • ((routedSeeds D false)ᴴ * routedSeeds D true) =
      ((4 : ℂ) * s)⁻¹ • decodedMatrix D := by
  rw [routedSeeds_overlap D he, commonFrames_overlap, sharedOverlap_eq D hcover]


/-- The common real amplitude of a uniform source seed. -/
noncomputable def seedAmplitude (s T : ℕ) : ℂ :=
  Complex.ofReal ((Real.sqrt ((4 : ℝ) * s * T))⁻¹)

private theorem seedAmplitude_sq (s T : ℕ) :
    star (seedAmplitude s T) * seedAmplitude s T = (((4 : ℂ) * s * T)⁻¹) := by
  let a : ℝ := (4 : ℝ) * s * T
  have ha : 0 ≤ a := by dsimp [a]; positivity
  change star (Complex.ofReal ((Real.sqrt a)⁻¹)) * Complex.ofReal ((Real.sqrt a)⁻¹) = _
  have hr : star (Complex.ofReal ((Real.sqrt a)⁻¹)) = Complex.ofReal ((Real.sqrt a)⁻¹) :=
    Complex.conj_ofReal _
  rw [hr, ← Complex.ofReal_mul, ← pow_two, inv_pow, Real.sq_sqrt ha]
  dsimp only [a]
  push_cast
  rfl

/-- The whole relative preparation consists of the addressed signed routers
and the uniform seed preparation on each side. -/
noncomputable def relativePrep {aw s T vw : ℕ} (D : Access aw s T vw)
    (U : Matrix (Workspace aw s T) (Workspace aw s T) ℂ) :
    Matrix (Workspace aw s T) (Workspace aw s T) ℂ :=
  (routedUnitary D false * U)ᴴ * (routedUnitary D true * U)

/-- Both preparations are unitary on the whole workspace. -/
theorem relativePrep_unitary {aw s T vw : ℕ} (D : Access aw s T vw)
    (U : Matrix (Workspace aw s T) (Workspace aw s T) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Workspace aw s T) ℂ) :
    relativePrep D U ∈ Matrix.unitaryGroup (Workspace aw s T) ℂ := by
  unfold relativePrep
  exact mul_mem
    (Qatlib.Foundations.QueryWordCore.Circuit.conjTranspose_mem_unitaryGroup
      (mul_mem (routedUnitary_unitary D false) hU))
    (mul_mem (routedUnitary_unitary D true) hU)

/-- The compression is derived by applying the relative PREP to its actual
uniform signal column. It has the same normalization for every legal point table. -/
theorem relativePrep_corner {aw s T vw : ℕ} (D : Access aw s T vw)
    (U : Matrix (Workspace aw s T) (Workspace aw s T) ℂ)
    (S : Matrix (Workspace aw s T) (BitVec aw) ℂ)
    (hUniform : U * S = seedAmplitude s T • sourceSeeds aw s T)
    (he : D.encode = id) (hcover : ∀ i j, decodedMatrix D i j ≠ 0 → D.matched i j = true) :
    Sᴴ * relativePrep D U * S = ((4 : ℂ) * s)⁻¹ • decodedMatrix D := by
  have hp (side : Bool) :
      (routedUnitary D side * U) * S = seedAmplitude s T • routedSeeds D side := by
    rw [Matrix.mul_assoc, hUniform, Matrix.mul_smul, routedSeeds]
  unfold relativePrep
  calc
    _ = (((routedUnitary D false * U) * S)ᴴ) * ((routedUnitary D true * U) * S) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [hp false, hp true, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, seedAmplitude_sq, routed_overlap_normalized D he hcover]

/-- The plus-sector compression of the compiled relative preparation is the
same normalized Hermitian input, including phases and both location tables. -/
theorem relativePrep_plus_corner {aw s T vw : ℕ} (D : Access aw s T vw)
    (U : Matrix (Workspace aw s T) (Workspace aw s T) ℂ)
    (S : Matrix (Workspace aw s T) (BitVec aw) ℂ)
    (hUniform : U * S = seedAmplitude s T • sourceSeeds aw s T)
    (he : D.encode = id) (hcover : ∀ i j, decodedMatrix D i j ≠ 0 → D.matched i j = true)
    (hH : (decodedMatrix D)ᴴ = decodedMatrix D) :
    (plusSignal S)ᴴ * hermitianDilation (relativePrep D U) * plusSignal S =
      ((4 : ℂ) * s)⁻¹ • decodedMatrix D := by
  apply pointDilation_compression D _ S hcover _ hH
  rw [relativePrep_corner D U S hUniform he hcover, sharedOverlap_eq D hcover]

end QuantumAlgorithmResearch.QlsParallelDepth.RoutedFrames
