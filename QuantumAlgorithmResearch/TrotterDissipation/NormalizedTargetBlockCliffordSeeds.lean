module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Explicit first-column seeds for a finite Clifford sampler

The determinant-one label is decoded from a nonzero first column and
one free parameter. The seed count also pays for the Weyl label and
the relative phase to a second spectral block.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget

open Matrix

/-- A nonzero first column and one field element encoding the second column. -/
public abbrev SL2ColumnSeed (F : Type*) [Zero F] := {z : F × F // z ≠ (0, 0)} × F

/-- Decode the first-column seed to a determinant-one matrix. -/
@[expose] public def sl2FromColumnSeed {F : Type*} [Field F] [DecidableEq F]
    (s : SL2ColumnSeed F) : Matrix.SpecialLinearGroup (Fin 2) F :=
  let a := s.1.val.1
  let c := s.1.val.2
  if ha : a = 0 then
    ⟨!![a, -c⁻¹; c, s.2], by
      have hc : c ≠ 0 := fun h => s.1.property (Prod.ext ha h)
      rw [Matrix.det_fin_two_of, ha, zero_mul, zero_sub, neg_mul, inv_mul_cancel₀ hc, neg_neg]⟩
  else
    ⟨!![a, s.2; c, (1 + s.2 * c) / a], by
      rw [Matrix.det_fin_two_of]
      field_simp [ha] <;> ring⟩

/-- The determinant-one constraint forces a nonzero first column. -/
public theorem sl2_first_column_ne_zero {F : Type*} [Field F]
    (g : Matrix.SpecialLinearGroup (Fin 2) F) :
    (g.val 0 0, g.val 1 0) ≠ (0, 0) := by
  intro h
  have ha : g.val 0 0 = 0 := congrArg Prod.fst h
  have hc : g.val 1 0 = 0 := congrArg Prod.snd h
  have hdet := g.property
  rw [Matrix.det_fin_two, ha, hc, zero_mul, mul_zero, sub_zero] at hdet
  exact zero_ne_one hdet

/-- Encode a determinant-one matrix by its first column and the free entry. -/
@[expose] public def sl2ToColumnSeed {F : Type*} [Field F] [DecidableEq F]
    (g : Matrix.SpecialLinearGroup (Fin 2) F) : SL2ColumnSeed F :=
  (⟨(g.val 0 0, g.val 1 0), sl2_first_column_ne_zero g⟩,
    if g.val 0 0 = 0 then g.val 1 1 else g.val 0 1)

/-- Encoding the decoded seed recovers the seed. -/
public theorem sl2_column_left_inverse {F : Type*} [Field F] [DecidableEq F]
    (s : SL2ColumnSeed F) : sl2ToColumnSeed (sl2FromColumnSeed s) = s := by
  by_cases h : s.1.val.1 = 0
  · apply Prod.ext
    · apply Subtype.ext
      simp [sl2ToColumnSeed, sl2FromColumnSeed, h]
      exact Prod.ext h.symm rfl
    · simp [sl2ToColumnSeed, sl2FromColumnSeed, h]
  · apply Prod.ext
    · apply Subtype.ext
      simp [sl2ToColumnSeed, sl2FromColumnSeed, h]
    · simp [sl2ToColumnSeed, sl2FromColumnSeed, h]

/-- Decoding the encoded matrix recovers the matrix. -/
public theorem sl2_column_right_inverse {F : Type*} [Field F] [DecidableEq F]
    (g : Matrix.SpecialLinearGroup (Fin 2) F) : sl2FromColumnSeed (sl2ToColumnSeed g) = g := by
  have hdet := g.property
  rw [Matrix.det_fin_two] at hdet
  by_cases ha : g.val 0 0 = 0
  · have hc : g.val 1 0 ≠ 0 := fun h => sl2_first_column_ne_zero g (Prod.ext ha h)
    have hb : g.val 0 1 = -(g.val 1 0)⁻¹ := by
      apply mul_right_cancel₀ hc
      rw [ha, zero_mul, zero_sub, neg_eq_iff_eq_neg] at hdet
      rw [neg_mul, inv_mul_cancel₀ hc]
      exact hdet
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [sl2FromColumnSeed, sl2ToColumnSeed, ha, hb]
  · have hd : g.val 1 1 = (1 + g.val 0 1 * g.val 1 0) / g.val 0 0 := by
      apply (eq_div_iff ha).2
      rw [mul_comm (g.val 1 1)]
      exact sub_eq_iff_eq_add.mp hdet
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [sl2FromColumnSeed, sl2ToColumnSeed, ha, hd]

/-- Uniform seed sampling gives the uniform determinant-one label with
no multiplicity. The forward map is the actual column decoder. -/
@[expose] public def sl2ColumnSeedEquiv {F : Type*} [Field F] [DecidableEq F] :
    SL2ColumnSeed F ≃ Matrix.SpecialLinearGroup (Fin 2) F where
  toFun := sl2FromColumnSeed
  invFun := sl2ToColumnSeed
  left_inv := sl2_column_left_inverse
  right_inv := sl2_column_right_inverse

/-- A Weyl label, a determinant-one label, and one of four relative phases. -/
public abbrev RelativeCliffordSeed (F : Type*) [Zero F] := (F × F) × SL2ColumnSeed F × Fin 4

/-- The paid indexed sample count includes the two Weyl coordinates and
the relative phase as well as the determinant-one label. -/
public theorem relative_clifford_seed_count {F : Type*} [Field F] [DecidableEq F] [Fintype F] :
    Fintype.card (RelativeCliffordSeed F) =
      (Fintype.card F * Fintype.card F) *
        (((Fintype.card F * Fintype.card F - 1) * Fintype.card F) * 4) := by
  have hzero : Fintype.card {x : F × F // x = (0, 0)} = 1 := by
    letI : Unique {x : F × F // x = (0, 0)} := ⟨⟨⟨(0, 0), rfl⟩⟩, fun x => Subtype.ext x.property⟩
    exact Fintype.card_unique
  have hcol : Fintype.card {x : F × F // x ≠ (0, 0)} =
      Fintype.card F * Fintype.card F - 1 := by
    rw [Fintype.card_subtype_compl (fun x : F × F => x = (0, 0)), hzero, Fintype.card_prod]
  simp only [RelativeCliffordSeed, SL2ColumnSeed, Fintype.card_prod, Fintype.card_fin, hcol]

end QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget
