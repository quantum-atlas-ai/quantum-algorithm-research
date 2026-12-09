import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBoundaryScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicTableScanPipeline
set_option backward.isDefEq.respectTransparency false
/-! Extra padding control and public header fees, without assuming word
bounds on source coefficients or replacing the old numerical-copy fees. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

/-- G306: both branches use the checked source index and declared control. -/
theorem gaussian_boundary_read_certificate (m j : ℕ) (source : Vector GaussianDyadicScalar m) :
    let r := gaussianBoundaryRead source j
    r.value = (if h : j < m then source[j] else (0, 0)) ∧
    r.charge ≤ 8 * (j.size + m.size + 8) + 2 := by
  by_cases h : j < m <;> simp [gaussianBoundaryRead, h]

theorem gaussian_boundary_pad_values (d n : ℕ) (source : Vector GaussianDyadicScalar (d + 1)) :
    (gaussianBoundaryPad d n source).values =
      Vector.ofFn (fun j : Fin n => if h : j.val < d + 1 then source[j.val] else (0, 0)) := by
  dsimp only [gaussianBoundaryPad, gaussianScanNatAdd]
  simp only [Vector.map_ofFn, Function.comp_def, (gaussian_boundary_read_certificate _ _ _).1]

/-- G307: arbitrary target length, including empty and truncated padding. -/
theorem gaussian_boundary_pad_certificate (d n : ℕ) (source : Vector GaussianDyadicScalar (d + 1)) :
    let r := gaussianBoundaryPad d n source
    r.values = Vector.ofFn (fun j : Fin n => if h : j.val < d + 1 then source[j.val] else (0, 0)) ∧
    r.charge ≤ 128 * (n + 1) * ((d + 1).size + n.size + 8) := by
  refine ⟨gaussian_boundary_pad_values d n source, ?_⟩
  let S := (d + 1).size + n.size + 8
  have hS : 8 ≤ S := by dsimp only [S]; omega
  have hd : d.size ≤ (d + 1).size := Nat.size_le_size (by omega)
  have point (j : Fin n) : (gaussianBoundaryRead source j.val).charge ≤ 16 * S := by
    have h := (gaussian_boundary_read_certificate (d + 1) j.val source).2
    have hj : j.val.size ≤ n.size := Nat.size_le_size j.isLt.le
    dsimp only [S]; omega
  have hs : (∑ j : Fin n, (gaussianBoundaryRead source j.val).charge) ≤ n * (16 * S) := by
    calc
      _ ≤ ∑ _j : Fin n, 16 * S := Finset.sum_le_sum (fun j _ => point j)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hh : (gaussianScanNatAdd d 1).charge + 8 * (n.size + (d + 1).size + 8) ≤ 16 * S := by
    dsimp only [gaussianScanNatAdd, S]
    rw [show (1 : ℕ).size = 1 by decide]
    omega
  dsimp only [gaussianBoundaryPad]
  simp only [Vector.getElem_ofFn]
  change (gaussianScanNatAdd d 1).charge + 8 * (n.size + (d + 1).size + 8) +
    (∑ j : Fin n, (gaussianBoundaryRead source j.val).charge) ≤ 128 * (n + 1) * S
  nlinarith only [hh, hs, Nat.zero_le (n * S), Nat.zero_le S]

/-- G308: only the precision and array header are rebuilt, sharing coefficients. -/
theorem gaussian_boundary_seal_certificate (d : ℕ) (a : GaussianDyadicArray d) :
    let r := gaussianBoundarySeal a
    r.value = a ∧ r.charge ≤ 64 * (a.precision.size + (d + 1).size + 8) := by
  refine ⟨rfl, ?_⟩
  have hd : d.size ≤ (d + 1).size := Nat.size_le_size (by omega)
  dsimp only [gaussianBoundarySeal, gaussianScanNatAdd]
  rw [show (1 : ℕ).size = 1 by decide]
  omega

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
