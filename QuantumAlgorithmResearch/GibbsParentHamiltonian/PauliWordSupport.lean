module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.CommutingModularBound
public import Qatlib.Concepts.GibbsSource.FormAlgebra.PauliCommutantFin
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily

@[expose] public section

/-!
# Physical Pauli words and their actual three-axis incidence

The word uses the pre-existing computational-basis CSS operators transported
by the same register equivalence as the original physical proposal family.
The phase agrees with Y = iXZ.  Support and affected proposals are computed
from the two physical site bits, rather than supplied as matrix premises.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Concepts.CodingDecoding.CssTesters
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

abbrev PauliBits (n : ℕ) := Fin n → ZMod 2

noncomputable def pauliXWord (n : ℕ) (a : PauliBits n) :
    Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
  (Matrix.reindexAlgEquiv ℂ ℂ (Qatlib.Concepts.GibbsSource.FormAlgebra.regIndexEquiv (Fin n))) (cssPauliX a)

noncomputable def pauliZWord (n : ℕ) (b : PauliBits n) :
    Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
  (Matrix.reindexAlgEquiv ℂ ℂ (Qatlib.Concepts.GibbsSource.FormAlgebra.regIndexEquiv (Fin n))) (cssPauliZ b)

def pauliWordSupport {n : ℕ} (a b : PauliBits n) : Finset (Fin n) :=
  Finset.univ.filter fun i => a i ≠ 0 ∨ b i ≠ 0

def pauliWordYCount {n : ℕ} (a b : PauliBits n) : ℕ :=
  (Finset.univ.filter fun i => a i = 1 ∧ b i = 1).card

noncomputable def physicalPauliWord (n : ℕ) (a b : PauliBits n) :
    Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
  Complex.I ^ pauliWordYCount a b • (pauliXWord n a * pauliZWord n b)

/-- Original axis labels 0,1,2 are X,Y,Z, including the physical Y phase. -/
def pauliWordAffected {n : ℕ} (a b : PauliBits n) (p : Fin n × Fin 3) : Prop :=
  if p.2 = 0 then b p.1 ≠ 0
  else if p.2 = 1 then a p.1 ≠ b p.1 else a p.1 ≠ 0

instance {n : ℕ} (a b : PauliBits n) (p : Fin n × Fin 3) :
    Decidable (pauliWordAffected a b p) := by
  unfold pauliWordAffected
  infer_instance

@[simp] theorem mem_pauliWordSupport {n : ℕ} (a b : PauliBits n) (i : Fin n) :
    i ∈ pauliWordSupport a b ↔ a i ≠ 0 ∨ b i ≠ 0 := by
  simp only [pauliWordSupport, Finset.mem_filter, Finset.mem_univ, true_and]

theorem pauliWordAffected_support {n : ℕ} (a b : PauliBits n)
    (p : Fin n × Fin 3) (hp : pauliWordAffected a b p) :
    p.1 ∈ pauliWordSupport a b := by
  rw [mem_pauliWordSupport]
  by_contra h
  push Not at h
  simp [pauliWordAffected, h.1, h.2] at hp

/-- Exactly two original axes anticommute at each nonidentity site. -/
theorem sum_pauliWordAffected_axes {n : ℕ} (a b : PauliBits n) (i : Fin n) :
    (∑ α : Fin 3, if pauliWordAffected a b (i, α) then (1 : ℝ) else 0) =
      if i ∈ pauliWordSupport a b then 2 else 0 := by
  rw [Fin.sum_univ_three]
  simp only [mem_pauliWordSupport]
  change ((if b i ≠ 0 then (1 : ℝ) else 0) +
    (if a i ≠ b i then 1 else 0) + (if a i ≠ 0 then 1 else 0)) =
      if a i ≠ 0 ∨ b i ≠ 0 then 2 else 0
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (a i) with ha | ha <;>
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (b i) with hb | hb <;>
    simp [ha, hb] <;> norm_num

/-- The complete 3n count is twice the actual support cardinality. -/
theorem sum_pauliWordAffected {n : ℕ} (a b : PauliBits n) :
    (∑ p : Fin n × Fin 3, if pauliWordAffected a b p then (1 : ℝ) else 0) =
      2 * (pauliWordSupport a b).card := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_pauliWordAffected_axes]
  calc
    _ = ∑ i ∈ pauliWordSupport a b, (2 : ℝ) := by
      simp only [pauliWordSupport, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.sum_filter]
    _ = _ := by simp [mul_comm]

/-- Weighted complete-axis counting, with no omitted Y proposal. -/
theorem sum_pauliWordAffected_weight {n : ℕ} (a b : PauliBits n) (c : ℝ) :
    (∑ p : Fin n × Fin 3, if pauliWordAffected a b p then c else 0) =
      2 * (pauliWordSupport a b).card * c := by
  have h (p : Fin n × Fin 3) :
      (if pauliWordAffected a b p then c else 0) =
        (if pauliWordAffected a b p then (1 : ℝ) else 0) * c := by
    split_ifs <;> simp
  simp_rw [h]
  rw [← Finset.sum_mul, sum_pauliWordAffected]

theorem pauliXWord_isHermitian (n : ℕ) (a : PauliBits n) :
    (pauliXWord n a).IsHermitian := by
  exact (cssPauliX_isHermitian a).submatrix (Qatlib.Concepts.GibbsSource.FormAlgebra.regIndexEquiv (Fin n)).symm

theorem pauliZWord_isHermitian (n : ℕ) (b : PauliBits n) :
    (pauliZWord n b).IsHermitian := by
  exact (cssPauliZ_isHermitian b).submatrix (Qatlib.Concepts.GibbsSource.FormAlgebra.regIndexEquiv (Fin n)).symm

theorem pauliXWord_self_mul (n : ℕ) (a : PauliBits n) :
    pauliXWord n a * pauliXWord n a = 1 := by
  unfold pauliXWord Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim
  rw [← map_mul, cssPauliX_self_mul, map_one]

theorem pauliZWord_self_mul (n : ℕ) (b : PauliBits n) :
    pauliZWord n b * pauliZWord n b = 1 := by
  unfold pauliZWord Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim
  rw [← map_mul, cssPauliZ_self_mul, map_one]

/-- Actual induced operator norm, in the original physical register encoding. -/
theorem norm_physicalPauliWord_le_one (n : ℕ) (a b : PauliBits n) :
    ‖physicalPauliWord n a b‖ ≤ 1 := by
  have hx := opNorm_eq_one_of_hermitian_involution (pauliXWord n a)
    (pauliXWord_isHermitian n a) (pauliXWord_self_mul n a)
  have hz := opNorm_eq_one_of_hermitian_involution (pauliZWord n b)
    (pauliZWord_isHermitian n b) (pauliZWord_self_mul n b)
  rw [physicalPauliWord, norm_smul, norm_pow, Complex.norm_I, one_pow, one_mul]
  exact (norm_mul_le _ _).trans (by rw [hx, hz, mul_one])

theorem pauliXZWord_mul (n : ℕ) (a c b d : PauliBits n) :
    (pauliXWord n a * pauliZWord n b) * (pauliXWord n c * pauliZWord n d) =
      phaseOfBit (bitDot b c) • (pauliXWord n (a + c) * pauliZWord n (b + d)) := by
  have h := congrArg (Matrix.reindexAlgEquiv ℂ ℂ (Qatlib.Concepts.GibbsSource.FormAlgebra.regIndexEquiv (Fin n)))
    (cssPauliXZ_mul a c b d)
  unfold Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim at *
  simpa only [pauliXWord, pauliZWord, map_mul, map_smul] using h

theorem pauliXZWord_conjugation (n : ℕ) (c d a b : PauliBits n) :
    (pauliXWord n c * pauliZWord n d) * (pauliXWord n a * pauliZWord n b) *
        (pauliXWord n c * pauliZWord n d) =
      phaseOfBit (bitDot d a + (bitDot d c + bitDot b c)) •
        (pauliXWord n a * pauliZWord n b) := by
  have ha : c + a + c = a := by rw [add_right_comm, binary_add_self, zero_add]
  have hb : d + b + d = b := by rw [add_right_comm, binary_add_self, zero_add]
  rw [pauliXZWord_mul, Matrix.smul_mul, pauliXZWord_mul, smul_smul,
    ← phaseOfBit_add, bitDot_add_left, ha, hb]

theorem localPauliX_conjugate_XZWord (n : ℕ) (i : Fin n) (a b : PauliBits n) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX n i * (pauliXWord n a * pauliZWord n b) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX n i =
      phaseOfBit (b i) • (pauliXWord n a * pauliZWord n b) := by
  have h := pauliXZWord_conjugation n (Pi.single i 1) 0 a b
  unfold Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim at *
  simpa only [pauliZWord, pauliXWord, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX, cssPauliZ_zero, map_one,
    mul_one, bitDot_zero_left, zero_add, bitDot_single, Pi.zero_apply] using h

theorem localPauliZ_conjugate_XZWord (n : ℕ) (i : Fin n) (a b : PauliBits n) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i * (pauliXWord n a * pauliZWord n b) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i =
      phaseOfBit (a i) • (pauliXWord n a * pauliZWord n b) := by
  have h := pauliXZWord_conjugation n 0 (Pi.single i 1) a b
  rw [bitDot_comm (Pi.single i 1) a, bitDot_single] at h
  unfold Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim at *
  simpa only [pauliXWord, pauliZWord, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ, cssPauliX_zero, map_one,
    one_mul, bitDot_zero_right, add_zero] using h

theorem localPauliY_conjugate_XZWord (n : ℕ) (i : Fin n) (a b : PauliBits n) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY n i * (pauliXWord n a * pauliZWord n b) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY n i =
      phaseOfBit (a i + b i) • (pauliXWord n a * pauliZWord n b) := by
  change (Complex.I • (pauliXWord n (Pi.single i 1) * pauliZWord n (Pi.single i 1))) *
      (pauliXWord n a * pauliZWord n b) *
      (Complex.I • (pauliXWord n (Pi.single i 1) * pauliZWord n (Pi.single i 1))) = _
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
  rw [pauliXZWord_conjugation, smul_smul]
  rw [bitDot_comm (Pi.single i 1) a, bitDot_single]
  simp only [bitDot_single, Pi.single_eq_same]
  rw [show a i + (1 + b i) = (a i + b i) + 1 by abel,
    phaseOfBit_add, phaseOfBit_one]
  simp

private theorem phaseOfBit_eq_ite_ne_zero (z : ZMod 2) :
    phaseOfBit z = if z ≠ 0 then (-1 : ℂ) else 1 := by
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z with rfl | rfl <;>
    norm_num [phaseOfBit]

private theorem phaseOfBit_add_eq_ite_ne (x z : ZMod 2) :
    phaseOfBit (x + z) = if x ≠ z then (-1 : ℂ) else 1 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl <;>
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z with rfl | rfl <;>
    simp only [h11, zero_add, add_zero] <;> norm_num [phaseOfBit]

/-- Matrix conjugation signs are proved from the actual physical CSS source. -/
theorem localPauliMatrix_conjugate_physicalPauliWord (n : ℕ)
    (a b : PauliBits n) (p : Fin n × Fin 3) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * physicalPauliWord n a b * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p =
      if pauliWordAffected a b p then -(physicalPauliWord n a b)
      else physicalPauliWord n a b := by
  rcases p with ⟨i, α⟩
  rcases (show α = 0 ∨ α = 1 ∨ α = 2 by omega) with rfl | rfl | rfl
  · rw [localPauliMatrix_x]
    change Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX n i * physicalPauliWord n a b * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliX n i =
      if b i ≠ 0 then -(physicalPauliWord n a b) else physicalPauliWord n a b
    simp only [physicalPauliWord, Matrix.mul_smul, Matrix.smul_mul]
    rw [localPauliX_conjugate_XZWord, phaseOfBit_eq_ite_ne_zero]
    split_ifs <;> simp
  · rw [localPauliMatrix_y]
    change Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY n i * physicalPauliWord n a b * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY n i =
      if a i ≠ b i then -(physicalPauliWord n a b) else physicalPauliWord n a b
    simp only [physicalPauliWord, Matrix.mul_smul, Matrix.smul_mul]
    rw [localPauliY_conjugate_XZWord, phaseOfBit_add_eq_ite_ne]
    split_ifs <;> simp
  · rw [localPauliMatrix_z]
    change Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i * physicalPauliWord n a b * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ n i =
      if a i ≠ 0 then -(physicalPauliWord n a b) else physicalPauliWord n a b
    simp only [physicalPauliWord, Matrix.mul_smul, Matrix.smul_mul]
    rw [localPauliZ_conjugate_XZWord, phaseOfBit_eq_ite_ne_zero]
    split_ifs <;> simp

end QuantumAlgorithmResearch.GibbsParentHamiltonian
