import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCellFrame
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelWordDual
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelWordDual


/-!
# A fixed real structure for the physical three-level model

A local diagonal unitary makes the actual three projectors real and sends
the complete original Pauli family to itself up to signs and permutation.
Unit-modulus channel phases then make every source real. This explains a
real arithmetic certificate representation without assuming matrix positivity.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelRealStructure

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable section

def IsEntrywiseReal {m n : Type*} (A : Matrix m n ℂ) : Prop :=
  ∀ i j, (A i j).im = 0

theorem isEntrywiseReal_add {m n : Type*} (A B : Matrix m n ℂ)
    (hA : IsEntrywiseReal A) (hB : IsEntrywiseReal B) :
    IsEntrywiseReal (A+B) := by
  dsimp [IsEntrywiseReal] at hA hB ⊢
  intro i j
  simp only [hA, hB, add_zero]

theorem isEntrywiseReal_sub {m n : Type*} (A B : Matrix m n ℂ)
    (hA : IsEntrywiseReal A) (hB : IsEntrywiseReal B) :
    IsEntrywiseReal (A-B) := by
  dsimp [IsEntrywiseReal] at hA hB ⊢
  intro i j
  simp only [hA, hB, sub_self]

theorem isEntrywiseReal_mul {m n l : Type*} [Fintype n]
    (A : Matrix m n ℂ) (B : Matrix n l ℂ)
    (hA : IsEntrywiseReal A) (hB : IsEntrywiseReal B) :
    IsEntrywiseReal (A*B) := by
  dsimp [IsEntrywiseReal] at hA hB ⊢
  intro i j
  simp only [Matrix.mul_apply, Complex.im_sum, Complex.mul_im, hA, hB,
    mul_zero, zero_mul, add_zero, Finset.sum_const_zero]

theorem isEntrywiseReal_smul {m n : Type*} (a : ℝ) (A : Matrix m n ℂ)
    (hA : IsEntrywiseReal A) : IsEntrywiseReal ((a : ℂ) • A) := by
  dsimp [IsEntrywiseReal] at hA ⊢
  intro i j
  simp only [Complex.mul_im, Complex.ofReal_im, hA, mul_zero, zero_mul, add_zero]

theorem isEntrywiseReal_sum {m n ι : Type*} (s : Finset ι)
    (A : ι → Matrix m n ℂ) (hA : ∀ k ∈ s, IsEntrywiseReal (A k)) :
    IsEntrywiseReal (∑ k ∈ s, A k) := by
  intro i j
  simp only [Matrix.sum_apply, Complex.im_sum]
  exact Finset.sum_eq_zero fun k hk => hA k hk i j

theorem isEntrywiseReal_conjTranspose {m n : Type*} (A : Matrix m n ℂ)
    (hA : IsEntrywiseReal A) : IsEntrywiseReal Aᴴ := by
  dsimp [IsEntrywiseReal] at hA ⊢
  intro i j
  simp only [hA, neg_zero]

theorem isEntrywiseReal_gram {m n : Type*} [Fintype m] (A : Matrix m n ℂ)
    (hA : IsEntrywiseReal A) : IsEntrywiseReal (Aᴴ*A) :=
  isEntrywiseReal_mul _ _ (isEntrywiseReal_conjTranspose A hA) hA

def localPhase : Fin 4 → ℂ := ![1,-Complex.I,-Complex.I,-1]
def localUnitary : Operator 4 := Matrix.diagonal localPhase
def rotate (A : Operator 4) : Operator 4 := localUnitary*A*localUnitaryᴴ

theorem localUnitary_adjoint_mul : localUnitaryᴴ*localUnitary = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [localUnitary, localPhase, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal, Fin.sum_univ_succ]

theorem localUnitary_mul_adjoint : localUnitary*localUnitaryᴴ = 1 :=
  mul_eq_one_comm.mp localUnitary_adjoint_mul

theorem rotate_apply (A : Operator 4) (i j : Fin 4) :
    rotate A i j = localPhase i * A i j * star (localPhase j) := by
  simp [rotate, localUnitary,
    Matrix.diagonal_mul, Matrix.mul_diagonal]

theorem rotate_mul (A B : Operator 4) : rotate (A*B) = rotate A*rotate B := by
  calc
    _ = (localUnitary*A)*(localUnitaryᴴ*localUnitary)*(B*localUnitaryᴴ) := by
      rw [localUnitary_adjoint_mul, Matrix.mul_one]
      simp only [rotate, Matrix.mul_assoc]
    _ = _ := by simp only [rotate, Matrix.mul_assoc]

theorem rotate_sub (A B : Operator 4) : rotate (A-B) = rotate A-rotate B := by
  simp only [rotate, Matrix.mul_sub, Matrix.sub_mul]

theorem rotate_smul (a : ℂ) (A : Operator 4) : rotate (a • A) = a • rotate A := by
  simp only [rotate, Matrix.mul_smul, Matrix.smul_mul]

theorem rotate_sum {ι : Type*} (s : Finset ι) (A : ι → Operator 4) :
    rotate (∑ k ∈ s, A k) = ∑ k ∈ s, rotate (A k) := by
  simp only [rotate, Finset.mul_sum, Finset.sum_mul]

def sourcePermutation : Fin 6 → Fin 6 := ![1,0,2,4,3,5]
def sourceSign : Fin 6 → ℂ := ![-1,1,1,-1,1,1]
def channelPhase : Fin 6 → ℂ := ![Complex.I,1,1,Complex.I,1,1]
def phasedSource (k : Fin 6) : Operator 4 := channelPhase k • rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k)

theorem sourcePermutation_involutive : Function.Involutive sourcePermutation := by
  intro k
  fin_cases k <;> rfl

theorem channelPhase_normSq (k : Fin 6) : Complex.normSq (channelPhase k) = 1 := by
  fin_cases k <;> norm_num [channelPhase]

theorem rotate_source_table (k : Fin 6) :
    rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) = sourceSign k • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source (sourcePermutation k) := by
  ext i j
  rw [rotate_apply]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [localPhase, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.sourceLabel, Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals,
      sourceSign, sourcePermutation, Matrix.smul_apply, smul_eq_mul]

theorem rotated_projectors_real (i : Fin 3) :
    IsEntrywiseReal (rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.projectors i)) := by
  intro a b
  rw [rotate_apply]
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [localPhase, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.projectors, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.pZero, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.pOne, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.pTwo_entries,
      Matrix.one_apply, Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.add_re]

theorem rotated_spectralProjectors_real (order : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (i : Fin 3) :
    IsEntrywiseReal (rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors order i)) :=
  rotated_projectors_real (order i)

theorem phasedSource_real (k : Fin 6) : IsEntrywiseReal (phasedSource k) := by
  intro i j
  rw [phasedSource, rotate_source_table]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [channelPhase, sourceSign, sourcePermutation, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.sourceLabel,
      Qatlib.Papers.GibbsSampl26.FiniteModels.ExchangeCell.proposals, Matrix.smul_apply, smul_eq_mul]

theorem rotate_population (order : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (v : Fin 3 → ℂ) :
    rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population order v) = ∑ i, v i • rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors order i) := by
  simp only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population, rotate_sum, rotate_smul]

theorem rotated_population_real (order : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (v : Fin 3 → ℝ) :
    IsEntrywiseReal (rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population order (fun i => (v i : ℂ)))) := by
  rw [rotate_population]
  exact isEntrywiseReal_sum _ _ fun i _ =>
    isEntrywiseReal_smul _ _ (rotated_spectralProjectors_real order i)

theorem rotate_spectralFilter (order : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (W : Matrix (Fin 3) (Fin 3) ℂ)
    (A : Operator 4) :
    rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralFilter order W A) =
      ∑ i, ∑ j, W i j •
        (rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors order i)*rotate A*rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors order j)) := by
  simp only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralFilter, rotate_sum, rotate_smul, rotate_mul]

def realFiltered (order : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (W : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 6) : Operator 4 :=
  ∑ i, ∑ j, (W i j : ℂ) •
    (rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors order i)*phasedSource k*rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors order j))

theorem phased_rotated_filter (order : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (W : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 6) :
    channelPhase k • rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralFilter order (fun i j => (W i j : ℂ)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k)) =
      realFiltered order W k := by
  let Wc : Matrix (Fin 3) (Fin 3) ℂ := fun i j => (W i j : ℂ)
  change channelPhase k • rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralFilter order Wc (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k)) = _
  calc
    _ = channelPhase k • (∑ i, ∑ j, Wc i j •
        (rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors order i) * rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) *
          rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors order j))) :=
      congrArg (fun Z : Operator 4 => channelPhase k • Z)
        (rotate_spectralFilter order Wc (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k))
    _ = _ := by
      simp only [realFiltered, Finset.smul_sum, phasedSource,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change (channelPhase k * (W i j : ℂ)) • _ =
        ((W i j : ℂ) * channelPhase k) • _
      rw [mul_comm (channelPhase k)]

theorem realFiltered_real (order : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (W : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 6) :
    IsEntrywiseReal (realFiltered order W k) := by
  apply isEntrywiseReal_sum
  intro i _
  apply isEntrywiseReal_sum
  intro j _
  exact isEntrywiseReal_smul _ _
    (isEntrywiseReal_mul _ _
      (isEntrywiseReal_mul _ _ (rotated_spectralProjectors_real order i) (phasedSource_real k))
      (rotated_spectralProjectors_real order j))


/-- Real thermal legs and real spectral weights preserve the fixed real
structure of every original channel, after its unit-modulus channel phase. -/
theorem phased_rotated_thermalGradient_real (order : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm)
    (d : Fin 3 → ℝ) (W : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 6)
    (X : Operator 4) (hX : IsEntrywiseReal (rotate X)) :
    IsEntrywiseReal (channelPhase k • rotate
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.thermalGradient order (fun i => (d i : ℂ))
        (fun i j => (W i j : ℂ)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X)) := by
  let dc : Fin 3 → ℂ := fun i => (d i : ℂ)
  let dinv : Fin 3 → ℂ := fun i => (dc i)⁻¹
  let Wc : Matrix (Fin 3) (Fin 3) ℂ := fun i j => (W i j : ℂ)
  let P : Operator 4 := rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population order dc)
  let Q : Operator 4 := rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population order dinv)
  let F : Operator 4 := rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralFilter order Wc (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k))
  let Y : Operator 4 := rotate X
  have hP : IsEntrywiseReal P := by
    simpa only [P, dc] using! rotated_population_real order d
  have hPi : IsEntrywiseReal Q := by
    simpa only [Q, dinv, dc, Complex.ofReal_inv] using!
      rotated_population_real order (fun i => (d i)⁻¹)
  have hF := realFiltered_real order W k
  have hphase : channelPhase k • F = realFiltered order W k := by
    simpa only [F, Wc] using! phased_rotated_filter order W k
  have hgrad : rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.thermalGradient order dc Wc (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X) =
      P * F * Q * Y - Y * (Q * F * P) := by
    change rotate ((Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population order dc * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralFilter order Wc (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) *
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population order dinv) * X -
      X * (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population order dinv * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralFilter order Wc (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.population order dc)) = _
    simp only [rotate_sub, rotate_mul]
    rfl
  have hleft (a : ℂ) (P F Q Y : Operator 4) :
      a • (P*F*Q*Y) = P*(a • F)*Q*Y := by
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  have hright (a : ℂ) (P F Q Y : Operator 4) :
      a • (Y*(Q*F*P)) = Y*(Q*(a • F)*P) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  change IsEntrywiseReal (channelPhase k •
    rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.thermalGradient order dc Wc (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X))
  have heq : channelPhase k • rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.thermalGradient order dc Wc (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) X) =
      P * realFiltered order W k * Q * Y - Y * (Q * realFiltered order W k * P) := by
    calc
      _ = channelPhase k • (P * F * Q * Y - Y * (Q * F * P)) :=
        congrArg (fun Z : Operator 4 => channelPhase k • Z) hgrad
      _ = P * (channelPhase k • F) * Q * Y -
          Y * (Q * (channelPhase k • F) * P) := by
        rw [smul_sub, hleft, hright]
      _ = _ := by rw [hphase]
  rw [heq]
  exact isEntrywiseReal_sub _ _
    (isEntrywiseReal_mul _ _
      (isEntrywiseReal_mul _ _ (isEntrywiseReal_mul _ _ hP hF) hPi) hX)
    (isEntrywiseReal_mul _ _ hX
      (isEntrywiseReal_mul _ _ (isEntrywiseReal_mul _ _ hPi hF) hP))

theorem hsInner_phased_rotate (k : Fin 6) (X Y : Operator 4) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (channelPhase k • rotate X) (channelPhase k • rotate Y) =
      Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X Y := by
  rw [Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_smul_left, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right, ← mul_assoc]
  have hp : star (channelPhase k) * channelPhase k = 1 := by
    fin_cases k <;> norm_num [channelPhase]
  rw [hp, one_mul]
  exact hsInner_unitary_conj localUnitary X Y localUnitary_adjoint_mul

def operatorStack {ι : Type*} (C : Fin 6 → ι → Operator 4) :
    Matrix (Fin 6 × (Fin 4 × Fin 4)) ι ℂ :=
  fun row col => C row.1 col row.2.1 row.2.2

theorem operatorStack_gram_entry {ι : Type*} (C : Fin 6 → ι → Operator 4) (a b : ι) :
    ((operatorStack C)ᴴ * operatorStack C) a b =
      ∑ k : Fin 6, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (C k a) (C k b) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, operatorStack,
    Fintype.sum_prod_type, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_eq_sum]

theorem phased_operatorStack_gram {ι : Type*} (C : Fin 6 → ι → Operator 4) :
    (operatorStack (fun k a => channelPhase k • rotate (C k a)))ᴴ *
        operatorStack (fun k a => channelPhase k • rotate (C k a)) =
      (operatorStack C)ᴴ * operatorStack C := by
  ext a b
  simp only [operatorStack_gram_entry, hsInner_phased_rotate]

/-- The actual full complex source Gram is real whenever its input columns
are real in the fixed local-unitary coordinates. No positivity is assumed. -/
theorem thermalGradient_gram_real {ι : Type*} (order : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm)
    (d : Fin 3 → ℝ) (W : Matrix (Fin 3) (Fin 3) ℝ)
    (X : ι → Operator 4) (hX : ∀ a, IsEntrywiseReal (rotate (X a))) :
    IsEntrywiseReal
      ((operatorStack (fun k a => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.thermalGradient order (fun i => (d i : ℂ))
        (fun i j => (W i j : ℂ)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) (X a)))ᴴ *
       operatorStack (fun k a => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.thermalGradient order (fun i => (d i : ℂ))
        (fun i j => (W i j : ℂ)) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k) (X a))) := by
  rw [← phased_operatorStack_gram]
  apply isEntrywiseReal_gram
  intro row col
  exact phased_rotated_thermalGradient_real order d W row.1 (X col) (hX col)
    row.2.1 row.2.2

/-- Actual Gaussian profiles are real; no sign or ordering restriction on
the three energies is needed for the real-structure identity. -/
theorem phased_rotated_actualGradient_real (order : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ)
    (k : Fin 6) (X : Operator 4) (hX : IsEntrywiseReal (rotate X)) :
    IsEntrywiseReal (channelPhase k • rotate (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient order E k X)) := by
  exact phased_rotated_thermalGradient_real order
    (fun i => Real.exp (-E i/4))
    (fun i j => Real.exp (-(E i-E j)^2/8)) k X hX

/-- The true Gaussian-gradient Gram is real on any column family real in
the fixed rotated coordinates. The matrix still acts on complex vectors. -/
theorem actualGradient_gram_real {ι : Type*} (order : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ)
    (X : ι → Operator 4) (hX : ∀ a, IsEntrywiseReal (rotate (X a))) :
    IsEntrywiseReal
      ((operatorStack (fun k a => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient order E k (X a)))ᴴ *
       operatorStack (fun k a => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient order E k (X a))) := by
  exact thermalGradient_gram_real order
    (fun i => Real.exp (-E i/4))
    (fun i j => Real.exp (-(E i-E j)^2/8)) X hX

/-- Pull a real coordinate matrix back to the original physical basis. -/
def unrotate (A : Operator 4) : Operator 4 :=
  localUnitaryᴴ*A*localUnitary

theorem rotate_unrotate (A : Operator 4) : rotate (unrotate A) = A := by
  simp only [rotate, unrotate, Matrix.mul_assoc,
    localUnitary_mul_adjoint, Matrix.mul_one]
  rw [← Matrix.mul_assoc, localUnitary_mul_adjoint, Matrix.one_mul]

theorem unrotate_rotate (A : Operator 4) : unrotate (rotate A) = A := by
  simp only [rotate, unrotate, Matrix.mul_assoc,
    localUnitary_adjoint_mul, Matrix.mul_one]
  rw [← Matrix.mul_assoc, localUnitary_adjoint_mul, Matrix.one_mul]

/-- A concrete complete set of physical input columns. -/
def realInputUnit (ij : Fin 4 × Fin 4) : Operator 4 :=
  unrotate (fun i j => if i = ij.1 ∧ j = ij.2 then 1 else 0)

theorem realInputUnit_rotated_real (ij : Fin 4 × Fin 4) :
    IsEntrywiseReal (rotate (realInputUnit ij)) := by
  let E : Operator 4 := fun i j => if i = ij.1 ∧ j = ij.2 then 1 else 0
  have hrot : rotate (realInputUnit ij) = E := by
    change rotate (unrotate E) = E
    exact rotate_unrotate E
  rw [hrot]
  intro i j
  change (if i = ij.1 ∧ j = ij.2 then (1 : ℂ) else 0).im = 0
  split_ifs <;> rfl

/-- All complex physical operators have an explicit expansion in the sixteen
rotated-real columns. Their coefficients need not be real. -/
theorem realInputUnit_complete (X : Operator 4) :
    X = ∑ ij : Fin 4 × Fin 4, rotate X ij.1 ij.2 • realInputUnit ij := by
  have hinj : Function.Injective rotate := by
    intro A B h
    have hh := congrArg unrotate h
    simpa only [unrotate_rotate] using hh
  apply hinj
  let V : Operator 4 := rotate X
  let c : Fin 4 × Fin 4 → ℂ := fun ij => V ij.1 ij.2
  let E : Fin 4 × Fin 4 → Operator 4 :=
    fun ij i j => if i = ij.1 ∧ j = ij.2 then 1 else 0
  have hcolumn (ij : Fin 4 × Fin 4) : rotate (realInputUnit ij) = E ij := by
    change rotate (unrotate (E ij)) = E ij
    exact rotate_unrotate (E ij)
  have hsum : rotate (∑ ij : Fin 4 × Fin 4, c ij • realInputUnit ij) =
      ∑ ij : Fin 4 × Fin 4, c ij • E ij := by
    refine (rotate_sum Finset.univ (fun ij => c ij • realInputUnit ij)).trans
      (Finset.sum_congr rfl ?_)
    intro ij _
    exact (rotate_smul (c ij) (realInputUnit ij)).trans
      (congrArg (fun Z : Operator 4 => c ij • Z) (hcolumn ij))
  have hentry (ij : Fin 4 × Fin 4) (i j : Fin 4) :
      (c ij • E ij) i j = c ij * (if i = ij.1 ∧ j = ij.2 then 1 else 0) := rfl
  have hcoord : V = ∑ ij : Fin 4 × Fin 4, c ij • E ij := by
    ext i j
    simp only [Matrix.sum_apply, hentry]
    simp [Fintype.sum_prod_type, ite_and, c]
  change V = rotate (∑ ij : Fin 4 × Fin 4, c ij • realInputUnit ij)
  exact hcoord.trans hsum.symm

/-- A concrete full sixteen-column actual Gaussian Gram is real for all
three-energy profiles and all spectral-projector permutations. -/
theorem actualGradient_realInputUnit_gram_real (order : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ) :
    IsEntrywiseReal
      ((operatorStack (fun k a => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient order E k (realInputUnit a)))ᴴ *
       operatorStack (fun k a => Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.actualGradient order E k (realInputUnit a))) :=
  actualGradient_gram_real order E realInputUnit realInputUnit_rotated_real

#print axioms localUnitary_adjoint_mul
#print axioms rotate_source_table
#print axioms rotated_projectors_real
#print axioms phasedSource_real
#print axioms phased_rotated_filter
#print axioms realFiltered_real
#print axioms phased_rotated_thermalGradient_real
#print axioms hsInner_phased_rotate
#print axioms phased_operatorStack_gram
#print axioms thermalGradient_gram_real
#print axioms actualGradient_gram_real
#print axioms rotate_unrotate
#print axioms unrotate_rotate
#print axioms realInputUnit_complete
#print axioms actualGradient_realInputUnit_gram_real

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelRealStructure
