import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.RealMatrixCoordinates
import Qatlib.Concepts.TensorRegisters.RegisterModel.TensorRegisters
import Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.RecursiveSuzukiConsumers
import Mathlib.Tactic
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! Exact Jordan--Wigner matrices, CAR and the original open Ising input list.
Both onsite and neighboring-bond identities preserve the actual spin register.
This file does not assert a finite-time spin/SO spectral correspondence.
-/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TensorRegisters.RegisterModel
open scoped BigOperators Matrix.Norms.L2Operator

abbrev Local := Matrix (Fin 2) (Fin 2) ℂ
abbrev Register (n : ℕ) := Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ

def X : Local := !![0, 1; 1, 0]
def Y : Local := !![0, -Complex.I; Complex.I, 0]
def Z : Local := !![1, 0; 0, -1]

def jwZ {n : ℕ} (j : Fin n) : Register n :=
  productMatrix (fun k => if k < j then X else if k = j then Z else 1)

def jwY {n : ℕ} (j : Fin n) : Register n :=
  productMatrix (fun k => if k < j then X else if k = j then Y else 1)

private theorem X_sq : X * X = 1 := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> norm_num [X]
private theorem Y_sq : Y * Y = 1 := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> norm_num [Y]
private theorem Z_sq : Z * Z = 1 := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> norm_num [Z]

private theorem X_mul_Z : X * Z = -(Z * X) := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> norm_num [X, Z]
private theorem X_mul_Y : X * Y = -(Y * X) := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> norm_num [X, Y]
private theorem Y_mul_Z : Y * Z = -(Z * Y) := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> norm_num [Y, Z]

private theorem product_square {n : ℕ} (f : Fin n → Local)
    (hf : ∀ i, f i * f i = 1) :
    productMatrix f * productMatrix f = (1 : Register n) := by
  rw [productMatrix_mul]
  rw [show (fun i => f i * f i) = (fun _ : Fin n => (1 : Local)) from funext hf]
  exact productMatrix_one

private theorem productMatrix_neg_single {n : ℕ} (f g : Fin n → Local) (j : Fin n)
    (hj : f j = -g j) (hrest : ∀ i, i ≠ j → f i = g i) :
    productMatrix f = -(productMatrix g) := by
  ext x y
  simp only [productMatrix, Matrix.neg_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hp : (∏ i ∈ Finset.univ.erase j, f i (x i) (y i)) =
      ∏ i ∈ Finset.univ.erase j, g i (x i) (y i) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
    exact congrArg (fun M : Local => M (x i) (y i)) (hrest i hne)
  rw [hj, hp]
  simp only [Matrix.neg_apply]
  ring

theorem jwZ_square {n : ℕ} (j : Fin n) : jwZ j * jwZ j = 1 := by
  apply product_square
  intro k
  by_cases hkj : k < j
  · simp [hkj, X_sq]
  · by_cases hke : k = j
    · simp [hke, Z_sq]
    · simp [hkj, hke]

theorem jwY_square {n : ℕ} (j : Fin n) : jwY j * jwY j = 1 := by
  apply product_square
  intro k
  by_cases hkj : k < j
  · simp [hkj, X_sq]
  · by_cases hke : k = j
    · simp [hke, Y_sq]
    · simp [hkj, hke]

theorem jwZ_jwY_anticommute {n : ℕ} (j : Fin n) :
    jwZ j * jwY j = -(jwY j * jwZ j) := by
  unfold jwZ jwY
  rw [productMatrix_mul, productMatrix_mul]
  refine productMatrix_neg_single _ _ j ?_ ?_
  · simp [Y_mul_Z]
  · intro k hne
    by_cases hkj : k < j
    · simp [hkj, X_sq]
    · by_cases hke : k = j
      · exact (hne hke).elim
      · simp [hkj, hke]

#print axioms jwZ_jwY_anticommute
#print axioms jwZ_square
#print axioms jwY_square

/-- Distinct Jordan--Wigner Z-type Majoranas anticommute exactly on any finite register. -/
theorem jwZ_distinct_anticommute {n : ℕ} (j k : Fin n) (hjk : j ≠ k) :
    jwZ j * jwZ k = -(jwZ k * jwZ j) := by
  unfold jwZ
  rw [productMatrix_mul, productMatrix_mul]
  by_cases h : j < k
  · refine productMatrix_neg_single _ _ j ?_ ?_
    · simp [h, X_mul_Z]
    · intro i hne
      by_cases hij : i < j
      · have hik : i < k := lt_trans hij h
        simp [hij, hik]
      · by_cases hik : i < k
        · simp [hij, hik, hne]
        · by_cases hikEq : i = k
          · subst i
            have hkj : ¬ k < j := not_lt_of_ge (le_of_lt h)
            have hkj' : k ≠ j := Ne.symm hjk
            simp [hkj, hkj']
          · simp [hij, hik, hne, hikEq]
  · have h' : k < j := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hjk)
    refine productMatrix_neg_single _ _ k ?_ ?_
    · simp [h', X_mul_Z]
    · intro i hne
      by_cases hik : i < k
      · have hij : i < j := lt_trans hik h'
        simp [hik, hij]
      · by_cases hij : i < j
        · simp [hik, hij, hne]
        · by_cases hijEq : i = j
          · subst i
            have hjk' : ¬ j < k := not_lt_of_ge (le_of_lt h')
            have hji : j ≠ k := hjk
            simp [hjk', hji]
          · simp [hik, hij, hne, hijEq]


theorem jwY_distinct_anticommute {n : ℕ} (j k : Fin n) (hjk : j ≠ k) :
    jwY j * jwY k = -(jwY k * jwY j) := by
  unfold jwY
  rw [productMatrix_mul, productMatrix_mul]
  by_cases h : j < k
  · refine productMatrix_neg_single _ _ j ?_ ?_
    · simp [h, X_mul_Y]
    · intro i hne
      by_cases hij : i < j
      · have hik : i < k := lt_trans hij h
        simp [hij, hik]
      · by_cases hik : i < k
        · simp [hij, hik, hne]
        · by_cases hikEq : i = k
          · subst i
            have hkj : ¬ k < j := not_lt_of_ge (le_of_lt h)
            have hkj' : k ≠ j := Ne.symm hjk
            simp [hkj, hkj']
          · simp [hij, hik, hne, hikEq]
  · have h' : k < j := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hjk)
    refine productMatrix_neg_single _ _ k ?_ ?_
    · simp [h', X_mul_Y]
    · intro i hne
      by_cases hik : i < k
      · have hij : i < j := lt_trans hik h'
        simp [hik, hij]
      · by_cases hij : i < j
        · simp [hik, hij, hne]
        · by_cases hijEq : i = j
          · subst i
            have hjk' : ¬ j < k := not_lt_of_ge (le_of_lt h')
            have hji : j ≠ k := hjk
            simp [hjk', hji]
          · simp [hik, hij, hne, hijEq]




theorem jwZ_jwY_distinct_anticommute {n : ℕ} (j k : Fin n) (hjk : j ≠ k) :
    jwZ j * jwY k = -(jwY k * jwZ j) := by
  unfold jwZ jwY
  rw [productMatrix_mul, productMatrix_mul]
  by_cases h : j < k
  · refine productMatrix_neg_single _ _ j ?_ ?_
    · simp [h, X_mul_Z]
    · intro i hne
      by_cases hij : i < j
      · have hik : i < k := lt_trans hij h
        simp [hij, hik]
      · by_cases hik : i < k
        · simp [hij, hik, hne]
        · by_cases hikEq : i = k
          · subst i
            have hkj : ¬ k < j := not_lt_of_ge (le_of_lt h)
            have hkj' : k ≠ j := Ne.symm hjk
            simp [hkj, hkj']
          · simp [hij, hik, hne, hikEq]
  · have h' : k < j := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hjk)
    refine productMatrix_neg_single _ _ k ?_ ?_
    · simp [h', X_mul_Y]
    · intro i hne
      by_cases hik : i < k
      · have hij : i < j := lt_trans hik h'
        simp [hik, hij]
      · by_cases hij : i < j
        · simp [hik, hij, hne]
        · by_cases hijEq : i = j
          · subst i
            have hjk' : ¬ j < k := not_lt_of_ge (le_of_lt h')
            have hji : j ≠ k := hjk
            simp [hjk', hji]
          · simp [hik, hij, hne, hijEq]



#print axioms jwY_distinct_anticommute


#print axioms jwZ_jwY_distinct_anticommute

#print axioms jwZ_distinct_anticommute

/-- The reverse mixed order follows by swapping the site indices. -/
theorem jwY_jwZ_distinct_anticommute {n : ℕ} (j k : Fin n) (hjk : j ≠ k) :
    jwY j * jwZ k = -(jwZ k * jwY j) := by
  have h := jwZ_jwY_distinct_anticommute k j (Ne.symm hjk)
  calc
    jwY j * jwZ k = - (-(jwY j * jwZ k)) := by simp
    _ = -(jwZ k * jwY j) := by rw [h]

#print axioms jwY_jwZ_distinct_anticommute

private theorem X_hermitian : Xᴴ = X := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> norm_num [X]
private theorem Y_hermitian : Yᴴ = Y := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> norm_num [Y]
private theorem Z_hermitian : Zᴴ = Z := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> norm_num [Z]

theorem jwZ_hermitian {n : ℕ} (j : Fin n) : (jwZ j)ᴴ = jwZ j := by
  unfold jwZ
  rw [productMatrix_adjoint]
  congr 1
  funext k
  by_cases hkj : k < j
  · simp [hkj, X_hermitian]
  · by_cases hke : k = j
    · simp [hke, Z_hermitian]
    · simp [hkj, hke]

theorem jwY_hermitian {n : ℕ} (j : Fin n) : (jwY j)ᴴ = jwY j := by
  unfold jwY
  rw [productMatrix_adjoint]
  congr 1
  funext k
  by_cases hkj : k < j
  · simp [hkj, X_hermitian]
  · by_cases hke : k = j
    · simp [hke, Y_hermitian]
    · simp [hkj, hke]

#print axioms jwZ_hermitian
#print axioms jwY_hermitian

/-- A local operator embedded into one register slot. -/
def slot {n : ℕ} (j : Fin n) (A : Local) : Register n :=
  productMatrix (fun k => if k = j then A else 1)

private theorem Z_mul_Y : Z * Y = (-Complex.I) • X := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> norm_num [Z, Y, X, Matrix.smul_apply]

theorem jwZ_jwY_is_iX {n : ℕ} (j : Fin n) :
    -(jwZ j * jwY j) = slot j (Complex.I • X) := by
  unfold jwZ jwY slot
  rw [productMatrix_mul]
  have hfun : (fun k : Fin n =>
      (if k < j then X else if k = j then Z else 1) *
      (if k < j then X else if k = j then Y else 1)) =
      (fun k => if k = j then (-Complex.I) • X else 1) := by
    funext k
    by_cases hkj : k < j
    · have hne : k ≠ j := ne_of_lt hkj
      simp [hkj, hne, X_sq]
    · by_cases hke : k = j
      · subst k
        simp [Z_mul_Y]
      · simp [hkj, hke]
  rw [hfun]
  have hneg : (fun k : Fin n => if k = j then (-Complex.I) • X else 1) =
      (fun k => if k = j then -(Complex.I • X) else 1) := by
    funext k
    by_cases h : k = j
    · subst k
      simp
    · simp [h]
  rw [hneg]
  have hp := productMatrix_neg_single
    (fun k : Fin n => if k = j then -(Complex.I • X) else 1)
    (fun k : Fin n => if k = j then Complex.I • X else 1) j ?_ ?_
  · have h := congrArg Neg.neg hp
    simpa using h
  · simp
  · intro k hne
    simp [hne]

#print axioms jwZ_jwY_is_iX


/-- The local product fixes the Jordan--Wigner sign convention. -/
private theorem Y_mul_X : Y * X = (-Complex.I) • Z := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> norm_num [Y, X, Z, Matrix.smul_apply]

/-- A neighboring Ising bond on the actual spin register. The two Z operators
act in different slots; no same-site `Z * Z` is substituted. -/
theorem jwY_bond_identity {n : ℕ} (j k : Fin n) (hjk : k.val = j.val + 1) :
    -(jwY j * jwZ k) = slot j (Complex.I • Z) * slot k Z := by
  have hlt : j < k := by change j.val < k.val; omega
  have hne : j ≠ k := ne_of_lt hlt
  unfold jwY jwZ slot
  rw [productMatrix_mul, productMatrix_mul]
  apply neg_eq_iff_eq_neg.mpr
  refine productMatrix_neg_single _ _ j ?_ ?_
  · simp [hlt, hne, Y_mul_X]
  · intro i hij
    by_cases hil : i < j
    · have hik : i < k := lt_trans hil hlt
      simp [hil, hik, hij, ne_of_lt hik, X_sq]
    · by_cases hik : i = k
      · subst i
        have hkl : ¬ k < j := not_lt_of_ge hlt.le
        simp [hkl, hij]
      · have hik' : ¬ i < k := by
          have hn : i.val ≠ j.val := fun h => hij (Fin.ext h)
          change ¬ i.val < k.val
          change ¬ i.val < j.val at hil
          omega
        simp [hil, hik', hij, hik]

#print axioms jwY_bond_identity


/-- A scalar in one tensor slot is one scalar on the entire register. -/
theorem slot_complex_smul {n : ℕ} (j : Fin n) (c : ℂ) (A : Local) :
    slot j (c • A) = c • slot j A := by
  ext x y
  simp only [slot, productMatrix, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [ite_true, Matrix.smul_apply, smul_eq_mul]
  have hp : (∏ i ∈ Finset.univ.erase j,
      (if i = j then c • A else (1 : Local)) (x i) (y i)) =
      ∏ i ∈ Finset.univ.erase j,
      (if i = j then A else (1 : Local)) (x i) (y i) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [(Finset.mem_erase.mp hi).1]
  rw [hp]
  ring

/-- The charged nearest-neighbor bond as a scalar times two actual Z slots. -/
theorem jwY_bond_identity_scalar {n : ℕ} (j k : Fin n)
    (hjk : k.val = j.val + 1) :
    -(jwY j * jwZ k) = Complex.I • (slot j Z * slot k Z) := by
  rw [jwY_bond_identity j k hjk, slot_complex_smul, Matrix.smul_mul]

/-- Endpoints of every edge in the open chain; no wrap-around edge. -/
def edgeLeft {n : ℕ} (e : Fin (n-1)) : Fin n := ⟨e.val, by omega⟩
def edgeRight {n : ℕ} (e : Fin (n-1)) : Fin n := ⟨e.val+1, by omega⟩

/-- The original input order is all fields, then all nearest-neighbor bonds. -/
def isingGenerators (n : ℕ) : List (Register n) :=
  List.ofFn (fun j : Fin n => slot j (Complex.I • X)) ++
  List.ofFn (fun e : Fin (n-1) =>
    Complex.I • (slot (edgeLeft e) Z * slot (edgeRight e) Z))

/-- The very same list represented by Majorana bilinears, without regrouping. -/
def majoranaGenerators (n : ℕ) : List (Register n) :=
  List.ofFn (fun j : Fin n => -(jwZ j * jwY j)) ++
  List.ofFn (fun e : Fin (n-1) => -(jwY (edgeLeft e) * jwZ (edgeRight e)))

theorem ising_generators_majorana (n : ℕ) :
    isingGenerators n = majoranaGenerators n := by
  unfold isingGenerators majoranaGenerators
  congr 1
  · congr 1
    funext j
    exact (jwZ_jwY_is_iX j).symm
  · congr 1
    funext e
    exact (jwY_bond_identity_scalar (edgeLeft e) (edgeRight e) rfl).symm

/-- The sum bridge retains the original spin Hamiltonian and its original order. -/
theorem ising_hamiltonian_majorana (n : ℕ) :
    (isingGenerators n).sum =
      (∑ j : Fin n, -(jwZ j * jwY j)) +
      ∑ e : Fin (n-1), -(jwY (edgeLeft e) * jwZ (edgeRight e)) := by
  rw [ising_generators_majorana]
  simp [majoranaGenerators, List.sum_ofFn]

/-- Exact exponential-list equality at every Suzuki level and repetition count. -/
theorem ising_suzuki_word_majorana (n k : ℕ) (t : ℝ) (r : ℕ) :
    recursiveSuzukiWord (isingGenerators n) k t r =
      recursiveSuzukiWord (majoranaGenerators n) k t r := by
  rw [ising_generators_majorana]

theorem ising_generators_length (n : ℕ) :
    (isingGenerators n).length = n + (n-1) := by
  simp [isingGenerators]

/-- Raw, uncompressed exponent visits, including the empty and one-site chains. -/
theorem ising_suzuki_word_length (n k : ℕ) (t : ℝ) (r : ℕ) :
    (recursiveSuzukiWord (isingGenerators n) k t r).length =
      r * (2 * (n + (n-1)) * 5^k) := by
  have hl := (recursive_suzuki_length_and_mass _ (isingGenerators n) k).1
  simp only [recursiveSuzukiWord, List.length_flatten, List.map_replicate,
    List.sum_replicate, List.length_map, hl, ising_generators_length, smul_eq_mul]

theorem ising_fourth_order_visits (n : ℕ) (t : ℝ) (r : ℕ) :
    (recursiveSuzukiWord (isingGenerators n) 1 t r).length = 10 * (2*n-1) * r := by
  rw [ising_suzuki_word_length]
  have hn : n + (n-1) = 2*n-1 := by omega
  rw [hn]
  ring

#print axioms slot_complex_smul
#print axioms jwY_bond_identity_scalar
#print axioms ising_generators_majorana
#print axioms ising_hamiltonian_majorana
#print axioms ising_suzuki_word_majorana
#print axioms ising_generators_length
#print axioms ising_suzuki_word_length
#print axioms ising_fourth_order_visits


/-- Separate site and parity coordinates give exactly `2*n` Majorana labels. -/

def majorana {n : ℕ} (p : MajoranaIndex n) : Register n :=
  if p.2 then jwY p.1 else jwZ p.1

theorem majorana_square {n : ℕ} (p : MajoranaIndex n) :
    majorana p * majorana p = 1 := by
  rcases p with ⟨j, b⟩
  cases b <;> simp [majorana, jwZ_square, jwY_square]

theorem majorana_hermitian {n : ℕ} (p : MajoranaIndex n) :
    (majorana p)ᴴ = majorana p := by
  rcases p with ⟨j, b⟩
  cases b <;> simp [majorana, jwZ_hermitian, jwY_hermitian]

theorem majorana_anticommute {n : ℕ} (p q : MajoranaIndex n) (hpq : p ≠ q) :
    majorana p * majorana q = -(majorana q * majorana p) := by
  rcases p with ⟨j, b⟩
  rcases q with ⟨k, c⟩
  cases b <;> cases c <;> simp only [majorana, Bool.false_eq_true, if_false, if_true]
  · exact jwZ_distinct_anticommute j k (fun h => hpq (by subst k; rfl))
  · by_cases h : j = k
    · subst k
      exact jwZ_jwY_anticommute j
    · exact jwZ_jwY_distinct_anticommute j k h
  · by_cases h : j = k
    · subst k
      have he := congrArg Neg.neg (jwZ_jwY_anticommute j)
      simpa using he.symm
    · exact jwY_jwZ_distinct_anticommute j k h
  · exact jwY_distinct_anticommute j k (fun h => hpq (by subst k; rfl))

/-- The full matrix Clifford relation, including coincident indices. -/
theorem majorana_car {n : ℕ} (p q : MajoranaIndex n) :
    majorana p * majorana q + majorana q * majorana p =
      if p = q then (2 : ℝ) • (1 : Register n) else 0 := by
  by_cases h : p = q
  · subst q
    simp [majorana_square, two_smul]
  · rw [majorana_anticommute p q h]
    simp [h]

/-- Action of a quadratic monomial; the Kronecker-delta coefficients and signs
are derived from CAR rather than assumed as a representation law. -/
theorem majorana_pair_action {n : ℕ} (p q r : MajoranaIndex n) :
    (majorana p * majorana q) * majorana r - majorana r * (majorana p * majorana q) =
      (if q = r then (2 : ℝ) • majorana p else 0) -
      (if p = r then (2 : ℝ) • majorana q else 0) := by
  calc
    _ = majorana p * (majorana q * majorana r + majorana r * majorana q) -
        (majorana p * majorana r + majorana r * majorana p) * majorana q := by
      noncomm_ring
    _ = _ := by
      rw [majorana_car q r, majorana_car p r]
      simp only [mul_ite, ite_mul, Matrix.mul_smul, Matrix.smul_mul,
        mul_one, one_mul, mul_zero, zero_mul]

#print axioms majorana_square
#print axioms majorana_hermitian
#print axioms majorana_anticommute
#print axioms majorana_car
#print axioms majorana_pair_action


/-- Entrywise two-qubit regression: the bond is i times Z tensor Z, not iI. -/
theorem two_site_bond_entry (x y : Fin 2 → Fin 2) :
    (-(jwY (0 : Fin 2) * jwZ (1 : Fin 2))) x y =
      Complex.I * (Z (x 0) (y 0) * Z (x 1) (y 1)) := by
  have h := congrArg (fun M : Register 2 => M x y)
    (jwY_bond_identity (0 : Fin 2) (1 : Fin 2) (by decide))
  simpa [slot, productMatrix_mul, productMatrix, Fin.prod_univ_two,
    Matrix.smul_apply, smul_eq_mul, mul_assoc] using h

/-- Degenerate chain boundaries are literal lists, not hidden positivity assumptions. -/
theorem ising_boundary_lists :
    isingGenerators 0 = [] ∧
    isingGenerators 1 = [slot (0 : Fin 1) (Complex.I • X)] := by
  simp [isingGenerators, List.ofFn_succ]

#print axioms two_site_bond_entry
#print axioms ising_boundary_lists

end TrotterConnectedIsingResearch
