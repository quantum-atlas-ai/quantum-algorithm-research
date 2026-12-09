module

public import QuantumAlgorithmResearch.SumQLSMinimumEnergyLift.SumQLSSATReadout
public import QuantumAlgorithmResearch.SumQLSMinimumEnergyLift.SumQLSSATResources
public import Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteGatePhaseBoundary
import Mathlib.Logic.Equiv.Fin.Basic

/-!

# Fixed-gate decoder for the square-root factor convention
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public noncomputable section

open scoped Matrix BigOperators ComplexOrder
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Foundations.PureStateMath

namespace SumQLSSat

/-- An addressed Hadamard layer on the selected wires, with identity on the other wires. -/
def partialWalsh {w : ℕ} (S : Finset (Fin w)) : Matrix (Assignment w) (Assignment w) ℂ :=
  fun a b => ∏ i, if i ∈ S then (hadBit (a i) (b i) : ℂ) else if a i = b i then 1 else 0

/-- The layer on an empty set is the identity. -/
theorem partialWalsh_empty (w : ℕ) : partialWalsh (∅ : Finset (Fin w)) = 1 := by
  classical
  ext a b
  rw [Matrix.one_apply]
  by_cases h : a = b
  · simp [partialWalsh, h]
  · obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra! hh
      exact h (funext hh)
    rw [ite_eq_right h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

/-- A singleton layer is the native one-wire Hadamard. -/
theorem partialWalsh_singleton {w : ℕ} (i : Fin w) :
    partialWalsh {i} = finiteCodeMatrix w (.h i.val) := by
  classical
  ext a b
  rw [finiteCodeMatrix, dite_eq_left i.isLt, wireGate_apply]
  by_cases h : ∀ k : Fin w, k ≠ i → a k = b k
  · rw [ite_eq_left h, partialWalsh, Finset.prod_eq_single i]
    · simp only [Finset.mem_singleton, ite_true, Hadamard, Matrix.of_apply]
      cases a i <;> cases b i <;> simp [hadBit, ← Complex.ofReal_inv]
    · intro j _ hj
      simp [hj, h j hj]
    · simp
  · push Not at h
    obtain ⟨j, hji, hj⟩ := h
    rw [ite_eq_right (fun hh => hj (hh j hji)), partialWalsh]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hji, hj]

/-- Adding a fresh wire composes its Hadamard with the existing layer. -/
theorem partialWalsh_insert {w : ℕ} (S : Finset (Fin w)) (i : Fin w) (hi : i ∉ S) :
    partialWalsh S * partialWalsh {i} = partialWalsh (insert i S) := by
  classical
  ext a b
  simp only [Matrix.mul_apply, partialWalsh, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin w => Bool) (fun k x =>
    (if k ∈ S then (hadBit (a k) x : ℂ) else if a k = x then 1 else 0) *
    (if k ∈ ({i} : Finset (Fin w)) then (hadBit x (b k) : ℂ) else if x = b k then 1 else 0))]
  apply Finset.prod_congr rfl
  intro k _
  by_cases hki : k = i
  · subst k
    simp [hi, ite_mul]
  · by_cases hks : k ∈ S
    · simp [hki, hks, mul_ite]
    · simp [hki, hks, mul_ite]

/-- The native circuit word applying H once on each of the supplied wires. -/
def hadamardCodes {w : ℕ} (is : List (Fin w)) : List FiniteGateCode :=
  is.map fun i => .h i.val

/-- The native Hadamard word is legal and has the stated tensor-product semantics. -/
theorem hadamardCodes_matrix {w : ℕ} (is : List (Fin w)) (hi : is.Nodup) :
    finiteWordLegal w (hadamardCodes is) = true ∧
      finiteCodeWordMatrix w (hadamardCodes is) = partialWalsh is.toFinset := by
  classical
  induction is with
  | nil => simp [hadamardCodes, finiteWordLegal, finiteCodeWordMatrix, partialWalsh_empty]
  | cons i is ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hi
    obtain ⟨hlegal, hmatrix⟩ := ih htail
    constructor
    · change (finiteCodeLegal w (.h i.val) && finiteWordLegal w (hadamardCodes is)) = true
      simp [finiteCodeLegal, i.isLt, hlegal]
    · rw [hadamardCodes, List.map_cons, finite_phase_word_cons, ← hadamardCodes, hmatrix,
        ← partialWalsh_singleton, partialWalsh_insert _ _ (by simpa using hnot),
        List.toFinset_cons]

/-- Binary label codes use the ordinary base-two digits of the clause index. -/
def binaryLabel (l : ℕ) : Fin (2 ^ l) ≃ Assignment l :=
  finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Equiv.refl _) boolEquivFin2.symm)

/-- Padded labels and data are stored as the low label wires followed by the data wires. -/
def packedRegister (l n : ℕ) : (Fin (2 ^ l) × Assignment n) ≃ Assignment (l + n) :=
  (Equiv.prodCongr (binaryLabel l) (Equiv.refl _)).trans
    ((Equiv.sumArrowEquivProdArrow (Fin l) (Fin n) Bool).symm.trans
      (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool)))

/-- The positive square root of each local term gives the identity as its polar factor. -/
theorem squareRoot_factor_entry {n m : ℕ} (F : Formula n m) (j : Fin m) (s t : Assignment n) :
    factor F (shift n m) (fun _ => 1) s (j, t) =
      xDiagonal (fun v => Real.sqrt (shift n m + badWeight (F j) v)) s t := by
  rw [factor_block, Matrix.mul_one]

/-- The local factor used by this circuit is the positive square root of the term. -/
theorem squareRootFactor_spec {n : ℕ} (δ : ℝ) (hδ : 0 ≤ δ) (c : Clause n) :
    let B := xDiagonal (fun v => Real.sqrt (δ + badWeight c v))
    B.PosSemidef ∧ B * Bᴴ = localTerm δ c := by
  let f (v : Assignment n) := Real.sqrt (δ + badWeight c v)
  have hdiag : (diag f).PosSemidef := by
    rw [diag, Matrix.posSemidef_diagonal_iff]
    intro i
    exact RCLike.nonneg_iff.mpr ⟨by simp [f], by simp⟩
  refine ⟨?_, ?_⟩
  · change (walsh n * diag f * walsh n).PosSemidef
    simpa only [walsh_adjoint] using hdiag.mul_mul_conjTranspose_same (walsh n)
  · change xDiagonal f * (xDiagonal f)ᴴ = localTerm δ c
    rw [xDiagonal_adjoint, xDiagonal_mul, localTerm]
    congr 1
    funext v
    have h : 0 ≤ δ + badWeight c v := by unfold badWeight; split <;> positivity
    exact Real.mul_self_sqrt h

/-- The executable decoder applies one native H to each data wire, leaving label wires intact. -/
def squareRootDecoderWord (l n : ℕ) : List FiniteGateCode :=
  hadamardCodes (List.ofFn fun i : Fin n => Fin.natAdd l i)

/-- Exactly one decoder gate is emitted per data qubit. -/
theorem squareRootDecoderWord_length (l n : ℕ) : (squareRootDecoderWord l n).length = n := by
  simp [squareRootDecoderWord, hadamardCodes]

/-- The physically addressed decoder word realizes the block Walsh decoder on every label. -/
theorem squareRootDecoderWord_matrix (l n : ℕ) :
    finiteWordLegal (l + n) (squareRootDecoderWord l n) = true ∧
      finiteCodeWordMatrix (l + n) (squareRootDecoderWord l n) =
        Matrix.reindex (packedRegister l n) (packedRegister l n)
          (decoder (m := 2 ^ l) (n := n) (fun _ => 1)) := by
  classical
  let is := List.ofFn fun i : Fin n => Fin.natAdd l i
  have hi : is.Nodup := List.nodup_ofFn.mpr (Fin.natAdd_injective n l)
  obtain ⟨hleg, he⟩ := hadamardCodes_matrix is hi
  refine ⟨hleg, ?_⟩
  change finiteCodeWordMatrix (l + n) (hadamardCodes is) = _
  rw [he]
  ext a b
  obtain ⟨⟨j, s⟩, rfl⟩ := (packedRegister l n).surjective a
  obtain ⟨⟨k, t⟩, rfl⟩ := (packedRegister l n).surjective b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, decoder,
    Matrix.mul_one, block]
  rw [partialWalsh, ← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
  have hleft (i : Fin l) :
      (if finSumFinEquiv (Sum.inl i) ∈ is.toFinset then
        (hadBit (packedRegister l n (j, s) (finSumFinEquiv (Sum.inl i)))
          (packedRegister l n (k, t) (finSumFinEquiv (Sum.inl i))) : ℂ)
        else if packedRegister l n (j, s) (finSumFinEquiv (Sum.inl i)) =
          packedRegister l n (k, t) (finSumFinEquiv (Sum.inl i)) then 1 else 0) =
        if binaryLabel l j i = binaryLabel l k i then 1 else 0 := by
    have hmem : finSumFinEquiv (Sum.inl i) ∉ is.toFinset := by
      intro hh
      obtain ⟨x, hx⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hh)
      have heq : finSumFinEquiv (Sum.inr x) = finSumFinEquiv (Sum.inl i) := hx
      cases finSumFinEquiv.injective heq
    rw [ite_eq_right hmem]
    simp [packedRegister, Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow]
  have hright (i : Fin n) :
      (if finSumFinEquiv (Sum.inr i) ∈ is.toFinset then
        (hadBit (packedRegister l n (j, s) (finSumFinEquiv (Sum.inr i)))
          (packedRegister l n (k, t) (finSumFinEquiv (Sum.inr i))) : ℂ)
        else if packedRegister l n (j, s) (finSumFinEquiv (Sum.inr i)) =
          packedRegister l n (k, t) (finSumFinEquiv (Sum.inr i)) then 1 else 0) =
        (hadBit (s i) (t i) : ℂ) := by
    have hmem : finSumFinEquiv (Sum.inr i) ∈ is.toFinset := by
      simp [is, List.mem_ofFn]
    rw [ite_eq_left hmem]
    simp [packedRegister, Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow]
  simp only [hleft, hright, ← Complex.ofReal_prod]
  change _ * walsh n s t = _
  by_cases h : j = k
  · simp [h]
  · obtain ⟨i, hi⟩ : ∃ i, binaryLabel l j i ≠ binaryLabel l k i := by
      by_contra! heq
      exact h ((binaryLabel l).injective (funext heq))
    rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), zero_mul]

end SumQLSSat
