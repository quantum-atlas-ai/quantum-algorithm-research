import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PhysicalGlobalState
import Qatlib.Concepts.PauliClifford.ExactRank.MeasuredPauliShadows
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.PureStateMath.Tensor
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.ChannelTheory.Stinespring

/-!
# Matching-Augmented Gram SDP Relaxation, Singlet/Hybrid Global States, and Feasibility Repair

This module formalizes the core mathematical links of Route R03
(`R03-matching-augmented-gram.md`)
and the multi-edge global hybrid state of Route R01:

1. **Single-qubit Pauli embedding and Pauli decomposition of `qmcEdgeTerm` (`G63`)**:
   - Defines `embedOneQubit u A` on `Matrix (V → Fin 2) (V → Fin 2) ℂ`.
   - Proves Hermiticity, same-vertex multiplication (`embedOneQubit_mul_same`),
     Pauli involution (`embedOneQubit_pauli_mul_self`), distinct-vertex tensor
     factorization (`embedOneQubit_mul_of_ne : embedOneQubit u A * embedOneQubit v B = embedTwoQubit u v (TensorGate A B)`),
     and the exact Pauli decomposition of `embedTwoQubit u v qmcEdgeTerm`.
2. **Physical quantum state to isotropic Pauli Gram matrix (`statePauliGram ρ`, `G64`)**:
   - Defines `statePauliGram ρ u v = (1/3) ∑ a, Re Tr(ρ σ_u^a σ_v^a)`.
   - Proves unit diagonal (`statePauliGram_diag`), symmetry (`statePauliGram_symm`),
     positive semidefiniteness of all real quadratic forms (`statePauliGram_quadratic_nonneg`),
     exact edge-energy preservation (`statePauliGram_edge_energy`), and unconditional
     box bounds `-1 ≤ statePauliGram ρ u v ≤ 1/3` and `0 ≤ sdpEdgeVal (statePauliGram ρ u v) ≤ 2`
     for every `n`-qubit density matrix `ρ`.
3. **Positive-excess subgraph reduction (`G65`) and unconditional 3-qubit `K₃` SDP feasibility (`G66`)**:
   - Proves that summing `sdpEdgeExcess (s e) = max (sdpEdgeVal (s e) - 1) 0` over any
     finite edge set `F` equals summing `sdpEdgeVal (s e) - 1` over the unweighted
     positive-excess subset `F.filter (fun e => 1 < sdpEdgeVal (s e))`, reducing the
     matching polytope degree (`≤ 1`) and odd-set (`≤ (|S| - 1)/2`) constraints to
     unweighted star and odd-subgraph spectral bounds (`R03.3`, `R03.4`).
   - Extends `triangleHamiltonian_energy_bounds` to arbitrary 3-qubit mixed density
     matrices `ρ` (`triangleHamiltonian_density_energy_bounds`) and proves unconditionally
     that for every 3-qubit density matrix `ρ`, `statePauliGram ρ` satisfies all
     degree and 3-vertex odd-set matching constraints on `K₃`.
4. **Interior center slacks and rational SDP feasibility repair (`G67`, `R03.8`)**:
   - Formalizes the explicit interior center `(C₀, x₀) = (I_n, (1/(4n)) 1_E)` slacks
     and the rational convex repair map `(C', x') = (1 - λ)(C, x) + λ(C₀, x₀)` with
     `λ = η / (η + τ)`, proving exact linear constraint restoration, PSD restoration,
     and the `12 n m η` objective loss bound.
5. **Genuine `n`-qubit singlet matching state (`globalSingletDensity`, `G68`),
   `n`-qubit hybrid state (`globalHybridDensity`, `G69`), and multi-edge Gaussian
   expectation bound (`G70`)**:
   - Constructs `globalSingletDensity M` on `Matrix (V → Fin 2) (V → Fin 2) ℂ`, proving
     PSD, unit trace, exact matched (`qmcEdgeTerm`) and unmatched (`(I/2) ⊗ (I/2)`)
     two-qubit partial traces, and exact `n`-qubit whole-graph energy.
   - Constructs `globalHybridDensity vBloch M_upm M_sing`, proving PSD, unit trace,
     and sample-wise domination over any convex combination of valid matchings on the
     genuine `2^|V| × 2^|V|` graph Hamiltonian.
   - Combines per-edge `correlatedLaw` expectations across arbitrary weighted graphs
     (handling both negative and nonnegative SDP edge correlations) to certify total
     expected hybrid energy `≥ (6143 / 10000) ∑ e, w_e * cardEdgeVal (s_e)`.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchingAugmentedSDP

open scoped BigOperators Matrix ComplexOrder
open Matrix Qatlib MeasureTheory
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPairModel
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianSameLawMoments
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.WholeGraphMatchingEnergy
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.TriangleSpectralBound
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.PhysicalGlobalState

noncomputable section

/-! ## Section 1: Single-qubit Pauli embedding and Pauli decomposition of `qmcEdgeTerm` (`G63`) -/

/-- Embed a single-qubit `2 × 2` matrix `A` on vertex `u` into the `n`-qubit space
`Matrix (V → Fin 2) (V → Fin 2) ℂ`, acting as the identity on all `w ≠ u`. -/
def embedOneQubit {V : Type*} [DecidableEq V] [Fintype V]
    (u : V) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  fun x y =>
    if ∀ w : V, w ≠ u → x w = y w then
      A (x u) (y u)
    else 0

@[simp]
theorem embedOneQubit_one {V : Type*} [DecidableEq V] [Fintype V] (u : V) :
    embedOneQubit u (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext x y
  unfold embedOneQubit
  by_cases hrest : ∀ w : V, w ≠ u → x w = y w
  · rw [if_pos hrest]
    by_cases hxu : x u = y u
    · have hxy : x = y := by
        funext w
        by_cases hwu : w = u
        · subst hwu; exact hxu
        · exact hrest w hwu
      subst hxy
      simp
    · have hxy : x ≠ y := fun h => hxu (congrFun h u)
      simp [hxu, hxy]
  · rw [if_neg hrest]
    have hxy : x ≠ y := by
      intro h
      subst h
      exact hrest (fun _ _ => rfl)
    simp [hxy]

theorem embedOneQubit_conjTranspose {V : Type*} [DecidableEq V] [Fintype V]
    (u : V) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (embedOneQubit u A)ᴴ = embedOneQubit u Aᴴ := by
  ext x y
  unfold embedOneQubit
  simp only [Matrix.conjTranspose_apply]
  by_cases hrest : ∀ w : V, w ≠ u → x w = y w
  · have hrest' : ∀ w : V, w ≠ u → y w = x w := fun w hw => (hrest w hw).symm
    rw [if_pos hrest, if_pos hrest']
  · have hrest' : ¬ ∀ w : V, w ≠ u → y w = x w :=
      fun h => hrest (fun w hw => (h w hw).symm)
    rw [if_neg hrest, if_neg hrest', star_zero]

theorem embedOneQubit_isHermitian {V : Type*} [DecidableEq V] [Fintype V]
    (u : V) {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    (embedOneQubit u A).IsHermitian := by
  rw [Matrix.IsHermitian, embedOneQubit_conjTranspose, hA.eq]

theorem embedOneQubit_apply_eq_sum_setOneQubit {V : Type*} [DecidableEq V] [Fintype V]
    (u : V) (A : Matrix (Fin 2) (Fin 2) ℂ) (x y : V → Fin 2) :
    embedOneQubit u A x y =
      ∑ s : Fin 2, if y = setOneQubit u x s then A (x u) s else 0 := by
  unfold embedOneQubit
  by_cases hrest : ∀ w : V, w ≠ u → x w = y w
  · rw [if_pos hrest]
    have hiff (s : Fin 2) : (y = setOneQubit u x s) ↔ y u = s := by
      constructor
      · intro hy
        rw [hy, setOneQubit_same]
      · intro hs
        funext w
        by_cases hwu : w = u
        · rw [hwu, setOneQubit_same, hs]
        · rw [setOneQubit_of_ne u w hwu, (hrest w hwu).symm]
    simp_rw [hiff]
    simp
  · rw [if_neg hrest]
    symm
    refine Finset.sum_eq_zero fun s _ => if_neg ?_
    intro hy
    apply hrest
    intro w hwu
    rw [hy, setOneQubit_of_ne u w hwu]

/-- Multiplying two single-qubit embeddings on the same vertex `u` embeds their
matrix product `A * B`. -/
theorem embedOneQubit_mul_same {V : Type*} [DecidableEq V] [Fintype V]
    (u : V) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    embedOneQubit u A * embedOneQubit u B = embedOneQubit u (A * B) := by
  ext x z
  rw [Matrix.mul_apply]
  simp_rw [embedOneQubit_apply_eq_sum_setOneQubit u A x]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  unfold embedOneQubit
  by_cases hrest : ∀ w : V, w ≠ u → x w = z w
  · rw [if_pos hrest, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hrest' : ∀ w : V, w ≠ u → setOneQubit u x s w = z w := by
      intro w hwu
      rw [setOneQubit_of_ne u w hwu]
      exact hrest w hwu
    rw [if_pos hrest', setOneQubit_same]
  · rw [if_neg hrest]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hrest' : ¬ ∀ w : V, w ≠ u → setOneQubit u x s w = z w := by
      intro h
      apply hrest
      intro w hwu
      have hw := h w hwu
      rwa [setOneQubit_of_ne u w hwu] at hw
    rw [if_neg hrest', mul_zero]

/-- Multiplying single-qubit embeddings on distinct vertices `u ≠ v` equals the
two-qubit embedding of `TensorGate A B`. -/
theorem embedOneQubit_mul_of_ne {V : Type*} [DecidableEq V] [Fintype V]
    (u v : V) (huv : u ≠ v) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    embedOneQubit u A * embedOneQubit v B = embedTwoQubit u v (TensorGate A B) := by
  ext x z
  rw [Matrix.mul_apply]
  simp_rw [embedOneQubit_apply_eq_sum_setOneQubit u A x]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  unfold embedOneQubit embedTwoQubit
  by_cases hrest : ∀ w : V, w ≠ u → w ≠ v → x w = z w
  · rw [if_pos hrest]
    have hterm (s : Fin 2) :
        A (x u) s * (if ∀ w : V, w ≠ v → setOneQubit u x s w = z w then
          B (setOneQubit u x s v) (z v) else 0) =
        if z u = s then A (x u) s * B (x v) (z v) else 0 := by
      rw [setOneQubit_of_ne u v huv.symm]
      by_cases hzu : z u = s
      · rw [if_pos hzu]
        have hall : ∀ w : V, w ≠ v → setOneQubit u x s w = z w := by
          intro w hwv
          by_cases hwu : w = u
          · rw [hwu, setOneQubit_same, hzu]
          · rw [setOneQubit_of_ne u w hwu]
            exact hrest w hwu hwv
        rw [if_pos hall]
      · rw [if_neg hzu]
        have hnall : ¬ ∀ w : V, w ≠ v → setOneQubit u x s w = z w := by
          intro hall
          have hu := hall u huv
          rw [setOneQubit_same] at hu
          exact hzu hu.symm
        rw [if_neg hnall, mul_zero]
    simp_rw [hterm]
    simp [TensorGate]
  · rw [if_neg hrest]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hnall : ¬ ∀ w : V, w ≠ v → setOneQubit u x s w = z w := by
      intro hall
      apply hrest
      intro w hwu hwv
      have hw := hall w hwv
      rwa [setOneQubit_of_ne u w hwu] at hw
    rw [if_neg hnall, mul_zero]

/-- Single-qubit embeddings on distinct vertices commute. -/
theorem embedOneQubit_comm_of_ne {V : Type*} [DecidableEq V] [Fintype V]
    (u v : V) (huv : u ≠ v) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    embedOneQubit u A * embedOneQubit v B = embedOneQubit v B * embedOneQubit u A := by
  rw [embedOneQubit_mul_of_ne u v huv, embedOneQubit_mul_of_ne v u huv.symm]
  ext x y
  unfold embedTwoQubit
  have hiff :
      (∀ w : V, w ≠ u → w ≠ v → x w = y w) ↔
      (∀ w : V, w ≠ v → w ≠ u → x w = y w) := by
    constructor <;> intro h w h1 h2 <;> exact h w h2 h1
  by_cases hrest : ∀ w : V, w ≠ u → w ≠ v → x w = y w
  · have hrest' : ∀ w : V, w ≠ v → w ≠ u → x w = y w := hiff.mp hrest
    rw [if_pos hrest, if_pos hrest']
    simp only [TensorGate, Matrix.kronecker_apply]
    ring
  · have hrest' : ¬ ∀ w : V, w ≠ v → w ≠ u → x w = y w := fun h => hrest (hiff.mpr h)
    rw [if_neg hrest, if_neg hrest']

/-- Single-qubit Pauli matrices are Hermitian. -/
theorem pauliMatrix_isHermitian (a : Fin 3) : (pauliMatrix a).IsHermitian := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMatrix, Matrix.conjTranspose_apply, pauliX, pauliY, pauliZ]


/-- Embedded single-qubit Pauli operators are Hermitian on `V → Fin 2`. -/
theorem embedOneQubit_pauli_isHermitian {V : Type*} [DecidableEq V] [Fintype V]
    (u : V) (a : Fin 3) :
    (embedOneQubit u (pauliMatrix a)).IsHermitian :=
  embedOneQubit_isHermitian u (pauliMatrix_isHermitian a)

/-- Embedded single-qubit Pauli operators square to the `n`-qubit identity matrix. -/
theorem embedOneQubit_pauli_mul_self {V : Type*} [DecidableEq V] [Fintype V]
    (u : V) (a : Fin 3) :
    embedOneQubit u (pauliMatrix a) * embedOneQubit u (pauliMatrix a) = 1 := by
  rw [embedOneQubit_mul_same, Qatlib.Concepts.PauliClifford.ExactRank.pauliMatrix_mul_self, embedOneQubit_one]

/-- Pauli sum representation of `qmcEdgeTerm` on `Fin 2 × Fin 2`. -/
theorem qmcEdgeTerm_eq_pauli_sum :
    qmcEdgeTerm =
      (1 / 4 : ℂ) • ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
        ∑ a : Fin 3, TensorGate (pauliMatrix a) (pauliMatrix a)) := by
  rw [Fin.sum_univ_three, pauliMatrix_zero, pauliMatrix_one, pauliMatrix_two]
  unfold qmcEdgeTerm
  ext p q
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply]
  ring

theorem embedTwoQubit_one {V : Type*} [DecidableEq V] [Fintype V] (u v : V) :
    embedTwoQubit u v (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 1 := by
  ext x y
  unfold embedTwoQubit
  by_cases hrest : ∀ w : V, w ≠ u → w ≠ v → x w = y w
  · rw [if_pos hrest]
    by_cases hpair : (x u, x v) = (y u, y v)
    · have hxy : x = y := by
        funext w
        by_cases hwu : w = u
        · subst hwu; exact (Prod.ext_iff.mp hpair).1
        · by_cases hwv : w = v
          · subst hwv; exact (Prod.ext_iff.mp hpair).2
          · exact hrest w hwu hwv
      subst hxy
      simp
    · have hxy : x ≠ y := fun h => hpair (by simp [h])
      simp [hpair, hxy]
  · rw [if_neg hrest]
    have hxy : x ≠ y := by
      intro h
      subst h
      exact hrest (fun _ _ _ => rfl)
    simp [hxy]

theorem embedTwoQubit_sub {V : Type*} [DecidableEq V] [Fintype V]
    (u v : V) (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embedTwoQubit u v (A - B) = embedTwoQubit u v A - embedTwoQubit u v B := by
  ext x y
  rw [Matrix.sub_apply]
  unfold embedTwoQubit
  by_cases hrest : ∀ w : V, w ≠ u → w ≠ v → x w = y w
  · rw [if_pos hrest, if_pos hrest, if_pos hrest, Matrix.sub_apply]
  · rw [if_neg hrest, if_neg hrest, if_neg hrest, sub_zero]

theorem embedTwoQubit_sum {V ι : Type*} [DecidableEq V] [Fintype V]
    (u v : V) (s : Finset ι) (f : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embedTwoQubit u v (∑ i ∈ s, f i) = ∑ i ∈ s, embedTwoQubit u v (f i) := by
  ext x y
  unfold embedTwoQubit
  by_cases hrest : ∀ w : V, w ≠ u → w ≠ v → x w = y w
  · rw [if_pos hrest, Matrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [if_pos hrest]
  · rw [if_neg hrest, Matrix.sum_apply]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg hrest]

/-- Exact decomposition of the embedded two-qubit QMC edge projector into
products of single-qubit Pauli embeddings on `V → Fin 2`. -/
theorem embedTwoQubit_qmcEdgeTerm_eq_pauli_sum {V : Type*} [DecidableEq V] [Fintype V]
    (u v : V) (huv : u ≠ v) :
    embedTwoQubit u v qmcEdgeTerm =
      (1 / 4 : ℂ) • ((1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) -
        ∑ a : Fin 3, embedOneQubit u (pauliMatrix a) * embedOneQubit v (pauliMatrix a)) := by
  rw [qmcEdgeTerm_eq_pauli_sum, embedTwoQubit_smul, embedTwoQubit_sub,
    embedTwoQubit_one, embedTwoQubit_sum]
  congr 2
  refine Finset.sum_congr rfl fun a _ => ?_
  exact (embedOneQubit_mul_of_ne u v huv (pauliMatrix a) (pauliMatrix a)).symm

/-! ## Section 2: Physical quantum state to isotropic Pauli Gram matrix (`G64`) -/

/-- For any positive-semidefinite matrix `Q`, every diagonal entry has non-negative
real part. -/
theorem posSemidef_diag_re_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    {Q : Matrix I I ℂ} (hQ : Q.PosSemidef) (i : I) :
    0 ≤ (Q i i).re := by
  have hdot := hQ.2 (Finsupp.single i (1 : ℂ))
  have hval :
      ((Finsupp.single i (1 : ℂ)).sum fun j xj =>
        (Finsupp.single i (1 : ℂ)).sum fun k xk => star xj * Q j k * xk) = Q i i := by
    simp
  rw [hval] at hdot
  exact (Complex.le_def.mp hdot).1

/-- For any positive-semidefinite matrix `Q`, `(Matrix.trace Q).re ≥ 0`. -/
theorem posSemidef_trace_re_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    {Q : Matrix I I ℂ} (hQ : Q.PosSemidef) :
    0 ≤ (Matrix.trace Q).re := by
  unfold Matrix.trace Matrix.diag
  rw [Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => posSemidef_diag_re_nonneg hQ i

/-- For any positive-semidefinite matrix `ρ` and arbitrary matrix `M`,
`0 ≤ (Matrix.trace ((Mᴴ * M) * ρ)).re`. -/
theorem trace_conjTranspose_mul_self_posSemidef_re_nonneg
    {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) {ρ : Matrix I I ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ (Matrix.trace ((Mᴴ * M) * ρ)).re := by
  have htr : Matrix.trace ((Mᴴ * M) * ρ) = Matrix.trace (M * ρ * Mᴴ) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm Mᴴ (M * ρ), Matrix.mul_assoc]
  rw [htr]
  exact posSemidef_trace_re_nonneg (hρ.mul_mul_conjTranspose_same M)

/-- For any positive-semidefinite matrix `ρ` and Hermitian matrix `S`,
`0 ≤ (Matrix.trace (ρ * (S * S))).re`. -/
theorem trace_mul_hermitian_sq_posSemidef_re_nonneg
    {I : Type*} [Fintype I] [DecidableEq I]
    {S ρ : Matrix I I ℂ} (hS : S.IsHermitian) (hρ : ρ.PosSemidef) :
    0 ≤ (Matrix.trace (ρ * (S * S))).re := by
  have hsq : Sᴴ * S = S * S := by rw [hS.eq]
  rw [Matrix.trace_mul_comm ρ (S * S), ← hsq]
  exact trace_conjTranspose_mul_self_posSemidef_re_nonneg S hρ

/-- Isotropic Pauli correlation matrix `C^ρ` associated with an `n`-qubit state `ρ`
(Equation R03.2 in `R03-matching-augmented-gram.md`):
`C^ρ_{uv} = (1 / 3) ∑_{a ∈ {X, Y, Z}} Re Tr(ρ σ_u^a σ_v^a)`. -/
def statePauliGram {V : Type*} [DecidableEq V] [Fintype V]
    (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ) (u v : V) : ℝ :=
  (1 / 3 : ℝ) *
    ∑ a : Fin 3,
      (Matrix.trace
        (ρ * (embedOneQubit u (pauliMatrix a) * embedOneQubit v (pauliMatrix a)))).re

/-- Unit diagonal of `statePauliGram`: if `Matrix.trace ρ = 1`, then
`statePauliGram ρ u u = 1` for every vertex `u : V`. -/
theorem statePauliGram_diag {V : Type*} [DecidableEq V] [Fintype V]
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hρ_tr : Matrix.trace ρ = 1) (u : V) :
    statePauliGram ρ u u = 1 := by
  unfold statePauliGram
  have hterm (a : Fin 3) :
      (Matrix.trace
        (ρ * (embedOneQubit u (pauliMatrix a) * embedOneQubit u (pauliMatrix a)))).re = 1 := by
    rw [embedOneQubit_pauli_mul_self u a, mul_one, hρ_tr, Complex.one_re]
  simp_rw [hterm]
  norm_num

/-- Symmetry of `statePauliGram`: `statePauliGram ρ u v = statePauliGram ρ v u`
for every `u, v : V`. -/
theorem statePauliGram_symm {V : Type*} [DecidableEq V] [Fintype V]
    (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ) (u v : V) :
    statePauliGram ρ u v = statePauliGram ρ v u := by
  by_cases huv : u = v
  · subst huv; rfl
  · unfold statePauliGram
    refine congrArg ((1 / 3 : ℝ) * ·) (Finset.sum_congr rfl fun a _ => ?_)
    exact congrArg (fun M => (Matrix.trace (ρ * M)).re)
      (embedOneQubit_comm_of_ne u v huv (pauliMatrix a) (pauliMatrix a))

/-- Positive semidefiniteness of `statePauliGram ρ`: for every positive-semidefinite
`n`-qubit matrix `ρ` and every real coefficient vector `c : V → ℝ`,
`0 ≤ ∑ u : V, ∑ v : V, c u * c v * statePauliGram ρ u v`. -/
theorem statePauliGram_quadratic_nonneg {V : Type*} [DecidableEq V] [Fintype V]
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hρ : ρ.PosSemidef)
    (c : V → ℝ) :
    0 ≤ ∑ u : V, ∑ v : V, c u * c v * statePauliGram ρ u v := by
  have h1 :
      (∑ u : V, ∑ v : V, c u * c v * statePauliGram ρ u v) =
      ∑ a : Fin 3, (1 / 3 : ℝ) *
        ∑ u : V, ∑ v : V, c u * c v *
          (Matrix.trace (ρ * (embedOneQubit u (pauliMatrix a) *
            embedOneQubit v (pauliMatrix a)))).re := by
    unfold statePauliGram
    simp_rw [Finset.mul_sum]
    conv_lhs =>
      enter [2, u]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [h1]
  refine Finset.sum_nonneg fun a _ => ?_
  refine mul_nonneg (by norm_num) ?_
  let S : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
    ∑ u : V, ((c u : ℝ) : ℂ) • embedOneQubit u (pauliMatrix a)
  have hS_herm : S.IsHermitian := by
    rw [Matrix.IsHermitian]
    dsimp [S]
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.conjTranspose_smul, (embedOneQubit_pauli_isHermitian u a).eq]
    simp
  have hS_sq :
      S * S =
        ∑ u : V, ∑ v : V,
          ((c u * c v : ℝ) : ℂ) •
            (embedOneQubit u (pauliMatrix a) * embedOneQubit v (pauliMatrix a)) := by
    dsimp [S]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have htr :
      (Matrix.trace (ρ * (S * S))).re =
        ∑ u : V, ∑ v : V, c u * c v *
          (Matrix.trace (ρ * (embedOneQubit u (pauliMatrix a) *
            embedOneQubit v (pauliMatrix a)))).re := by
    rw [hS_sq, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [← htr]
  exact trace_mul_hermitian_sq_posSemidef_re_nonneg hS_herm hρ

/-- Statement-normalized (`/4`) SDP edge value `(1 - 3 s) / 4`. -/
def cardEdgeVal (s : ℝ) : ℝ :=
  (1 - 3 * s) / 4

/-- Paper-normalized (`/2`) SDP edge value `g(s) = (1 - 3 s) / 2 = 2 * cardEdgeVal s`. -/
def sdpEdgeVal (s : ℝ) : ℝ :=
  (1 - 3 * s) / 2

/-- Paper-normalized (`/2`) positive excess `q(s) = max(g(s) - 1, 0)`. -/
def sdpEdgeExcess (s : ℝ) : ℝ :=
  max (sdpEdgeVal s - 1) 0

theorem sdpEdgeVal_eq_two_mul_cardEdgeVal (s : ℝ) :
    sdpEdgeVal s = 2 * cardEdgeVal s := by
  unfold sdpEdgeVal cardEdgeVal
  ring

/-- Objective preservation: for any `n`-qubit state `ρ` with `Matrix.trace ρ = 1`
and any distinct vertices `u ≠ v`, the statement-normalized SDP edge value
`cardEdgeVal (statePauliGram ρ u v) = (1 - 3 * statePauliGram ρ u v) / 4` equals the
exact QMC edge energy `(Matrix.trace (embedTwoQubit u v qmcEdgeTerm * ρ)).re`. -/
theorem statePauliGram_edge_energy {V : Type*} [DecidableEq V] [Fintype V]
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hρ_tr : Matrix.trace ρ = 1)
    (u v : V) (huv : u ≠ v) :
    cardEdgeVal (statePauliGram ρ u v) =
      (Matrix.trace (embedTwoQubit u v qmcEdgeTerm * ρ)).re := by
  rw [embedTwoQubit_qmcEdgeTerm_eq_pauli_sum u v huv]
  rw [Matrix.smul_mul, Matrix.sub_mul, one_mul, Matrix.sum_mul,
    Matrix.trace_smul, Matrix.trace_sub, hρ_tr, Matrix.trace_sum]
  have hcomm (a : Fin 3) :
      Matrix.trace (embedOneQubit u (pauliMatrix a) * embedOneQubit v (pauliMatrix a) * ρ) =
        Matrix.trace (ρ * (embedOneQubit u (pauliMatrix a) * embedOneQubit v (pauliMatrix a))) :=
    Matrix.trace_mul_comm _ ρ
  simp_rw [hcomm]
  unfold cardEdgeVal statePauliGram
  simp only [smul_eq_mul, Complex.mul_re, Complex.sub_re, Complex.one_re,
    Complex.re_sum]
  norm_num
  ring

/-- Every `n`-qubit density matrix `ρ` (`ρ.PosSemidef` and `Matrix.trace ρ = 1`)
has edge energy in `[0, 1]` on every pair of distinct vertices `u ≠ v`. -/
theorem embedTwoQubit_qmcEdgeTerm_density_energy_bounds
    {V : Type*} [DecidableEq V] [Fintype V]
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hρ_tr : Matrix.trace ρ = 1)
    (u v : V) (huv : u ≠ v) :
    0 ≤ (Matrix.trace (embedTwoQubit u v qmcEdgeTerm * ρ)).re ∧
      (Matrix.trace (embedTwoQubit u v qmcEdgeTerm * ρ)).re ≤ 1 := by
  set P := embedTwoQubit u v qmcEdgeTerm
  have hP_herm : P.IsHermitian := embedTwoQubit_qmcEdgeTerm_isHermitian u v huv
  have hP_idem : P * P = P := embedTwoQubit_qmcEdgeTerm_idem u v huv
  have hlow : 0 ≤ (Matrix.trace (P * ρ)).re := by
    have hgram : Pᴴ * P = P := by rw [hP_herm.eq, hP_idem]
    rw [← hgram]
    exact trace_conjTranspose_mul_self_posSemidef_re_nonneg P hρ
  have hQ_gram : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm.eq]
    calc
      (1 - P) * (1 - P) = 1 - P - P + P * P := by
        ext x y
        simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.sub_apply, Matrix.add_apply]
        ring
      _ = 1 - P := by rw [hP_idem]; abel
  have hup0 : 0 ≤ (Matrix.trace ((1 - P) * ρ)).re := by
    rw [← hQ_gram]
    exact trace_conjTranspose_mul_self_posSemidef_re_nonneg (1 - P) hρ
  have htr_sub : (Matrix.trace ((1 - P) * ρ)).re = 1 - (Matrix.trace (P * ρ)).re := by
    rw [Matrix.sub_mul, one_mul, Matrix.trace_sub, hρ_tr, Complex.sub_re, Complex.one_re]
  exact ⟨hlow, by linarith⟩

/-- Unconditional SDP box constraints (`R03.1`) for every physical `n`-qubit density
matrix `ρ`: for all `u ≠ v`, `-1 ≤ statePauliGram ρ u v ≤ 1 / 3` and
`0 ≤ sdpEdgeVal (statePauliGram ρ u v) ≤ 2`. -/
theorem statePauliGram_box_bounds {V : Type*} [DecidableEq V] [Fintype V]
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hρ_tr : Matrix.trace ρ = 1)
    (u v : V) (huv : u ≠ v) :
    (-1 ≤ statePauliGram ρ u v ∧ statePauliGram ρ u v ≤ 1 / 3) ∧
      (0 ≤ sdpEdgeVal (statePauliGram ρ u v) ∧ sdpEdgeVal (statePauliGram ρ u v) ≤ 2) := by
  have hbounds := embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ hρ_tr u v huv
  rw [← statePauliGram_edge_energy hρ_tr u v huv] at hbounds
  unfold cardEdgeVal sdpEdgeVal at *
  constructor <;> constructor <;> linarith

/-! ## Section 3: Positive-excess subgraph reduction (`G65`) and 3-qubit `K₃` SDP feasibility (`G66`) -/

theorem sdpEdgeExcess_eq_ite (s : ℝ) :
    sdpEdgeExcess s = if 1 < sdpEdgeVal s then sdpEdgeVal s - 1 else 0 := by
  unfold sdpEdgeExcess
  by_cases h : 1 < sdpEdgeVal s
  · rw [if_pos h, max_eq_left (by linarith)]
  · rw [if_neg h, max_eq_right (by linarith)]

/-- Positive-excess subgraph identity (`R03.3` / `R03.4`): summing `sdpEdgeExcess (s e)`
over any finite edge set `F` equals summing `sdpEdgeVal (s e) - 1` over the unweighted
positive-excess subset `F.filter (fun e => 1 < sdpEdgeVal (s e))`. -/
theorem sum_sdpEdgeExcess_eq_sum_filter {E : Type*} [DecidableEq E]
    (F : Finset E) (s : E → ℝ) :
    (∑ e ∈ F, sdpEdgeExcess (s e)) =
      ∑ e ∈ F.filter (fun e => 1 < sdpEdgeVal (s e)), (sdpEdgeVal (s e) - 1) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact sdpEdgeExcess_eq_ite (s e)

/-- Degree constraint reduction (`R03.3`): if the unweighted positive-excess star
subgraph `F.filter (fun e => 1 < sdpEdgeVal (s e))` satisfies the unweighted star
spectral bound `∑ e, sdpEdgeVal (s e) ≤ |F⁺| + 1`, then `∑ e ∈ F, sdpEdgeExcess (s e) ≤ 1`. -/
theorem sdpEdgeExcess_degree_bound_of_star_spectral {E : Type*} [DecidableEq E]
    (F : Finset E) (s : E → ℝ)
    (hstar :
      (∑ e ∈ F.filter (fun e => 1 < sdpEdgeVal (s e)), sdpEdgeVal (s e)) ≤
        ((F.filter (fun e => 1 < sdpEdgeVal (s e))).card : ℝ) + 1) :
    (∑ e ∈ F, sdpEdgeExcess (s e)) ≤ 1 := by
  rw [sum_sdpEdgeExcess_eq_sum_filter, Finset.sum_sub_distrib, Finset.sum_const, nsmul_one]
  linarith

/-- Odd-set constraint reduction (`R03.4`): if the unweighted positive-excess subgraph
`F.filter (fun e => 1 < sdpEdgeVal (s e))` on an odd vertex set `S` satisfies the
unweighted odd-set spectral bound `∑ e, sdpEdgeVal (s e) ≤ |F⁺| + m` (with `m = (|S| - 1)/2`),
then `∑ e ∈ F, sdpEdgeExcess (s e) ≤ m`. -/
theorem sdpEdgeExcess_oddSet_bound_of_odd_spectral {E : Type*} [DecidableEq E]
    (F : Finset E) (s : E → ℝ) (m : ℝ)
    (hodd :
      (∑ e ∈ F.filter (fun e => 1 < sdpEdgeVal (s e)), sdpEdgeVal (s e)) ≤
        ((F.filter (fun e => 1 < sdpEdgeVal (s e))).card : ℝ) + m) :
    (∑ e ∈ F, sdpEdgeExcess (s e)) ≤ m := by
  rw [sum_sdpEdgeExcess_eq_sum_filter, Finset.sum_sub_distrib, Finset.sum_const, nsmul_one]
  linarith

/-- Extension of `triangleHamiltonian_energy_bounds` from pure states to arbitrary
3-qubit density matrices `ρ` (`ρ.PosSemidef` and `Matrix.trace ρ = 1`):
`0 ≤ (Matrix.trace (triangleHamiltonian * ρ)).re ≤ 3 / 2`. -/
theorem triangleHamiltonian_density_energy_bounds
    {ρ : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hρ_tr : Matrix.trace ρ = 1) :
    0 ≤ (Matrix.trace (triangleHamiltonian * ρ)).re ∧
      (Matrix.trace (triangleHamiltonian * ρ)).re ≤ 3 / 2 := by
  have hlow_gram : (2 / 3 : ℂ) • (triangleHamiltonianᴴ * triangleHamiltonian) =
      triangleHamiltonian := by
    rw [triangleHamiltonian_isHermitian.eq, triangleHamiltonian_sq, smul_smul]
    norm_num
  have hlow : 0 ≤ (Matrix.trace (triangleHamiltonian * ρ)).re := by
    rw [← hlow_gram, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.mul_re]
    have h0 := trace_conjTranspose_mul_self_posSemidef_re_nonneg triangleHamiltonian hρ
    have him : ((2 / 3 : ℂ).im) = 0 := by norm_num
    have hre : ((2 / 3 : ℂ).re) = 2 / 3 := by norm_num
    rw [him, hre, zero_mul, sub_zero]
    linarith
  let B : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
    (3 / 2 : ℂ) • (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) - triangleHamiltonian
  have hB_herm : Bᴴ = B := by
    dsimp [B]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      triangleHamiltonian_isHermitian.eq]
    norm_num
  have hup_gram : (2 / 3 : ℂ) • (Bᴴ * B) = B := by
    rw [hB_herm]
    dsimp [B]
    have hexp :
        ((3 / 2 : ℂ) • (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) - triangleHamiltonian) *
        ((3 / 2 : ℂ) • (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) - triangleHamiltonian) =
        (9 / 4 : ℂ) • (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) -
          (3 : ℂ) • triangleHamiltonian +
          triangleHamiltonian * triangleHamiltonian := by
      ext x y
      simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul,
        smul_smul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hexp, triangleHamiltonian_sq]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hup0 : 0 ≤ (Matrix.trace (B * ρ)).re := by
    rw [← hup_gram, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]
    have h0 := trace_conjTranspose_mul_self_posSemidef_re_nonneg B hρ
    have him : ((2 / 3 : ℂ).im) = 0 := by norm_num
    have hre : ((2 / 3 : ℂ).re) = 2 / 3 := by norm_num
    rw [him, hre, zero_mul, sub_zero]
    linarith
  have hB_tr : (Matrix.trace (B * ρ)).re = 3 / 2 - (Matrix.trace (triangleHamiltonian * ρ)).re := by
    dsimp [B]
    rw [Matrix.sub_mul, Matrix.smul_mul, one_mul, Matrix.trace_sub, Matrix.trace_smul,
      hρ_tr, smul_eq_mul, mul_one, Complex.sub_re]
    norm_num
  exact ⟨hlow, by linarith⟩

/-- Unconditional 3-qubit `K₃` matching-augmented SDP feasibility (`G66`):
for every 3-qubit density matrix `ρ` (`ρ.PosSemidef` and `Matrix.trace ρ = 1`),
the isotropic Pauli Gram matrix `statePauliGram ρ` satisfies:
1. Paper-normalized edge sum `∑_{e ∈ E(K₃)} g_e(C^ρ) ≤ 3` (equivalently statement energy `≤ 3/2`),
2. All three vertex degree constraints `q_{01} + q_{02} ≤ 1`, `q_{01} + q_{12} ≤ 1`,
   and `q_{02} + q_{12} ≤ 1`,
3. The 3-vertex odd-set constraint `q_{01} + q_{12} + q_{02} ≤ 1 = (3 - 1) / 2`. -/
theorem triangle_statePauliGram_sdp_feasible
    {ρ : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hρ_tr : Matrix.trace ρ = 1) :
    let s01 := statePauliGram ρ 0 1
    let s12 := statePauliGram ρ 1 2
    let s02 := statePauliGram ρ 0 2
    sdpEdgeVal s01 + sdpEdgeVal s12 + sdpEdgeVal s02 ≤ 3 ∧
      sdpEdgeExcess s01 + sdpEdgeExcess s02 ≤ 1 ∧
      sdpEdgeExcess s01 + sdpEdgeExcess s12 ≤ 1 ∧
      sdpEdgeExcess s02 + sdpEdgeExcess s12 ≤ 1 ∧
      sdpEdgeExcess s01 + sdpEdgeExcess s12 + sdpEdgeExcess s02 ≤ 1 := by
  dsimp only
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hb01 := (statePauliGram_box_bounds hρ hρ_tr 0 1 h01).2
  have hb12 := (statePauliGram_box_bounds hρ hρ_tr 1 2 h12).2
  have hb02 := (statePauliGram_box_bounds hρ hρ_tr 0 2 h02).2
  have he01 := statePauliGram_edge_energy hρ_tr 0 1 h01
  have he12 := statePauliGram_edge_energy hρ_tr 1 2 h12
  have he02 := statePauliGram_edge_energy hρ_tr 0 2 h02
  have htri := (triangleHamiltonian_density_energy_bounds hρ hρ_tr).2
  have htr_sum :
      (Matrix.trace (triangleHamiltonian * ρ)).re =
        cardEdgeVal (statePauliGram ρ 0 1) +
          cardEdgeVal (statePauliGram ρ 1 2) +
          cardEdgeVal (statePauliGram ρ 0 2) := by
    unfold triangleHamiltonian
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
      Complex.add_re, Complex.add_re, ← he01, ← he12, ← he02]
  have hg_sum :
      sdpEdgeVal (statePauliGram ρ 0 1) +
        sdpEdgeVal (statePauliGram ρ 1 2) +
        sdpEdgeVal (statePauliGram ρ 0 2) ≤ 3 := by
    rw [sdpEdgeVal_eq_two_mul_cardEdgeVal, sdpEdgeVal_eq_two_mul_cardEdgeVal,
      sdpEdgeVal_eq_two_mul_cardEdgeVal]
    linarith
  set g01 := sdpEdgeVal (statePauliGram ρ 0 1)
  set g12 := sdpEdgeVal (statePauliGram ρ 1 2)
  set g02 := sdpEdgeVal (statePauliGram ρ 0 2)
  unfold sdpEdgeExcess
  rcases max_cases (g01 - 1) 0 with ⟨hq01, hq01'⟩ | ⟨hq01, hq01'⟩ <;>
    rcases max_cases (g12 - 1) 0 with ⟨hq12, hq12'⟩ | ⟨hq12, hq12'⟩ <;>
    rcases max_cases (g02 - 1) 0 with ⟨hq02, hq02'⟩ | ⟨hq02, hq02'⟩ <;>
    refine ⟨hg_sum, ?_, ?_, ?_, ?_⟩ <;> linarith

/-! ## Section 4: Interior center slacks and rational SDP feasibility repair (`G67`, `R03.8`) -/

/-- Explicit interior slack parameter `τ(n) = 1 / (4 n)` for `n ≥ 1` vertices
(`R03-matching-augmented-gram.md`, Section "多项式分离、相对内点与误差修复"). -/
def sdpCenterSlack (n : ℝ) : ℝ :=
  1 / (4 * n)

/-- Convex repair weight `λ(η, τ) = η / (η + τ)` (`Equation R03.8`). -/
def sdpRepairLambda (η τ : ℝ) : ℝ :=
  η / (η + τ)

/-- Repaired point `(1 - λ) x + λ x₀` (`Equation R03.8`). -/
def sdpRepairPoint (η τ x x₀ : ℝ) : ℝ :=
  (1 - sdpRepairLambda η τ) * x + sdpRepairLambda η τ * x₀

/-- Interior slacks at the explicit center `(C₀, x₀) = (I_n, τ 1_E)` where `C_{0,e} = 0`
(`g_e(C₀) = 1/2`) and `x_{0,e} = τ = 1 / (4 n)` for `n ≥ 1`:
1. `0 < τ ≤ 1 / 4`,
2. Excess constraint slack `x₀ - (g(0) - 1) = 1 / 2 + τ ≥ τ`,
3. Degree constraint slack `1 - d * τ ≥ 3 / 4 ≥ τ` for degree `d ≤ n`,
4. Odd-set constraint slack `(s - 1) / 2 - m_S * τ ≥ 3 / 4 ≥ τ` for odd size `3 ≤ s ≤ n`
   and subgraph edge count `m_S ≤ s (s - 1) / 2`. -/
theorem sdpCenter_slacks (n d s mS : ℝ)
    (hn : 1 ≤ n) (hd : d ≤ n) (hs_low : 3 ≤ s) (hs_up : s ≤ n)
    (hmS : mS ≤ s * (s - 1) / 2) :
    let τ := sdpCenterSlack n
    (0 < τ ∧ τ ≤ 1 / 4) ∧
      (τ - (sdpEdgeVal 0 - 1) = 1 / 2 + τ ∧ τ ≤ 1 / 2 + τ) ∧
      (3 / 4 ≤ 1 - d * τ ∧ τ ≤ 1 - d * τ) ∧
      (3 / 4 ≤ (s - 1) / 2 - mS * τ ∧ τ ≤ (s - 1) / 2 - mS * τ) := by
  dsimp only
  have hn_pos : 0 < n := by linarith
  have h4n_pos : 0 < 4 * n := by linarith
  have hτ_pos : 0 < sdpCenterSlack n := by
    unfold sdpCenterSlack
    exact div_pos one_pos h4n_pos
  have hτ_mul : n * sdpCenterSlack n = 1 / 4 := by
    unfold sdpCenterSlack
    field_simp [ne_of_gt hn_pos]
  have hτ_le : sdpCenterSlack n ≤ 1 / 4 := by
    nlinarith
  have hd_mul : d * sdpCenterSlack n ≤ 1 / 4 := by
    calc
      d * sdpCenterSlack n ≤ n * sdpCenterSlack n :=
        mul_le_mul_of_nonneg_right hd (le_of_lt hτ_pos)
      _ = 1 / 4 := hτ_mul
  have hs_mul : (s * (s - 1) / 2) * sdpCenterSlack n ≤ (s - 1) / 8 := by
    have hs_nonneg : 0 ≤ (s - 1) / 2 := by linarith
    calc
      (s * (s - 1) / 2) * sdpCenterSlack n = ((s - 1) / 2) * (s * sdpCenterSlack n) := by ring
      _ ≤ ((s - 1) / 2) * (n * sdpCenterSlack n) := by
        refine mul_le_mul_of_nonneg_left ?_ hs_nonneg
        exact mul_le_mul_of_nonneg_right hs_up (le_of_lt hτ_pos)
      _ = (s - 1) / 8 := by rw [hτ_mul]; ring
  have hmS_mul : mS * sdpCenterSlack n ≤ (s - 1) / 8 := by
    calc
      mS * sdpCenterSlack n ≤ (s * (s - 1) / 2) * sdpCenterSlack n :=
        mul_le_mul_of_nonneg_right hmS (le_of_lt hτ_pos)
      _ ≤ (s - 1) / 8 := hs_mul
  have hg0 : sdpEdgeVal 0 = 1 / 2 := by
    unfold sdpEdgeVal
    norm_num
  refine ⟨⟨hτ_pos, hτ_le⟩, ⟨by rw [hg0]; ring, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Exact linear and PSD feasibility restoration and `12 n m η` objective loss bound
for the rational repair map `(C', x') = (1 - λ)(C, x) + λ(C₀, x₀)` (`Equation R03.8`):
1. If an affine functional has value `gx ≥ -η` at the approximate point and `gx₀ ≥ τ`
   at the interior center, the repaired value is `≥ 0`.
2. If a quadratic form `v^T C v` has value `qx ≥ -η * nsq` (`0 ≤ η ≤ 1`, `0 < τ ≤ 1`, `0 ≤ nsq`)
   while `v^T I_n v = nsq`, the repaired quadratic form is `≥ 0`.
3. For `n ≥ 1`, `m ≥ 0`, `0 ≤ η ≤ 1`, and `τ = sdpCenterSlack n = 1 / (4 n)`,
   if the approximate objective satisfies `G ≤ (2 + η) m`, then
   `G - sdpRepairPoint η τ G ((1 / 2) * m) ≤ 12 * n * m * η`. -/
theorem sdpRepair_feasibility_and_objective_loss
    (η τ gx gx₀ qx nsq n m G : ℝ)
    (hη : 0 ≤ η) (hη_le : η ≤ 1) (hτ : 0 < τ) (hτ_le : τ ≤ 1)
    (hgx : -η ≤ gx) (hgx₀ : τ ≤ gx₀)
    (hnsq : 0 ≤ nsq) (hqx : -η * nsq ≤ qx)
    (hn : 1 ≤ n) (hm : 0 ≤ m) (hG : G ≤ (2 + η) * m) :
    0 ≤ sdpRepairPoint η τ gx gx₀ ∧
      0 ≤ sdpRepairPoint η τ qx nsq ∧
      G - sdpRepairPoint η (sdpCenterSlack n) G ((1 / 2) * m) ≤ 12 * n * m * η := by
  have hden : 0 < η + τ := by linarith
  have hlam_nonneg : 0 ≤ sdpRepairLambda η τ := div_nonneg hη (le_of_lt hden)
  have h1mlam_eq : 1 - sdpRepairLambda η τ = τ / (η + τ) := by
    unfold sdpRepairLambda
    field_simp [ne_of_gt hden]
    ring
  have h1mlam_nonneg : 0 ≤ 1 - sdpRepairLambda η τ := by
    rw [h1mlam_eq]
    exact div_nonneg (le_of_lt hτ) (le_of_lt hden)
  have hlin : 0 ≤ sdpRepairPoint η τ gx gx₀ := by
    unfold sdpRepairPoint
    have h1 : (1 - sdpRepairLambda η τ) * (-η) ≤ (1 - sdpRepairLambda η τ) * gx :=
      mul_le_mul_of_nonneg_left hgx h1mlam_nonneg
    have h2 : sdpRepairLambda η τ * τ ≤ sdpRepairLambda η τ * gx₀ :=
      mul_le_mul_of_nonneg_left hgx₀ hlam_nonneg
    have hzero : (1 - sdpRepairLambda η τ) * (-η) + sdpRepairLambda η τ * τ = 0 := by
      rw [h1mlam_eq]
      unfold sdpRepairLambda
      field_simp [ne_of_gt hden]
      ring
    linarith
  have hpsd : 0 ≤ sdpRepairPoint η τ qx nsq := by
    unfold sdpRepairPoint
    have h1 : (1 - sdpRepairLambda η τ) * (-η * nsq) ≤ (1 - sdpRepairLambda η τ) * qx :=
      mul_le_mul_of_nonneg_left hqx h1mlam_nonneg
    have h2 :
        (1 - sdpRepairLambda η τ) * (-η * nsq) + sdpRepairLambda η τ * nsq =
          (η * (1 - τ) / (η + τ)) * nsq := by
      rw [h1mlam_eq]
      unfold sdpRepairLambda
      field_simp [ne_of_gt hden]
      ring
    have hcoef_nonneg : 0 ≤ (η * (1 - τ) / (η + τ)) * nsq := by
      refine mul_nonneg ?_ hnsq
      refine div_nonneg (mul_nonneg hη (by linarith)) (le_of_lt hden)
    linarith
  have hloss : G - sdpRepairPoint η (sdpCenterSlack n) G ((1 / 2) * m) ≤ 12 * n * m * η := by
    set τn := sdpCenterSlack n
    have hn_pos : 0 < n := by linarith
    have hτn_pos : 0 < τn := div_pos one_pos (by linarith)
    have hden_n : 0 < η + τn := by linarith
    have hlam_bound : sdpRepairLambda η τn ≤ 4 * n * η := by
      unfold sdpRepairLambda
      have hτn_le : τn ≤ η + τn := by linarith
      have hdiv : η / (η + τn) ≤ η / τn :=
        div_le_div_of_nonneg_left hη hτn_pos hτn_le
      have heq : η / τn = 4 * n * η := by
        dsimp [τn]
        unfold sdpCenterSlack
        field_simp [ne_of_gt hn_pos]
      linarith
    have hlam_n_nonneg : 0 ≤ sdpRepairLambda η τn :=
      div_nonneg hη (le_of_lt hden_n)
    have hdiff_eq :
        G - sdpRepairPoint η τn G ((1 / 2) * m) =
          sdpRepairLambda η τn * (G - (1 / 2) * m) := by
      unfold sdpRepairPoint
      ring
    rw [hdiff_eq]
    have hGm : G - (1 / 2) * m ≤ 3 * m := by nlinarith
    have h3m_nonneg : 0 ≤ 3 * m := by linarith
    calc
      sdpRepairLambda η τn * (G - (1 / 2) * m) ≤ sdpRepairLambda η τn * (3 * m) :=
        mul_le_mul_of_nonneg_left hGm hlam_n_nonneg
      _ ≤ (4 * n * η) * (3 * m) :=
        mul_le_mul_of_nonneg_right hlam_bound h3m_nonneg
      _ = 12 * n * m * η := by ring
  exact ⟨hlin, hpsd, hloss⟩

/-! ## Section 5: Genuine `n`-Qubit Singlet/Hybrid Global States (`G68`, `G69`) and Multi-Edge Gaussian Bound (`G70`) -/

private theorem posSemidef_ofReal_smul' {I : Type*} [Fintype I] [DecidableEq I]
    {r : ℝ} (hr : 0 ≤ r) {M : Matrix I I ℂ} (hM : M.PosSemidef) :
    ((r : ℂ) • M).PosSemidef := by
  have h : ((r : ℂ) • M) = r • M := by
    ext i j
    simp [Complex.real_smul]
  rw [h]
  exact hM.smul hr

private theorem sum_prod_pi' {V α : Type*} [DecidableEq V] [Fintype V] [Fintype α]
    (f : V → α → ℂ) :
    (∑ x : V → α, ∏ w : V, f w (x w)) = ∏ w : V, ∑ a : α, f w a := by
  have hswap : (∏ w : V, ∑ a : α, f w a) =
      ∑ x ∈ Fintype.piFinset (fun _ : V => (Finset.univ : Finset α)),
        ∏ w : V, f w (x w) :=
    Finset.prod_univ_sum (fun _ : V => (Finset.univ : Finset α)) f
  rw [Fintype.piFinset_univ] at hswap
  exact hswap.symm

/-- Single-qubit maximally mixed density matrix `(1 / 2) I₂`. -/
def maximallyMixedOneQubit : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem maximallyMixedOneQubit_trace :
    Matrix.trace maximallyMixedOneQubit = 1 := by
  unfold maximallyMixedOneQubit
  simp [Matrix.trace, Matrix.diag]

theorem qmcEdgeTerm_left_marginal :
    PartialTrace qmcEdgeTerm = maximallyMixedOneQubit := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [PartialTrace, maximallyMixedOneQubit, qmcEdgeTerm, TensorGate,
      Matrix.kronecker_apply, pauliX, pauliY, pauliZ, Fin.sum_univ_two, Matrix.one_apply]

theorem qmcEdgeTerm_right_marginal :
    PartialTrace (fun p q : Fin 2 × Fin 2 => qmcEdgeTerm (Prod.swap p) (Prod.swap q)) =
      maximallyMixedOneQubit := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [PartialTrace, maximallyMixedOneQubit, qmcEdgeTerm, TensorGate,
      Matrix.kronecker_apply, pauliX, pauliY, pauliZ, Fin.sum_univ_two, Matrix.one_apply]

/-- `n`-qubit maximally mixed product state `(I₂ / 2)^{⊗ V}`. -/
def maximallyMixedProductState {V : Type*} [DecidableEq V] [Fintype V] :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  fun x y => ∏ w : V, maximallyMixedOneQubit (x w) (y w)

theorem maximallyMixedProductState_eq_smul_one {V : Type*} [DecidableEq V] [Fintype V] :
    (maximallyMixedProductState : Matrix (V → Fin 2) (V → Fin 2) ℂ) =
      (((1 / 2 : ℝ) ^ Fintype.card V : ℝ) : ℂ) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) := by
  ext x y
  unfold maximallyMixedProductState maximallyMixedOneQubit
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hne : ∃ w : V, x w ≠ y w := Function.ne_iff.mp hxy
    rcases hne with ⟨w, hw⟩
    rw [Matrix.smul_apply, Matrix.one_apply, if_neg hxy, smul_zero]
    refine Finset.prod_eq_zero (Finset.mem_univ w) ?_
    simp [hw]

theorem maximallyMixedProductState_posSemidef {V : Type*} [DecidableEq V] [Fintype V] :
    (maximallyMixedProductState : Matrix (V → Fin 2) (V → Fin 2) ℂ).PosSemidef := by
  rw [maximallyMixedProductState_eq_smul_one]
  exact posSemidef_ofReal_smul' (pow_nonneg (by norm_num) _) Matrix.PosSemidef.one

theorem maximallyMixedProductState_trace_one {V : Type*} [DecidableEq V] [Fintype V] :
    Matrix.trace (maximallyMixedProductState : Matrix (V → Fin 2) (V → Fin 2) ℂ) = 1 := by
  unfold Matrix.trace Matrix.diag maximallyMixedProductState
  rw [sum_prod_pi' (fun _ b => maximallyMixedOneQubit b b)]
  refine Finset.prod_eq_one fun _ _ => ?_
  exact maximallyMixedOneQubit_trace

theorem maximallyMixedProductState_hasVertexFactor {V : Type*} [DecidableEq V] [Fintype V]
    (w : V) :
    HasVertexFactor w maximallyMixedOneQubit
      (maximallyMixedProductState : Matrix (V → Fin 2) (V → Fin 2) ℂ) := by
  intro x y
  unfold maximallyMixedProductState traceOutOneQubit
  have hLHS :
      (∏ v : V, maximallyMixedOneQubit (x v) (y v)) =
        maximallyMixedOneQubit (x w) (y w) *
          ∏ v ∈ Finset.univ.erase w, maximallyMixedOneQubit (x v) (y v) :=
    (Finset.mul_prod_erase Finset.univ
      (fun v => maximallyMixedOneQubit (x v) (y v)) (Finset.mem_univ w)).symm
  have hinner (s : Fin 2) :
      (∏ v : V, maximallyMixedOneQubit (setOneQubit w x s v) (setOneQubit w y s v)) =
        maximallyMixedOneQubit s s *
          ∏ v ∈ Finset.univ.erase w, maximallyMixedOneQubit (x v) (y v) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w),
      setOneQubit_same, setOneQubit_same]
    congr 1
    refine Finset.prod_congr rfl fun v hv => ?_
    have hvw : v ≠ w := (Finset.mem_erase.mp hv).1
    rw [setOneQubit_of_ne w v hvw, setOneQubit_of_ne w v hvw]
  simp_rw [hinner, ← Finset.sum_mul]
  have htr : (∑ s : Fin 2, maximallyMixedOneQubit s s) = 1 :=
    maximallyMixedOneQubit_trace
  rw [hLHS, htr, one_mul]

/-- Genuine `n`-qubit singlet matching density matrix constructed from a candidate
matching `M : List (V × V)` by placing each matched pair `(a, b) ∈ M` in the
two-qubit singlet projector `qmcEdgeTerm = outerProduct canonicalSinglet` and each
unmatched vertex in `maximallyMixedOneQubit = I₂ / 2`. -/
def globalSingletDensity {V : Type*} [DecidableEq V] [Fintype V] :
    List (V × V) → Matrix (V → Fin 2) (V → Fin 2) ℂ
  | [] => maximallyMixedProductState
  | (a, b) :: M => replaceTwoQubit a b qmcEdgeTerm (globalSingletDensity M)

/-- For any list of pairs `M`, `globalSingletDensity M` is positive semidefinite. -/
theorem globalSingletDensity_posSemidef {V : Type*} [DecidableEq V] [Fintype V]
    (M : List (V × V)) :
    (globalSingletDensity M).PosSemidef := by
  induction M with
  | nil => exact maximallyMixedProductState_posSemidef
  | cons e M ih =>
    rcases e with ⟨a, b⟩
    unfold globalSingletDensity
    rw [qmcEdgeTerm_eq_outerProduct_singlet]
    exact replaceTwoQubit_outerProduct_posSemidef a b canonicalSinglet ih

/-- For any valid matching `M`, `globalSingletDensity M` has unit trace. -/
theorem globalSingletDensity_trace_one {V : Type*} [DecidableEq V] [Fintype V]
    (M : List (V × V)) (hM : IsValidMatching M) :
    Matrix.trace (globalSingletDensity M) = 1 := by
  induction M with
  | nil => exact maximallyMixedProductState_trace_one
  | cons e M ih =>
    rcases e with ⟨a, b⟩
    rcases isValidMatching_cons_iff.mp hM with ⟨hab, _, _, hM'⟩
    unfold globalSingletDensity
    rw [replaceTwoQubit_trace a b hab, qmcEdgeTerm_density.2, ih hM', mul_one]

theorem globalSingletDensity_hasVertexFactor {V : Type*} [DecidableEq V] [Fintype V]
    (M : List (V × V)) (w : V) (hw : w ∉ matchingVertices M) :
    HasVertexFactor w maximallyMixedOneQubit (globalSingletDensity M) := by
  induction M with
  | nil => exact maximallyMixedProductState_hasVertexFactor w
  | cons e M ih =>
    rcases e with ⟨a, b⟩
    unfold matchingVertices at hw
    simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      List.mem_cons, not_or] at hw
    rcases hw with ⟨hwa, hwb, hwM⟩
    unfold globalSingletDensity
    exact (ih hwM).of_replaceTwoQubit hwa hwb _

/-- Every matched edge `(u, v) ∈ M` of a valid matching `M` has two-qubit reduced
state `qmcEdgeTerm` under `globalSingletDensity M`. -/
theorem twoQubitReducedState_globalSingletDensity_of_mem {V : Type*} [DecidableEq V] [Fintype V]
    (M : List (V × V)) (hM : IsValidMatching M)
    (u v : V) (hmem : (u, v) ∈ M) :
    twoQubitReducedState u v (globalSingletDensity M) = qmcEdgeTerm := by
  induction M with
  | nil => cases hmem
  | cons e M ih =>
    rcases e with ⟨a, b⟩
    rcases isValidMatching_cons_iff.mp hM with ⟨hab, haM, hbM, hM'⟩
    rcases List.mem_cons.mp hmem with heq | hmem'
    · cases heq
      unfold globalSingletDensity
      rw [twoQubitReducedState_replaceTwoQubit_same u v hab,
        globalSingletDensity_trace_one M hM', one_smul]
    · have huvM := mem_matchingVertices_of_mem hmem'
      have hbu : b ≠ u := fun h => hbM (h ▸ huvM.1)
      have hbv : b ≠ v := fun h => hbM (h ▸ huvM.2)
      have htr := traceOutOneQubit_replaceTwoQubit_right a b hab
        qmcEdgeTerm maximallyMixedOneQubit qmcEdgeTerm_left_marginal
        (globalSingletDensity M) (globalSingletDensity_hasVertexFactor M a haM)
      unfold globalSingletDensity
      rw [twoQubitReducedState_eq_of_traceOutOneQubit_eq u v b hbu hbv _ _ htr]
      exact ih hM' hmem'

/-- Every unmatched pair `u ≠ v` with `(u, v) ∉ M` and `(v, u) ∉ M` under a valid
matching `M` has two-qubit reduced state
`TensorGate maximallyMixedOneQubit maximallyMixedOneQubit`. -/
theorem twoQubitReducedState_globalSingletDensity_of_not_mem {V : Type*} [DecidableEq V] [Fintype V]
    (M : List (V × V)) (hM : IsValidMatching M)
    (u v : V) (huv : u ≠ v) (hnot1 : (u, v) ∉ M) (hnot2 : (v, u) ∉ M) :
    twoQubitReducedState u v (globalSingletDensity M) =
      TensorGate maximallyMixedOneQubit maximallyMixedOneQubit := by
  induction M with
  | nil =>
    unfold globalSingletDensity
    rw [twoQubitReducedState_of_hasVertexFactor u v huv
      maximallyMixedOneQubit maximallyMixedOneQubit
      maximallyMixedProductState
      (maximallyMixedProductState_hasVertexFactor u)
      (maximallyMixedProductState_hasVertexFactor v),
      maximallyMixedProductState_trace_one, one_smul]
  | cons e M ih =>
    rcases e with ⟨a, b⟩
    rcases isValidMatching_cons_iff.mp hM with ⟨hab, haM, hbM, hM'⟩
    simp only [List.mem_cons, not_or] at hnot1 hnot2
    rcases hnot1 with ⟨hne1, hnot1M⟩
    rcases hnot2 with ⟨hne2, hnot2M⟩
    by_cases hb_disj : b ≠ u ∧ b ≠ v
    · have htr := traceOutOneQubit_replaceTwoQubit_right a b hab
        qmcEdgeTerm maximallyMixedOneQubit qmcEdgeTerm_left_marginal
        (globalSingletDensity M) (globalSingletDensity_hasVertexFactor M a haM)
      unfold globalSingletDensity
      rw [twoQubitReducedState_eq_of_traceOutOneQubit_eq u v b hb_disj.1 hb_disj.2 _ _ htr]
      exact ih hM' hnot1M hnot2M
    · have ha_disj : a ≠ u ∧ a ≠ v := by
        refine ⟨?_, ?_⟩
        · intro hau
          apply hb_disj
          refine ⟨fun hbu => hab (hau.trans hbu.symm), fun hbv => hne1 ?_⟩
          exact Prod.ext hau.symm hbv.symm
        · intro hav
          apply hb_disj
          refine ⟨fun hbu => hne2 (Prod.ext hav.symm hbu.symm), fun hbv => hab (hav.trans hbv.symm)⟩
      have htr := traceOutOneQubit_replaceTwoQubit_left a b hab
        qmcEdgeTerm maximallyMixedOneQubit qmcEdgeTerm_right_marginal
        (globalSingletDensity M) (globalSingletDensity_hasVertexFactor M b hbM)
      unfold globalSingletDensity
      rw [twoQubitReducedState_eq_of_traceOutOneQubit_eq u v a ha_disj.1 ha_disj.2 _ _ htr]
      exact ih hM' hnot1M hnot2M

/-- Exact whole-graph Quantum Max-Cut energy of the physical `n`-qubit singlet
matching state `globalSingletDensity M` (`G68`): every edge contributes `1 / 4`
and every matched edge `(src e, dst e) ∈ M` contributes an additional `3 / 4`. -/
theorem globalGraphHamiltonian_singlet_energy_decomposition {V E : Type*}
    [DecidableEq V] [Fintype V] [Fintype E]
    (w : E → ℝ) (src dst : E → V) (hne : ∀ e : E, src e ≠ dst e)
    (M : List (V × V)) (hM : IsValidMatching M)
    (horient : ∀ e : E, (dst e, src e) ∉ M) :
    (Matrix.trace (globalGraphHamiltonian w src dst * globalSingletDensity M)).re =
      ∑ e : E, w e * (1 / 4 + if (src e, dst e) ∈ M then 3 / 4 else 0) := by
  have hmatch_energy : (Matrix.trace (qmcEdgeTerm * qmcEdgeTerm)).re = 1 := by
    have h := singlet_matched_edge_energy
    rwa [← qmcEdgeTerm_eq_outerProduct_singlet] at h
  have hunmatch_energy :
      (Matrix.trace (qmcEdgeTerm *
        TensorGate maximallyMixedOneQubit maximallyMixedOneQubit)).re = 1 / 4 :=
    singlet_unmatched_edge_energy
  rw [globalGraphHamiltonian_energy_eq_sum_reduced w src dst hne]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hmem : (src e, dst e) ∈ M
  · rw [if_pos hmem,
      twoQubitReducedState_globalSingletDensity_of_mem M hM (src e) (dst e) hmem,
      hmatch_energy]
    ring
  · rw [if_neg hmem,
      twoQubitReducedState_globalSingletDensity_of_not_mem M hM (src e) (dst e)
        (hne e) hmem (horient e),
      hunmatch_energy]
    ring

/-- Genuine `n`-qubit hybrid density matrix mixing `globalUPMDensity vBloch M_upm`
with weight `22 / 25` and `globalSingletDensity M_sing` with weight `3 / 25`. -/
def globalHybridDensity {V : Type*} [DecidableEq V] [Fintype V]
    (vBloch : V → Fin 3 → ℝ) (M_upm M_sing : List (V × V)) :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ((22 / 25 : ℝ) : ℂ) • globalUPMDensity vBloch M_upm +
    ((3 / 25 : ℝ) : ℂ) • globalSingletDensity M_sing

/-- Physical density-matrix certification (`PosSemidef` and `trace = 1`) for the
`n`-qubit hybrid state `globalHybridDensity vBloch M_upm M_sing` (`G69`). -/
theorem globalHybridDensity_posSemidef_and_trace_one {V : Type*} [DecidableEq V] [Fintype V]
    (vBloch : V → Fin 3 → ℝ) (hv : ∀ w : V, ∑ k : Fin 3, (vBloch w k) ^ 2 = 1)
    (M_upm M_sing : List (V × V))
    (hM_upm : IsValidMatching M_upm) (hM_sing : IsValidMatching M_sing) :
    (globalHybridDensity vBloch M_upm M_sing).PosSemidef ∧
      Matrix.trace (globalHybridDensity vBloch M_upm M_sing) = 1 := by
  unfold globalHybridDensity
  refine ⟨?_, ?_⟩
  · exact (posSemidef_ofReal_smul' (by norm_num)
      (globalUPMDensity_posSemidef vBloch hv M_upm)).add
      (posSemidef_ofReal_smul' (by norm_num)
        (globalSingletDensity_posSemidef M_sing))
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      globalUPMDensity_trace_one vBloch hv M_upm hM_upm,
      globalSingletDensity_trace_one M_sing hM_sing]
    norm_num

/-- Sample-wise fractional-matching domination on the genuine `2^|V| × 2^|V|`
graph Hamiltonian (`G69`): if `M_upm` maximizes the UPM positive-gain sum and
`M_sing` maximizes the singlet weight sum over a finite family of matchings
`cand : I → List (V × V)`, then for any convex combination `p : I → ℝ`
(`∀ j, 0 ≤ p j`, `∑ j, p j = 1`), the true `n`-qubit energy of
`globalHybridDensity vBloch M_upm M_sing` dominates the fractional-matching
hybrid energy sum with `x e = ∑ j, p j * (if (src e, dst e) ∈ cand j then 1 else 0)`. -/
theorem globalGraphHamiltonian_hybrid_dominates_convex {V E I : Type*}
    [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
    (w : E → ℝ) (src dst : E → V) (hne : ∀ e : E, src e ≠ dst e)
    (vBloch : V → Fin 3 → ℝ) (hv : ∀ v : V, ∑ k : Fin 3, (vBloch v k) ^ 2 = 1)
    (cand : I → List (V × V))
    (p : I → ℝ) (hp_nonneg : ∀ j : I, 0 ≤ p j) (hp_sum : ∑ j : I, p j = 1)
    (M_upm M_sing : List (V × V))
    (hM_upm : IsValidMatching M_upm) (hM_sing : IsValidMatching M_sing)
    (horient_upm : ∀ e : E, (dst e, src e) ∉ M_upm)
    (horient_sing : ∀ e : E, (dst e, src e) ∉ M_sing)
    (hselect_upm : ∀ j : I,
      (∑ e : E, w e * ((if (src e, dst e) ∈ cand j then 1 else 0) *
        cardPositiveGain (blochInner (vBloch (src e)) (vBloch (dst e))))) ≤
      ∑ e : E, w e * ((if (src e, dst e) ∈ M_upm then 1 else 0) *
        cardPositiveGain (blochInner (vBloch (src e)) (vBloch (dst e)))))
    (hselect_sing : ∀ j : I,
      (∑ e : E, w e * ((if (src e, dst e) ∈ cand j then 1 else 0) * (3 / 4))) ≤
      ∑ e : E, w e * ((if (src e, dst e) ∈ M_sing then 1 else 0) * (3 / 4))) :
    let x : E → ℝ := fun e =>
      ∑ j : I, p j * (if (src e, dst e) ∈ cand j then 1 else 0)
    (∑ e : E, w e *
      ((22 / 25) * (cardBaselineEnergy (blochInner (vBloch (src e)) (vBloch (dst e))) +
          x e * cardPositiveGain (blochInner (vBloch (src e)) (vBloch (dst e)))) +
        (3 / 25) * (1 / 4 + (3 / 4) * x e))) ≤
      (Matrix.trace (globalGraphHamiltonian w src dst *
        globalHybridDensity vBloch M_upm M_sing)).re := by
  dsimp only
  unfold globalHybridDensity
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Complex.add_re, smul_eq_mul, smul_eq_mul, Complex.mul_re, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [globalGraphHamiltonian_upm_energy_decomposition w src dst hne vBloch hv M_upm hM_upm horient_upm,
    globalGraphHamiltonian_singlet_energy_decomposition w src dst hne M_sing hM_sing horient_sing]
  have hupm_conv :
      (∑ e : E, w e *
        ((∑ j : I, p j * (if (src e, dst e) ∈ cand j then 1 else 0)) *
          cardPositiveGain (blochInner (vBloch (src e)) (vBloch (dst e))))) ≤
      ∑ e : E, w e * ((if (src e, dst e) ∈ M_upm then 1 else 0) *
        cardPositiveGain (blochInner (vBloch (src e)) (vBloch (dst e)))) := by
    have hswap :
        (∑ e : E, w e *
          ((∑ j : I, p j * (if (src e, dst e) ∈ cand j then 1 else 0)) *
            cardPositiveGain (blochInner (vBloch (src e)) (vBloch (dst e))))) =
        ∑ j : I, p j *
          ∑ e : E, w e * ((if (src e, dst e) ∈ cand j then 1 else 0) *
            cardPositiveGain (blochInner (vBloch (src e)) (vBloch (dst e)))) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [hswap]
    calc
      (∑ j : I, p j * ∑ e : E, w e * ((if (src e, dst e) ∈ cand j then 1 else 0) *
          cardPositiveGain (blochInner (vBloch (src e)) (vBloch (dst e))))) ≤
          ∑ j : I, p j * ∑ e : E, w e * ((if (src e, dst e) ∈ M_upm then 1 else 0) *
            cardPositiveGain (blochInner (vBloch (src e)) (vBloch (dst e)))) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hselect_upm j) (hp_nonneg j)
      _ = (∑ j : I, p j) * ∑ e : E, w e * ((if (src e, dst e) ∈ M_upm then 1 else 0) *
            cardPositiveGain (blochInner (vBloch (src e)) (vBloch (dst e)))) :=
        (Finset.sum_mul _ _ _).symm
      _ = ∑ e : E, w e * ((if (src e, dst e) ∈ M_upm then 1 else 0) *
            cardPositiveGain (blochInner (vBloch (src e)) (vBloch (dst e)))) := by
        rw [hp_sum, one_mul]
  have hsing_conv :
      (∑ e : E, w e *
        ((∑ j : I, p j * (if (src e, dst e) ∈ cand j then 1 else 0)) * (3 / 4))) ≤
      ∑ e : E, w e * ((if (src e, dst e) ∈ M_sing then 1 else 0) * (3 / 4)) := by
    have hswap :
        (∑ e : E, w e *
          ((∑ j : I, p j * (if (src e, dst e) ∈ cand j then 1 else 0)) * (3 / 4))) =
        ∑ j : I, p j *
          ∑ e : E, w e * ((if (src e, dst e) ∈ cand j then 1 else 0) * (3 / 4)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [hswap]
    calc
      (∑ j : I, p j * ∑ e : E, w e * ((if (src e, dst e) ∈ cand j then 1 else 0) * (3 / 4))) ≤
          ∑ j : I, p j * ∑ e : E, w e * ((if (src e, dst e) ∈ M_sing then 1 else 0) * (3 / 4)) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hselect_sing j) (hp_nonneg j)
      _ = (∑ j : I, p j) * ∑ e : E, w e * ((if (src e, dst e) ∈ M_sing then 1 else 0) * (3 / 4)) :=
        (Finset.sum_mul _ _ _).symm
      _ = ∑ e : E, w e * ((if (src e, dst e) ∈ M_sing then 1 else 0) * (3 / 4)) := by
        rw [hp_sum, one_mul]
  have hsing_split :
      (∑ e : E, w e * (1 / 4 + if (src e, dst e) ∈ M_sing then 3 / 4 else 0)) =
        (∑ e : E, w e * (1 / 4)) +
          ∑ e : E, w e * ((if (src e, dst e) ∈ M_sing then 1 else 0) * (3 / 4)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  have hLHS_split :
      (∑ e : E, w e *
        ((22 / 25) * (cardBaselineEnergy (blochInner (vBloch (src e)) (vBloch (dst e))) +
            (∑ j : I, p j * (if (src e, dst e) ∈ cand j then 1 else 0)) *
              cardPositiveGain (blochInner (vBloch (src e)) (vBloch (dst e)))) +
          (3 / 25) * (1 / 4 + (3 / 4) *
            (∑ j : I, p j * (if (src e, dst e) ∈ cand j then 1 else 0))))) =
      (22 / 25) *
        ((∑ e : E, w e * cardBaselineEnergy (blochInner (vBloch (src e)) (vBloch (dst e)))) +
          ∑ e : E, w e *
            ((∑ j : I, p j * (if (src e, dst e) ∈ cand j then 1 else 0)) *
              cardPositiveGain (blochInner (vBloch (src e)) (vBloch (dst e))))) +
      (3 / 25) *
        ((∑ e : E, w e * (1 / 4)) +
          ∑ e : E, w e *
            ((∑ j : I, p j * (if (src e, dst e) ∈ cand j then 1 else 0)) * (3 / 4))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => by ring
  rw [hLHS_split, hsing_split]
  linarith

/-- Expected hybrid single-edge energy under the Gaussian pair measure `correlatedLaw s`
with canonical excess weight `sdpEdgeExcess s = max((1 - 3 s)/2 - 1, 0)`. -/
def expectedHybridEdgeEnergy (s : ℝ) : ℝ :=
  (22 / 25 : ℝ) *
    ((∫ p, cardBaselineEnergy (directionInner p) ∂correlatedLaw s) +
      sdpEdgeExcess s *
        (∫ p, cardPositiveGain (directionInner p) ∂correlatedLaw s)) +
    (1 - 22 / 25 : ℝ) * ((1 + 3 * sdpEdgeExcess s) / 4)

/-- Unified single-edge `correlatedLaw s` expectation bound over the entire
physical SDP correlation interval `-1 ≤ s ≤ 1 / 3` (`G70`):
`idealRatio * cardEdgeVal s ≤ expectedHybridEdgeEnergy s`. -/
theorem expectedHybridEdgeEnergy_bound (s : ℝ)
    (hs_low : -1 ≤ s) (hs_up : s ≤ 1 / 3) :
    idealRatio * cardEdgeVal s ≤ expectedHybridEdgeEnergy s := by
  by_cases hs0 : s < 0
  · set r := -s
    have hr0 : 0 ≤ r := by dsimp [r]; linarith
    have hr1 : r ≤ 1 := by dsimp [r]; linarith
    have hs_eq : s = -r := by dsimp [r]; ring
    have hex_eq : sdpEdgeExcess s = positiveExcess r := by
      unfold sdpEdgeExcess sdpEdgeVal positiveExcess
      rw [hs_eq]
      congr 1
      ring
    have hval_eq : cardEdgeVal s = (1 + 3 * r) / 4 := by
      unfold cardEdgeVal
      rw [hs_eq]
      ring
    unfold expectedHybridEdgeEnergy
    rw [hval_eq, hex_eq, hs_eq]
    exact hybrid_negativeCorrelation_edge_energy_bound r hr0 hr1
  · have hs0' : 0 ≤ s := le_of_not_gt hs0
    have hex0 : sdpEdgeExcess s = 0 := by
      unfold sdpEdgeExcess sdpEdgeVal
      exact max_eq_right (by linarith)
    unfold expectedHybridEdgeEnergy cardEdgeVal
    rw [hex0, zero_mul, add_zero, mul_zero, add_zero]
    exact hybrid_nonnegativeCorrelation_edge_energy_bound s hs0' hs_up

/-- Whole-graph multi-edge Gaussian expectation bound (`G70`):
1. For any weighted graph `(E, w)` (`∀ e, 0 ≤ w e`) and any SDP correlation
   assignment `s : E → ℝ` satisfying `-1 ≤ s e ≤ 1 / 3`,
   `idealRatio * (∑ e : E, w e * cardEdgeVal (s e)) ≤ ∑ e : E, w e * expectedHybridEdgeEnergy (s e)`.
2. For any physical `n`-qubit density matrix `ρ` (`ρ.PosSemidef` and `Matrix.trace ρ = 1`)
   on a simple graph `(V, E, w, src, dst)` (`∀ e, 0 ≤ w e`, `∀ e, src e ≠ dst e`),
   the induced Pauli correlations `s e = statePauliGram ρ (src e) (dst e)` automatically
   satisfy the box bounds and preserve the exact quantum energy, certifying
   `idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ)).re ≤ ∑ e : E, w e * expectedHybridEdgeEnergy (statePauliGram ρ (src e) (dst e))`. -/
theorem multiEdge_correlatedLaw_hybrid_expectation_bound {V E : Type*}
    [DecidableEq V] [Fintype V] [Fintype E]
    (w : E → ℝ) (hw : ∀ e : E, 0 ≤ w e)
    (s : E → ℝ) (hs : ∀ e : E, -1 ≤ s e ∧ s e ≤ 1 / 3)
    (src dst : E → V) (hne : ∀ e : E, src e ≠ dst e)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hρ_tr : Matrix.trace ρ = 1) :
    idealRatio * (∑ e : E, w e * cardEdgeVal (s e)) ≤
        (∑ e : E, w e * expectedHybridEdgeEnergy (s e)) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ)).re ≤
        ∑ e : E, w e * expectedHybridEdgeEnergy (statePauliGram ρ (src e) (dst e)) := by
  have hgen :
      ∀ s' : E → ℝ, (∀ e : E, -1 ≤ s' e ∧ s' e ≤ 1 / 3) →
        idealRatio * (∑ e : E, w e * cardEdgeVal (s' e)) ≤
          ∑ e : E, w e * expectedHybridEdgeEnergy (s' e) := by
    intro s' hs'
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    have hbe := expectedHybridEdgeEnergy_bound (s' e) (hs' e).1 (hs' e).2
    have hmul := mul_le_mul_of_nonneg_left hbe (hw e)
    linarith
  have h1 := hgen s hs
  have hs_ρ : ∀ e : E,
      -1 ≤ statePauliGram ρ (src e) (dst e) ∧
        statePauliGram ρ (src e) (dst e) ≤ 1 / 3 :=
    fun e => (statePauliGram_box_bounds hρ hρ_tr (src e) (dst e) (hne e)).1
  have h2 := hgen (fun e => statePauliGram ρ (src e) (dst e)) hs_ρ
  have htr_eq :
      (Matrix.trace (globalGraphHamiltonian w src dst * ρ)).re =
        ∑ e : E, w e * cardEdgeVal (statePauliGram ρ (src e) (dst e)) := by
    unfold globalGraphHamiltonian
    rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← statePauliGram_edge_energy hρ_tr (src e) (dst e) (hne e)]
  rw [← htr_eq] at h2
  exact ⟨h1, h2⟩

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchingAugmentedSDP
