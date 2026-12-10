import QuantumAlgorithmResearch.QuantumMaxCutConstructive.TriangleSpectralBound
import Qatlib.Concepts.QueryComplexity.Amplification.PiTensorState
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.QueryComplexity.Amplification

/-!
# Genuine `n`-Qubit Global UPM State, Two-Qubit Partial Trace, and Physical Graph Consumers

This module closes the architectural gap between edge-indexed marginal proxies and
genuine `n`-qubit density matrices on `V → Fin 2` noted in the research draft:

1. **Two-qubit partial trace (`twoQubitReducedState`) on `V → Fin 2`**:
   - Defined directly on `Matrix (V → Fin 2) (V → Fin 2) ℂ` for any finite vertex
     type `V`.
   - Exact trace-adjointness to `embedTwoQubit u v A` for all `u ≠ v`:
     `Matrix.trace (embedTwoQubit u v A * ρ) = Matrix.trace (A * twoQubitReducedState u v ρ)`.
2. **Genuine `n`-qubit global UPM density matrix (`globalUPMDensity vBloch M`)**:
   - Constructed from a common vertex Bloch assignment `vBloch : V → Fin 3 → ℝ`
     and a candidate matching `M : List (V × V)` by starting from the `n`-qubit
     product state `baseProductState vBloch` and applying two-qubit state
     replacement `replaceTwoQubit a b (filteredPairDensity (vBloch a) (vBloch b))`
     along `M`.
   - Proved positive semidefinite (`(globalUPMDensity vBloch M).PosSemidef`) via
     explicit Kraus operators `replaceKraus` and the local pure-state coin
     decomposition of `uniformBlochMarginal`, with unit trace
     (`Matrix.trace (globalUPMDensity vBloch M) = 1`).
3. **Exact two-qubit partial traces on matched and unmatched edges**:
   - Under the physical vertex-disjointness predicate
     `IsValidMatching M := (matchingVertices M).Nodup`:
     * For every matched edge `(u, v) ∈ M`,
       `twoQubitReducedState u v (globalUPMDensity vBloch M) = filteredPairDensity (vBloch u) (vBloch v)`.
     * For every unmatched pair `u ≠ v` with `(u, v) ∉ M` and `(v, u) ∉ M`,
       `twoQubitReducedState u v (globalUPMDensity vBloch M) = TensorGate (uniformBlochMarginal (vBloch u)) (uniformBlochMarginal (vBloch v))`
       (consuming `filteredPairDensity_left_marginal` and `filteredPairDensity_right_marginal`
       when an endpoint of the unmatched edge belongs to a matched pair in `M`).
4. **Whole-graph `n`-qubit Hamiltonian trace theorem and physical consumers**:
   - Connects `Matrix.trace (globalGraphHamiltonian w src dst * globalUPMDensity vBloch M)`
     to the vertex-consistent whole-graph baseline + positive-gain energy formula.
   - Provides vertex-consistent multi-qubit consumers on `K₃` (`V = Fin 3`),
     `P₄` (`V = Fin 4`), and `K₁,₃` (`V = Fin 4`).
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PhysicalGlobalState

open scoped BigOperators Matrix ComplexOrder
open Matrix Qatlib
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.WholeGraphMatchingEnergy
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.TriangleSpectralBound

noncomputable section

/-! ## Single- and two-qubit coordinate updates on `V → Fin 2` -/

/-- Set coordinate `w` of an `n`-qubit basis configuration `x : V → Fin 2` to `s`. -/
def setOneQubit {V : Type*} [DecidableEq V]
    (w : V) (x : V → Fin 2) (s : Fin 2) : V → Fin 2 :=
  Function.update x w s

/-- Set coordinates `(u, v)` of an `n`-qubit basis configuration `x : V → Fin 2`
to `p = (p.1, p.2)`. -/
def setTwoQubits {V : Type*} [DecidableEq V]
    (u v : V) (x : V → Fin 2) (p : Fin 2 × Fin 2) : V → Fin 2 :=
  Function.update (Function.update x u p.1) v p.2

@[simp]
theorem setOneQubit_same {V : Type*} [DecidableEq V]
    (w : V) (x : V → Fin 2) (s : Fin 2) :
    setOneQubit w x s w = s := by
  simp [setOneQubit]

@[simp]
theorem setOneQubit_of_ne {V : Type*} [DecidableEq V]
    (w w' : V) (h : w' ≠ w) (x : V → Fin 2) (s : Fin 2) :
    setOneQubit w x s w' = x w' := by
  simp [setOneQubit, h]

@[simp]
theorem setOneQubit_idem {V : Type*} [DecidableEq V]
    (w : V) (x : V → Fin 2) (s t : Fin 2) :
    setOneQubit w (setOneQubit w x s) t = setOneQubit w x t := by
  simp [setOneQubit]

theorem setOneQubit_comm {V : Type*} [DecidableEq V]
    (u v : V) (huv : u ≠ v) (x : V → Fin 2) (s t : Fin 2) :
    setOneQubit v (setOneQubit u x s) t = setOneQubit u (setOneQubit v x t) s := by
  unfold setOneQubit
  exact Function.update_comm huv s t x

@[simp]
theorem setOneQubit_eq_self {V : Type*} [DecidableEq V]
    (w : V) (x : V → Fin 2) :
    setOneQubit w x (x w) = x := by
  simp [setOneQubit]

theorem setTwoQubits_eq_setOneQubit {V : Type*} [DecidableEq V]
    (u v : V) (x : V → Fin 2) (p : Fin 2 × Fin 2) :
    setTwoQubits u v x p = setOneQubit v (setOneQubit u x p.1) p.2 := rfl

@[simp]
theorem setTwoQubits_fst {V : Type*} [DecidableEq V]
    (u v : V) (huv : u ≠ v) (x : V → Fin 2) (p : Fin 2 × Fin 2) :
    setTwoQubits u v x p u = p.1 := by
  simp [setTwoQubits, huv]

@[simp]
theorem setTwoQubits_snd {V : Type*} [DecidableEq V]
    (u v : V) (x : V → Fin 2) (p : Fin 2 × Fin 2) :
    setTwoQubits u v x p v = p.2 := by
  simp [setTwoQubits]

@[simp]
theorem setTwoQubits_of_ne {V : Type*} [DecidableEq V]
    (u v w : V) (hwu : w ≠ u) (hwv : w ≠ v) (x : V → Fin 2) (p : Fin 2 × Fin 2) :
    setTwoQubits u v x p w = x w := by
  simp [setTwoQubits, hwu, hwv]

@[simp]
theorem setTwoQubits_idem {V : Type*} [DecidableEq V]
    (u v : V) (x : V → Fin 2) (p q : Fin 2 × Fin 2) :
    setTwoQubits u v (setTwoQubits u v x p) q = setTwoQubits u v x q := by
  funext w
  by_cases hwv : w = v
  · subst hwv; simp [setTwoQubits]
  · by_cases hwu : w = u
    · subst hwu; simp [setTwoQubits, hwv]
    · simp [setTwoQubits, hwu, hwv]

@[simp]
theorem setTwoQubits_setOneQubit_right {V : Type*} [DecidableEq V]
    (u v : V) (x : V → Fin 2) (s : Fin 2) (p : Fin 2 × Fin 2) :
    setTwoQubits u v (setOneQubit v x s) p = setTwoQubits u v x p := by
  funext w
  by_cases hwv : w = v
  · subst hwv; simp [setTwoQubits, setOneQubit]
  · by_cases hwu : w = u
    · subst hwu; simp [setTwoQubits, setOneQubit, hwv]
    · simp [setTwoQubits, setOneQubit, hwu, hwv]

@[simp]
theorem setTwoQubits_setOneQubit_left {V : Type*} [DecidableEq V]
    (u v : V) (x : V → Fin 2) (s : Fin 2) (p : Fin 2 × Fin 2) :
    setTwoQubits u v (setOneQubit u x s) p = setTwoQubits u v x p := by
  simp [setTwoQubits, setOneQubit]

theorem setTwoQubits_setOneQubit_comm {V : Type*} [DecidableEq V]
    (u v w : V) (hwu : w ≠ u) (hwv : w ≠ v)
    (x : V → Fin 2) (s : Fin 2) (p : Fin 2 × Fin 2) :
    setTwoQubits u v (setOneQubit w x s) p =
      setOneQubit w (setTwoQubits u v x p) s := by
  funext z
  by_cases hzw : z = w
  · subst hzw
    simp [setTwoQubits, setOneQubit, hwu, hwv]
  · by_cases hzv : z = v
    · subst hzv
      simp [setTwoQubits, setOneQubit, hzw]
    · by_cases hzu : z = u
      · subst hzu
        simp [setTwoQubits, setOneQubit, hzw, hzv]
      · simp [setTwoQubits, setOneQubit, hzw, hzv, hzu]

/-- Single-qubit bit-flip involution at vertex `w`. -/
def flipQubit {V : Type*} [DecidableEq V] (w : V) : Equiv.Perm (V → Fin 2) where
  toFun x := Function.update x w (x w + 1)
  invFun x := Function.update x w (x w + 1)
  left_inv x := by
    funext z
    by_cases h : z = w
    · subst h
      simp only [Function.update_self]
      generalize x z = a
      fin_cases a <;> rfl
    · simp [h]
  right_inv x := by
    funext z
    by_cases h : z = w
    · subst h
      simp only [Function.update_self]
      generalize x z = a
      fin_cases a <;> rfl
    · simp [h]

theorem sum_setOneQubit {V : Type*} [DecidableEq V] [Fintype V]
    (w : V) (f : (V → Fin 2) → ℂ) :
    (∑ x : V → Fin 2, ∑ s : Fin 2, f (setOneQubit w x s)) =
      (2 : ℂ) * ∑ x : V → Fin 2, f x := by
  have hpoint (x : V → Fin 2) :
      (∑ s : Fin 2, f (setOneQubit w x s)) = f x + f (flipQubit w x) := by
    rw [Fin.sum_univ_two]
    unfold setOneQubit flipQubit
    dsimp
    have hxw : x w = 0 ∨ x w = 1 := by
      generalize x w = a
      fin_cases a <;> decide
    rcases hxw with h | h
    · have h0 : Function.update x w 0 = x := by
        rw [← h, Function.update_eq_self]
      rw [h0, h]
      rfl
    · have h1 : Function.update x w 1 = x := by
        rw [← h, Function.update_eq_self]
      have h11 : (1 : Fin 2) + 1 = 0 := rfl
      rw [h1, h, h11, add_comm]
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, Equiv.sum_comp (flipQubit w) f]
  ring

theorem sum_setTwoQubits {V : Type*} [DecidableEq V] [Fintype V]
    (u v : V) (f : (V → Fin 2) → ℂ) :
    (∑ x : V → Fin 2, ∑ p : Fin 2 × Fin 2, f (setTwoQubits u v x p)) =
      (4 : ℂ) * ∑ x : V → Fin 2, f x := by
  simp_rw [Fintype.sum_prod_type, setTwoQubits_eq_setOneQubit]
  rw [sum_setOneQubit u (fun y => ∑ t : Fin 2, f (setOneQubit v y t)),
    sum_setOneQubit v f]
  ring

theorem sum_ite_eq_quarter_sum_setTwoQubits {V : Type*} [DecidableEq V] [Fintype V]
    (u v : V) (huv : u ≠ v) (p : Fin 2 × Fin 2) (g : (V → Fin 2) → ℂ) :
    (∑ x : V → Fin 2, if x u = p.1 ∧ x v = p.2 then g x else 0) =
      (1 / 4 : ℂ) * ∑ x : V → Fin 2, g (setTwoQubits u v x p) := by
  let h : (V → Fin 2) → ℂ := fun x => if x u = p.1 ∧ x v = p.2 then g x else 0
  have h4 := sum_setTwoQubits u v h
  have hinner (x : V → Fin 2) :
      (∑ r : Fin 2 × Fin 2, h (setTwoQubits u v x r)) = g (setTwoQubits u v x p) := by
    have hcongr (r : Fin 2 × Fin 2) :
        h (setTwoQubits u v x r) = if r = p then g (setTwoQubits u v x r) else 0 := by
      dsimp [h]
      simp only [setTwoQubits_fst u v huv, setTwoQubits_snd u v, ← Prod.ext_iff]
    simp_rw [hcongr]
    simp
  simp_rw [hinner] at h4
  dsimp [h] at h4
  calc
    (∑ x : V → Fin 2, if x u = p.1 ∧ x v = p.2 then g x else 0) =
        (1 / 4 : ℂ) * ((4 : ℂ) * ∑ x : V → Fin 2, if x u = p.1 ∧ x v = p.2 then g x else 0) := by
      ring
    _ = (1 / 4 : ℂ) * ∑ x : V → Fin 2, g (setTwoQubits u v x p) := by
      rw [← h4]

/-! ## Two-qubit partial trace on `V → Fin 2` and adjointness to `embedTwoQubit` -/

/-- Two-qubit reduced density matrix on vertices `(u, v)` obtained by tracing out
all other vertices `w ∉ {u, v}` from an `n`-qubit matrix `ρ`. -/
def twoQubitReducedState {V : Type*} [DecidableEq V] [Fintype V]
    (u v : V) (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q =>
    ∑ x : V → Fin 2,
      if x u = p.1 ∧ x v = p.2 then
        ρ x (setTwoQubits u v x q)
      else 0

theorem twoQubitReducedState_eq_quarter_sum {V : Type*} [DecidableEq V] [Fintype V]
    (u v : V) (huv : u ≠ v) (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (p q : Fin 2 × Fin 2) :
    twoQubitReducedState u v ρ p q =
      (1 / 4 : ℂ) * ∑ x : V → Fin 2, ρ (setTwoQubits u v x p) (setTwoQubits u v x q) := by
  unfold twoQubitReducedState
  rw [sum_ite_eq_quarter_sum_setTwoQubits u v huv p
    (fun x => ρ x (setTwoQubits u v x q))]
  simp only [setTwoQubits_idem]

theorem embedTwoQubit_apply_eq_sum_setTwoQubits {V : Type*} [DecidableEq V] [Fintype V]
    (u v : V) (huv : u ≠ v)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (x y : V → Fin 2) :
    embedTwoQubit u v A x y =
      ∑ p : Fin 2 × Fin 2, if x = setTwoQubits u v y p then A p (y u, y v) else 0 := by
  unfold embedTwoQubit
  by_cases hrest : ∀ w : V, w ≠ u → w ≠ v → x w = y w
  · rw [if_pos hrest]
    have hiff (p : Fin 2 × Fin 2) :
        (x = setTwoQubits u v y p) ↔ (x u, x v) = p := by
      constructor
      · intro hx
        rw [hx, setTwoQubits_fst u v huv, setTwoQubits_snd u v]
      · intro hp
        funext w
        by_cases hwv : w = v
        · rw [hwv, setTwoQubits_snd]
          exact (Prod.ext_iff.mp hp).2
        · by_cases hwu : w = u
          · rw [hwu, setTwoQubits_fst u v huv]
            exact (Prod.ext_iff.mp hp).1
          · rw [setTwoQubits_of_ne u v w hwu hwv]
            exact hrest w hwu hwv
    simp_rw [hiff]
    simp
  · rw [if_neg hrest]
    symm
    refine Finset.sum_eq_zero fun p _ => if_neg ?_
    intro hx
    apply hrest
    intro w hwu hwv
    rw [hx, setTwoQubits_of_ne u v w hwu hwv]

/-- Exact trace-adjointness between `embedTwoQubit u v A` and `twoQubitReducedState u v ρ`
for any distinct vertices `u ≠ v`. -/
theorem trace_embedTwoQubit_mul {V : Type*} [DecidableEq V] [Fintype V]
    (u v : V) (huv : u ≠ v)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    Matrix.trace (embedTwoQubit u v A * ρ) =
      Matrix.trace (A * twoQubitReducedState u v ρ) := by
  have hLHS :
      Matrix.trace (embedTwoQubit u v A * ρ) =
        ∑ y : V → Fin 2, ∑ p : Fin 2 × Fin 2, A p (y u, y v) * ρ y (setTwoQubits u v y p) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp_rw [embedTwoQubit_apply_eq_sum_setTwoQubits u v huv A _ y, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [ite_mul]
  have hRHS :
      Matrix.trace (A * twoQubitReducedState u v ρ) =
        ∑ y : V → Fin 2, ∑ p : Fin 2 × Fin 2, A p (y u, y v) * ρ y (setTwoQubits u v y p) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, twoQubitReducedState]
    have hstep (p : Fin 2 × Fin 2) :
        (∑ q : Fin 2 × Fin 2, A p q *
          ∑ y : V → Fin 2, if y u = q.1 ∧ y v = q.2 then ρ y (setTwoQubits u v y p) else 0) =
        ∑ y : V → Fin 2, A p (y u, y v) * ρ y (setTwoQubits u v y p) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hcond (q : Fin 2 × Fin 2) :
          (A p q * if y u = q.1 ∧ y v = q.2 then ρ y (setTwoQubits u v y p) else 0) =
          if (y u, y v) = q then A p q * ρ y (setTwoQubits u v y p) else 0 := by
        simp only [Prod.ext_iff]
        split_ifs <;> ring
      simp_rw [hcond]
      simp
    simp_rw [hstep]
    exact Finset.sum_comm
  rw [hLHS, hRHS]

/-! ## One- and two-qubit trace-out, `replaceTwoQubit`, and `HasVertexFactor` -/

/-- Trace out vertex `w` from an `n`-qubit matrix `ρ`, lifted constantly along `w`. -/
def traceOutOneQubit {V : Type*} [DecidableEq V] [Fintype V]
    (w : V) (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  fun x y => ∑ s : Fin 2, ρ (setOneQubit w x s) (setOneQubit w y s)

/-- Trace out vertices `(a, b)` from an `n`-qubit matrix `ρ`, lifted constantly
along `(a, b)`. -/
def traceOutTwoQubits {V : Type*} [DecidableEq V] [Fintype V]
    (a b : V) (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  fun x y => ∑ r : Fin 2 × Fin 2, ρ (setTwoQubits a b x r) (setTwoQubits a b y r)

/-- Replace the two-qubit state on vertices `(a, b)` of `ρ` with `τ`. -/
def replaceTwoQubit {V : Type*} [DecidableEq V] [Fintype V]
    (a b : V) (τ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  fun x y => τ (x a, x b) (y a, y b) * traceOutTwoQubits a b ρ x y

/-- Predicate stating that vertex `w` factors out of `ρ` with single-qubit
state `σ`. -/
def HasVertexFactor {V : Type*} [DecidableEq V] [Fintype V]
    (w : V) (σ : Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ) : Prop :=
  ∀ x y : V → Fin 2, ρ x y = σ (x w) (y w) * traceOutOneQubit w ρ x y

theorem traceOutTwoQubits_eq_traceOutOneQubit {V : Type*} [DecidableEq V] [Fintype V]
    (a b : V) (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ) (x y : V → Fin 2) :
    traceOutTwoQubits a b ρ x y =
      traceOutOneQubit a (traceOutOneQubit b ρ) x y := by
  unfold traceOutTwoQubits traceOutOneQubit
  simp_rw [Fintype.sum_prod_type, setTwoQubits_eq_setOneQubit]

theorem traceOutTwoQubits_eq_traceOutOneQubit_comm {V : Type*} [DecidableEq V] [Fintype V]
    (a b : V) (hab : a ≠ b) (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ) (x y : V → Fin 2) :
    traceOutTwoQubits a b ρ x y =
      traceOutOneQubit b (traceOutOneQubit a ρ) x y := by
  rw [traceOutTwoQubits_eq_traceOutOneQubit]
  unfold traceOutOneQubit
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [setOneQubit_comm a b hab, setOneQubit_comm a b hab]

@[simp]
theorem traceOutTwoQubits_setTwoQubits {V : Type*} [DecidableEq V] [Fintype V]
    (a b : V) (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (x y : V → Fin 2) (p q : Fin 2 × Fin 2) :
    traceOutTwoQubits a b ρ (setTwoQubits a b x p) (setTwoQubits a b y q) =
      traceOutTwoQubits a b ρ x y := by
  unfold traceOutTwoQubits
  simp only [setTwoQubits_idem]

@[simp]
theorem traceOutTwoQubits_setOneQubit_right {V : Type*} [DecidableEq V] [Fintype V]
    (a b : V) (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (x y : V → Fin 2) (s t : Fin 2) :
    traceOutTwoQubits a b ρ (setOneQubit b x s) (setOneQubit b y t) =
      traceOutTwoQubits a b ρ x y := by
  unfold traceOutTwoQubits
  simp only [setTwoQubits_setOneQubit_right]

@[simp]
theorem traceOutTwoQubits_setOneQubit_left {V : Type*} [DecidableEq V] [Fintype V]
    (a b : V) (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (x y : V → Fin 2) (s t : Fin 2) :
    traceOutTwoQubits a b ρ (setOneQubit a x s) (setOneQubit a y t) =
      traceOutTwoQubits a b ρ x y := by
  unfold traceOutTwoQubits
  simp only [setTwoQubits_setOneQubit_left]

theorem trace_traceOutTwoQubits {V : Type*} [DecidableEq V] [Fintype V]
    (a b : V) (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    (∑ x : V → Fin 2, traceOutTwoQubits a b ρ x x) =
      (4 : ℂ) * Matrix.trace ρ := by
  unfold traceOutTwoQubits Matrix.trace Matrix.diag
  exact sum_setTwoQubits a b (fun x => ρ x x)

/-- For any distinct vertices `a ≠ b`, replacing `(a, b)` with `τ` multiplies the
trace of `ρ` by `Matrix.trace τ`. -/
theorem replaceTwoQubit_trace {V : Type*} [DecidableEq V] [Fintype V]
    (a b : V) (hab : a ≠ b)
    (τ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    Matrix.trace (replaceTwoQubit a b τ ρ) = Matrix.trace τ * Matrix.trace ρ := by
  unfold Matrix.trace Matrix.diag replaceTwoQubit
  have h4 := sum_setTwoQubits a b
    (fun x => τ (x a, x b) (x a, x b) * traceOutTwoQubits a b ρ x x)
  have hinner (x : V → Fin 2) :
      (∑ p : Fin 2 × Fin 2,
        τ (setTwoQubits a b x p a, setTwoQubits a b x p b)
          (setTwoQubits a b x p a, setTwoQubits a b x p b) *
          traceOutTwoQubits a b ρ (setTwoQubits a b x p) (setTwoQubits a b x p)) =
      (∑ p : Fin 2 × Fin 2, τ p p) * traceOutTwoQubits a b ρ x x := by
    simp only [setTwoQubits_fst a b hab, setTwoQubits_snd a b,
      traceOutTwoQubits_setTwoQubits, ← Finset.sum_mul]
  simp_rw [hinner, ← Finset.mul_sum] at h4
  have htr4 := trace_traceOutTwoQubits a b ρ
  unfold Matrix.trace Matrix.diag at htr4
  rw [htr4] at h4
  calc
    (∑ x : V → Fin 2, τ (x a, x b) (x a, x b) * traceOutTwoQubits a b ρ x x) =
        (1 / 4 : ℂ) * ((4 : ℂ) * ∑ x : V → Fin 2,
          τ (x a, x b) (x a, x b) * traceOutTwoQubits a b ρ x x) := by ring
    _ = (1 / 4 : ℂ) * ((∑ p : Fin 2 × Fin 2, τ p p) * ((4 : ℂ) * ∑ x : V → Fin 2, ρ x x)) := by
      rw [← h4]
    _ = (∑ p : Fin 2 × Fin 2, τ p p) * ∑ x : V → Fin 2, ρ x x := by ring

/-- The two-qubit partial trace onto `(a, b)` of `replaceTwoQubit a b τ ρ` is
`Matrix.trace ρ • τ`. -/
theorem twoQubitReducedState_replaceTwoQubit_same {V : Type*} [DecidableEq V] [Fintype V]
    (a b : V) (hab : a ≠ b)
    (τ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    twoQubitReducedState a b (replaceTwoQubit a b τ ρ) = Matrix.trace ρ • τ := by
  ext p q
  rw [twoQubitReducedState_eq_quarter_sum a b hab, Matrix.smul_apply, smul_eq_mul]
  unfold replaceTwoQubit
  simp only [setTwoQubits_fst a b hab, setTwoQubits_snd a b,
    traceOutTwoQubits_setTwoQubits, ← Finset.mul_sum]
  rw [trace_traceOutTwoQubits a b ρ]
  ring

theorem HasVertexFactor.of_replaceTwoQubit {V : Type*} [DecidableEq V] [Fintype V]
    {w a b : V} {σ : Matrix (Fin 2) (Fin 2) ℂ}
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : HasVertexFactor w σ ρ) (hwa : w ≠ a) (hwb : w ≠ b)
    (τ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    HasVertexFactor w σ (replaceTwoQubit a b τ ρ) := by
  intro x y
  unfold replaceTwoQubit traceOutOneQubit traceOutTwoQubits
  have h1 :
      (∑ s : Fin 2,
        τ (setOneQubit w x s a, setOneQubit w x s b)
          (setOneQubit w y s a, setOneQubit w y s b) *
          ∑ r : Fin 2 × Fin 2,
            ρ (setTwoQubits a b (setOneQubit w x s) r)
              (setTwoQubits a b (setOneQubit w y s) r)) =
      τ (x a, x b) (y a, y b) *
        ∑ r : Fin 2 × Fin 2, ∑ s : Fin 2,
          ρ (setOneQubit w (setTwoQubits a b x r) s)
            (setOneQubit w (setTwoQubits a b y r) s) := by
    simp only [setOneQubit_of_ne w a hwa.symm, setOneQubit_of_ne w b hwb.symm,
      setTwoQubits_setOneQubit_comm a b w hwa hwb, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [h1]
  have h2 (r : Fin 2 × Fin 2) :
      ρ (setTwoQubits a b x r) (setTwoQubits a b y r) =
        σ (x w) (y w) * ∑ s : Fin 2,
          ρ (setOneQubit w (setTwoQubits a b x r) s)
            (setOneQubit w (setTwoQubits a b y r) s) := by
    have hr := hρ (setTwoQubits a b x r) (setTwoQubits a b y r)
    unfold traceOutOneQubit at hr
    simpa only [setTwoQubits_of_ne a b w hwa hwb] using hr
  simp_rw [h2, ← Finset.mul_sum]
  ring

theorem traceOutOneQubit_replaceTwoQubit_right {V : Type*} [DecidableEq V] [Fintype V]
    (a b : V) (hab : a ≠ b)
    (τ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (σa : Matrix (Fin 2) (Fin 2) ℂ) (hτ : PartialTrace τ = σa)
    (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ) (hρ : HasVertexFactor a σa ρ) :
    traceOutOneQubit b (replaceTwoQubit a b τ ρ) = traceOutOneQubit b ρ := by
  ext x y
  unfold traceOutOneQubit replaceTwoQubit
  simp only [setOneQubit_of_ne b a hab, setOneQubit_same,
    traceOutTwoQubits_setOneQubit_right, ← Finset.sum_mul]
  have hpt : (∑ s : Fin 2, τ (x a, s) (y a, s)) = σa (x a) (y a) := by
    rw [← hτ]
    rfl
  rw [hpt, traceOutTwoQubits_eq_traceOutOneQubit]
  unfold traceOutOneQubit
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have ha := hρ (setOneQubit b x s) (setOneQubit b y s)
  unfold traceOutOneQubit at ha
  rw [setOneQubit_of_ne b a hab, setOneQubit_of_ne b a hab] at ha
  rw [ha]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [setOneQubit_comm a b hab, setOneQubit_comm a b hab]

theorem traceOutOneQubit_replaceTwoQubit_left {V : Type*} [DecidableEq V] [Fintype V]
    (a b : V) (hab : a ≠ b)
    (τ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (σb : Matrix (Fin 2) (Fin 2) ℂ)
    (hτ : PartialTrace (fun p q : Fin 2 × Fin 2 => τ (Prod.swap p) (Prod.swap q)) = σb)
    (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ) (hρ : HasVertexFactor b σb ρ) :
    traceOutOneQubit a (replaceTwoQubit a b τ ρ) = traceOutOneQubit a ρ := by
  ext x y
  unfold traceOutOneQubit replaceTwoQubit
  simp only [setOneQubit_same, setOneQubit_of_ne a b hab.symm,
    traceOutTwoQubits_setOneQubit_left, ← Finset.sum_mul]
  have hpt : (∑ s : Fin 2, τ (s, x b) (s, y b)) = σb (x b) (y b) := by
    rw [← hτ]
    rfl
  rw [hpt, traceOutTwoQubits_eq_traceOutOneQubit_comm a b hab]
  unfold traceOutOneQubit
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hb := hρ (setOneQubit a x s) (setOneQubit a y s)
  unfold traceOutOneQubit at hb
  rw [setOneQubit_of_ne a b hab.symm, setOneQubit_of_ne a b hab.symm] at hb
  rw [hb]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [setOneQubit_comm a b hab, setOneQubit_comm a b hab]

theorem twoQubitReducedState_traceOutOneQubit {V : Type*} [DecidableEq V] [Fintype V]
    (u v w : V) (hwu : w ≠ u) (hwv : w ≠ v)
    (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    twoQubitReducedState u v (traceOutOneQubit w ρ) =
      (2 : ℂ) • twoQubitReducedState u v ρ := by
  ext p q
  unfold twoQubitReducedState traceOutOneQubit
  rw [Matrix.smul_apply, smul_eq_mul,
    ← sum_setOneQubit w (fun x => if x u = p.1 ∧ x v = p.2 then ρ x (setTwoQubits u v x q) else 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [setOneQubit_of_ne w u hwu.symm, setOneQubit_of_ne w v hwv.symm,
    setTwoQubits_setOneQubit_comm u v w hwu hwv]
  split_ifs <;> simp

theorem twoQubitReducedState_eq_of_traceOutOneQubit_eq {V : Type*} [DecidableEq V] [Fintype V]
    (u v w : V) (hwu : w ≠ u) (hwv : w ≠ v)
    (ρ₁ ρ₂ : Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (h : traceOutOneQubit w ρ₁ = traceOutOneQubit w ρ₂) :
    twoQubitReducedState u v ρ₁ = twoQubitReducedState u v ρ₂ := by
  have h1 := twoQubitReducedState_traceOutOneQubit u v w hwu hwv ρ₁
  have h2 := twoQubitReducedState_traceOutOneQubit u v w hwu hwv ρ₂
  rw [h] at h1
  have h12 : (2 : ℂ) • twoQubitReducedState u v ρ₁ =
      (2 : ℂ) • twoQubitReducedState u v ρ₂ := h1.symm.trans h2
  ext p q
  have hpq := congrFun (congrFun h12 p) q
  simp only [Matrix.smul_apply, smul_eq_mul] at hpq
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hpq

theorem eq_replaceTwoQubit_tensorGate_of_hasVertexFactor {V : Type*} [DecidableEq V] [Fintype V]
    (u v : V) (huv : u ≠ v)
    (σu σv : Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (hu : HasVertexFactor u σu ρ) (hv : HasVertexFactor v σv ρ) :
    ρ = replaceTwoQubit u v (TensorGate σu σv) ρ := by
  ext x y
  unfold replaceTwoQubit
  rw [hu x y, traceOutTwoQubits_eq_traceOutOneQubit]
  unfold traceOutOneQubit
  have hv_inner (s : Fin 2) :
      ρ (setOneQubit u x s) (setOneQubit u y s) =
        σv (x v) (y v) * ∑ t : Fin 2,
          ρ (setOneQubit v (setOneQubit u x s) t)
            (setOneQubit v (setOneQubit u y s) t) := by
    have h := hv (setOneQubit u x s) (setOneQubit u y s)
    unfold traceOutOneQubit at h
    simpa only [setOneQubit_of_ne u v huv.symm] using h
  simp_rw [hv_inner, ← Finset.mul_sum]
  simp only [TensorGate, Matrix.kronecker_apply]
  ring

theorem twoQubitReducedState_of_hasVertexFactor {V : Type*} [DecidableEq V] [Fintype V]
    (u v : V) (huv : u ≠ v)
    (σu σv : Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (hu : HasVertexFactor u σu ρ) (hv : HasVertexFactor v σv ρ) :
    twoQubitReducedState u v ρ = Matrix.trace ρ • TensorGate σu σv := by
  conv_lhs => rw [eq_replaceTwoQubit_tensorGate_of_hasVertexFactor u v huv σu σv ρ hu hv]
  exact twoQubitReducedState_replaceTwoQubit_same u v huv (TensorGate σu σv) ρ

/-! ## Positive semidefiniteness, `baseProductState`, and `globalUPMDensity` -/

private theorem posSemidef_sum {ι I : Type*} [Fintype I] [DecidableEq I]
    (s : Finset ι) (f : ι → Matrix I I ℂ)
    (hf : ∀ c ∈ s, (f c).PosSemidef) :
    (∑ c ∈ s, f c).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun c hc => hf c (Finset.mem_insert_of_mem hc))

private theorem posSemidef_ofReal_smul {I : Type*} [Fintype I] [DecidableEq I]
    {r : ℝ} (hr : 0 ≤ r) {M : Matrix I I ℂ} (hM : M.PosSemidef) :
    ((r : ℂ) • M).PosSemidef := by
  have h : ((r : ℂ) • M) = r • M := by
    ext i j
    simp [Complex.real_smul]
  rw [h]
  exact hM.smul hr

private theorem sum_prod_pi {V α : Type*} [DecidableEq V] [Fintype V] [Fintype α]
    (f : V → α → ℂ) :
    (∑ x : V → α, ∏ w : V, f w (x w)) = ∏ w : V, ∑ a : α, f w a := by
  have hswap : (∏ w : V, ∑ a : α, f w a) =
      ∑ x ∈ Fintype.piFinset (fun _ : V => (Finset.univ : Finset α)),
        ∏ w : V, f w (x w) :=
    Finset.prod_univ_sum (fun _ : V => (Finset.univ : Finset α)) f
  rw [Fintype.piFinset_univ] at hswap
  exact hswap.symm

/-- Local antipodal pure spinor branches for the `(49/50, 1/50)` coin decomposition
of `uniformBlochMarginal`. -/
def blochCoinSpinor (a : Fin 3 → ℝ) (b : Fin 2) : Qatlib.Foundations.PureStateMath.QState (Fin 2) :=
  if b = 0 then cartesianSpinor a else cartesianSpinor (fun k => -a k)

/-- Coin weights `49 / 50` and `1 / 50` for `uniformBlochMarginal`. -/
def blochCoinWeight (b : Fin 2) : ℝ :=
  if b = 0 then 49 / 50 else 1 / 50

theorem blochCoinWeight_nonneg (b : Fin 2) : 0 ≤ blochCoinWeight b := by
  fin_cases b <;> norm_num [blochCoinWeight]

theorem uniformBlochMarginal_eq_sum_coin (a : Fin 3 → ℝ)
    (ha : ∑ k, (a k) ^ 2 = 1) :
    uniformBlochMarginal a =
      ∑ b : Fin 2, ((blochCoinWeight b : ℝ) : ℂ) • outerProduct (blochCoinSpinor a b) := by
  rw [Fin.sum_univ_two, uniformBlochMarginal_eq_coin_mixture a ha]
  simp [blochCoinWeight, blochCoinSpinor]

/-- `n`-qubit product state where each vertex `w : V` is in `uniformBlochMarginal (vBloch w)`. -/
def baseProductState {V : Type*} [DecidableEq V] [Fintype V]
    (vBloch : V → Fin 3 → ℝ) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  fun x y => ∏ w : V, uniformBlochMarginal (vBloch w) (x w) (y w)

theorem baseProductState_trace_one {V : Type*} [DecidableEq V] [Fintype V]
    (vBloch : V → Fin 3 → ℝ) :
    Matrix.trace (baseProductState vBloch) = 1 := by
  unfold Matrix.trace Matrix.diag baseProductState
  rw [sum_prod_pi (fun w b => uniformBlochMarginal (vBloch w) b b)]
  refine Finset.prod_eq_one fun w _ => ?_
  exact uniformBlochMarginal_trace (vBloch w)

theorem baseProductState_hasVertexFactor {V : Type*} [DecidableEq V] [Fintype V]
    (vBloch : V → Fin 3 → ℝ) (w : V) :
    HasVertexFactor w (uniformBlochMarginal (vBloch w)) (baseProductState vBloch) := by
  intro x y
  unfold baseProductState traceOutOneQubit
  have hLHS :
      (∏ v : V, uniformBlochMarginal (vBloch v) (x v) (y v)) =
        uniformBlochMarginal (vBloch w) (x w) (y w) *
          ∏ v ∈ Finset.univ.erase w, uniformBlochMarginal (vBloch v) (x v) (y v) :=
    (Finset.mul_prod_erase Finset.univ
      (fun v => uniformBlochMarginal (vBloch v) (x v) (y v)) (Finset.mem_univ w)).symm
  have hinner (s : Fin 2) :
      (∏ v : V, uniformBlochMarginal (vBloch v) (setOneQubit w x s v) (setOneQubit w y s v)) =
        uniformBlochMarginal (vBloch w) s s *
          ∏ v ∈ Finset.univ.erase w, uniformBlochMarginal (vBloch v) (x v) (y v) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w),
      setOneQubit_same, setOneQubit_same]
    congr 1
    refine Finset.prod_congr rfl fun v hv => ?_
    have hvw : v ≠ w := (Finset.mem_erase.mp hv).1
    rw [setOneQubit_of_ne w v hvw, setOneQubit_of_ne w v hvw]
  simp_rw [hinner, ← Finset.sum_mul]
  have htr : (∑ s : Fin 2, uniformBlochMarginal (vBloch w) s s) = 1 :=
    uniformBlochMarginal_trace (vBloch w)
  rw [hLHS, htr, one_mul]

theorem baseProductState_eq_coin_mixture {V : Type*} [DecidableEq V] [Fintype V]
    (vBloch : V → Fin 3 → ℝ) (hv : ∀ w : V, ∑ k : Fin 3, (vBloch w k) ^ 2 = 1) :
    baseProductState vBloch =
      ∑ c : V → Fin 2,
        ((∏ w : V, blochCoinWeight (c w) : ℝ) : ℂ) •
          outerProduct (PiTensorState (fun w => blochCoinSpinor (vBloch w) (c w))) := by
  ext x y
  unfold baseProductState
  have hfactor (w : V) :
      uniformBlochMarginal (vBloch w) (x w) (y w) =
        ∑ b : Fin 2,
          ((blochCoinWeight b : ℝ) : ℂ) *
            outerProduct (blochCoinSpinor (vBloch w) b) (x w) (y w) := by
    rw [uniformBlochMarginal_eq_sum_coin (vBloch w) (hv w)]
    simp [Matrix.sum_apply, Matrix.smul_apply]
  simp_rw [hfactor]
  rw [← sum_prod_pi]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, outerProduct_apply,
    piTensorState_apply, Complex.ofReal_prod, map_prod]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]

theorem baseProductState_posSemidef {V : Type*} [DecidableEq V] [Fintype V]
    (vBloch : V → Fin 3 → ℝ) (hv : ∀ w : V, ∑ k : Fin 3, (vBloch w k) ^ 2 = 1) :
    (baseProductState vBloch).PosSemidef := by
  rw [baseProductState_eq_coin_mixture vBloch hv]
  refine posSemidef_sum Finset.univ _ fun c _ => ?_
  refine posSemidef_ofReal_smul ?_ (outerProduct_posSemidef _)
  exact Finset.prod_nonneg fun w _ => blochCoinWeight_nonneg (c w)

/-- Kraus matrix replacing qubits `(a, b)` in state `r : Fin 2 × Fin 2` with the
pure two-qubit state `φ`. -/
def replaceKraus {V : Type*} [DecidableEq V] [Fintype V]
    (a b : V) (φ : Qatlib.Foundations.PureStateMath.QState (Fin 2 × Fin 2)) (r : Fin 2 × Fin 2) :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  fun x z => if z = setTwoQubits a b x r then φ (x a, x b) else 0

theorem replaceTwoQubit_outerProduct_eq_sum_kraus {V : Type*} [DecidableEq V] [Fintype V]
    (a b : V) (φ : Qatlib.Foundations.PureStateMath.QState (Fin 2 × Fin 2))
    (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    replaceTwoQubit a b (outerProduct φ) ρ =
      ∑ r : Fin 2 × Fin 2,
        replaceKraus a b φ r * ρ * (replaceKraus a b φ r).conjTranspose := by
  ext x y
  simp only [replaceTwoQubit, traceOutTwoQubits, outerProduct_apply,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    replaceKraus, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hstar (z : V → Fin 2) :
      star (if z = setTwoQubits a b y r then φ (y a, y b) else 0) =
        if z = setTwoQubits a b y r then star (φ (y a, y b)) else 0 := by
    split_ifs <;> simp
  simp_rw [hstar]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  change φ (x a, x b) * star (φ (y a, y b)) * ρ (setTwoQubits a b x r) (setTwoQubits a b y r) =
    φ (x a, x b) * ρ (setTwoQubits a b x r) (setTwoQubits a b y r) * star (φ (y a, y b))
  ring

theorem replaceTwoQubit_outerProduct_posSemidef {V : Type*} [DecidableEq V] [Fintype V]
    (a b : V) (φ : Qatlib.Foundations.PureStateMath.QState (Fin 2 × Fin 2))
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hρ : ρ.PosSemidef) :
    (replaceTwoQubit a b (outerProduct φ) ρ).PosSemidef := by
  rw [replaceTwoQubit_outerProduct_eq_sum_kraus]
  exact posSemidef_sum Finset.univ _ fun r _ =>
    hρ.mul_mul_conjTranspose_same (replaceKraus a b φ r)

theorem replaceTwoQubit_add_left {V : Type*} [DecidableEq V] [Fintype V]
    (a b : V) (τ₁ τ₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    replaceTwoQubit a b (τ₁ + τ₂) ρ =
      replaceTwoQubit a b τ₁ ρ + replaceTwoQubit a b τ₂ ρ := by
  ext x y
  simp [replaceTwoQubit, add_mul]

theorem replaceTwoQubit_smul_left {V : Type*} [DecidableEq V] [Fintype V]
    (a b : V) (c : ℂ) (τ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    replaceTwoQubit a b (c • τ) ρ = c • replaceTwoQubit a b τ ρ := by
  ext x y
  simp [replaceTwoQubit, mul_assoc]

theorem replaceTwoQubit_filteredPairDensity_posSemidef {V : Type*} [DecidableEq V] [Fintype V]
    (a b : V) (u v : Fin 3 → ℝ)
    (hu : ∑ k, (u k) ^ 2 = 1) (hv : ∑ k, (v k) ^ 2 = 1)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hρ : ρ.PosSemidef) :
    (replaceTwoQubit a b (filteredPairDensity u v) ρ).PosSemidef := by
  unfold filteredPairDensity
  split_ifs
  · exact replaceTwoQubit_outerProduct_posSemidef a b (matchedPairState u v) hρ
  · have htensor :
        TensorGate (uniformBlochMarginal u) (uniformBlochMarginal v) =
          ∑ p : Fin 2 × Fin 2,
            ((blochCoinWeight p.1 * blochCoinWeight p.2 : ℝ) : ℂ) •
              outerProduct (TensorState (blochCoinSpinor u p.1) (blochCoinSpinor v p.2)) := by
      rw [uniformBlochMarginal_eq_sum_coin u hu, uniformBlochMarginal_eq_sum_coin v hv]
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [TensorGate, Matrix.kronecker_apply, Matrix.sum_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, outerProduct_tensorState, Fintype.sum_prod_type,
        Fin.sum_univ_two, Complex.ofReal_mul]
      ring
    have hrep :
        replaceTwoQubit a b (TensorGate (uniformBlochMarginal u) (uniformBlochMarginal v)) ρ =
          ∑ p : Fin 2 × Fin 2,
            ((blochCoinWeight p.1 * blochCoinWeight p.2 : ℝ) : ℂ) •
              replaceTwoQubit a b
                (outerProduct (TensorState (blochCoinSpinor u p.1) (blochCoinSpinor v p.2))) ρ := by
      rw [htensor]
      ext x y
      simp only [replaceTwoQubit, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hrep]
    refine posSemidef_sum Finset.univ _ fun p _ => ?_
    refine posSemidef_ofReal_smul (mul_nonneg (blochCoinWeight_nonneg p.1) (blochCoinWeight_nonneg p.2)) ?_
    exact replaceTwoQubit_outerProduct_posSemidef a b _ hρ

theorem filteredPairDensity_trace_one (u v : Fin 3 → ℝ)
    (hu : ∑ k, (u k) ^ 2 = 1) (hv : ∑ k, (v k) ^ 2 = 1) :
    Matrix.trace (filteredPairDensity u v) = 1 := by
  have htr : Matrix.trace (filteredPairDensity u v) =
      Matrix.trace (PartialTrace (filteredPairDensity u v)) := by
    simp [Matrix.trace, Matrix.diag, PartialTrace, Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [htr, filteredPairDensity_left_marginal u v hu hv, uniformBlochMarginal_trace u]

/-- Genuine `n`-qubit global UPM density matrix constructed from a common vertex
Bloch assignment `vBloch : V → Fin 3 → ℝ` and a candidate matching `M : List (V × V)`. -/
def globalUPMDensity {V : Type*} [DecidableEq V] [Fintype V]
    (vBloch : V → Fin 3 → ℝ) : List (V × V) → Matrix (V → Fin 2) (V → Fin 2) ℂ
  | [] => baseProductState vBloch
  | (a, b) :: M =>
      replaceTwoQubit a b (filteredPairDensity (vBloch a) (vBloch b))
        (globalUPMDensity vBloch M)

/-- Flattened list of endpoints appearing in a candidate matching `M`. -/
def matchingVertices {V : Type*} (M : List (V × V)) : List V :=
  M.flatMap (fun e => [e.1, e.2])

/-- Physical matching validity predicate: no vertex appears more than once across
all matched pairs in `M` (including within a single pair, ruling out self-loops). -/
def IsValidMatching {V : Type*} (M : List (V × V)) : Prop :=
  (matchingVertices M).Nodup

instance instDecidableIsValidMatching {V : Type*} [DecidableEq V] (M : List (V × V)) :
    Decidable (IsValidMatching M) :=
  inferInstanceAs (Decidable (matchingVertices M).Nodup)

theorem isValidMatching_cons_iff {V : Type*} {a b : V} {M : List (V × V)} :
    IsValidMatching ((a, b) :: M) ↔
      a ≠ b ∧ a ∉ matchingVertices M ∧ b ∉ matchingVertices M ∧ IsValidMatching M := by
  unfold IsValidMatching matchingVertices
  simp [List.nodup_cons, and_assoc]

theorem mem_matchingVertices_of_mem {V : Type*} {u v : V} {M : List (V × V)}
    (h : (u, v) ∈ M) :
    u ∈ matchingVertices M ∧ v ∈ matchingVertices M := by
  unfold matchingVertices
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨⟨(u, v), h, Or.inl rfl⟩, ⟨(u, v), h, Or.inr rfl⟩⟩

/-- For any unit vertex Bloch assignment `vBloch` and any list of pairs `M`,
`globalUPMDensity vBloch M` is positive semidefinite. -/
theorem globalUPMDensity_posSemidef {V : Type*} [DecidableEq V] [Fintype V]
    (vBloch : V → Fin 3 → ℝ) (hv : ∀ w : V, ∑ k : Fin 3, (vBloch w k) ^ 2 = 1)
    (M : List (V × V)) :
    (globalUPMDensity vBloch M).PosSemidef := by
  induction M with
  | nil => exact baseProductState_posSemidef vBloch hv
  | cons e M ih =>
    rcases e with ⟨a, b⟩
    exact replaceTwoQubit_filteredPairDensity_posSemidef a b (vBloch a) (vBloch b)
      (hv a) (hv b) ih

/-- For any unit vertex Bloch assignment `vBloch` and any valid matching `M`,
`globalUPMDensity vBloch M` has unit trace. -/
theorem globalUPMDensity_trace_one {V : Type*} [DecidableEq V] [Fintype V]
    (vBloch : V → Fin 3 → ℝ) (hv : ∀ w : V, ∑ k : Fin 3, (vBloch w k) ^ 2 = 1)
    (M : List (V × V)) (hM : IsValidMatching M) :
    Matrix.trace (globalUPMDensity vBloch M) = 1 := by
  induction M with
  | nil => exact baseProductState_trace_one vBloch
  | cons e M ih =>
    rcases e with ⟨a, b⟩
    rcases isValidMatching_cons_iff.mp hM with ⟨hab, _, _, hM'⟩
    unfold globalUPMDensity
    rw [replaceTwoQubit_trace a b hab,
      filteredPairDensity_trace_one (vBloch a) (vBloch b) (hv a) (hv b),
      ih hM', mul_one]

theorem globalUPMDensity_hasVertexFactor {V : Type*} [DecidableEq V] [Fintype V]
    (vBloch : V → Fin 3 → ℝ) (M : List (V × V))
    (w : V) (hw : w ∉ matchingVertices M) :
    HasVertexFactor w (uniformBlochMarginal (vBloch w)) (globalUPMDensity vBloch M) := by
  induction M with
  | nil => exact baseProductState_hasVertexFactor vBloch w
  | cons e M ih =>
    rcases e with ⟨a, b⟩
    unfold matchingVertices at hw
    simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      List.mem_cons, not_or] at hw
    rcases hw with ⟨hwa, hwb, hwM⟩
    unfold globalUPMDensity
    exact (ih hwM).of_replaceTwoQubit hwa hwb _

/-- Every matched edge `(u, v) ∈ M` of a valid matching `M` has two-qubit reduced
state `filteredPairDensity (vBloch u) (vBloch v)` under `globalUPMDensity vBloch M`. -/
theorem twoQubitReducedState_globalUPMDensity_of_mem {V : Type*} [DecidableEq V] [Fintype V]
    (vBloch : V → Fin 3 → ℝ) (hv : ∀ w : V, ∑ k : Fin 3, (vBloch w k) ^ 2 = 1)
    (M : List (V × V)) (hM : IsValidMatching M)
    (u v : V) (hmem : (u, v) ∈ M) :
    twoQubitReducedState u v (globalUPMDensity vBloch M) =
      filteredPairDensity (vBloch u) (vBloch v) := by
  induction M with
  | nil => cases hmem
  | cons e M ih =>
    rcases e with ⟨a, b⟩
    rcases isValidMatching_cons_iff.mp hM with ⟨hab, haM, hbM, hM'⟩
    rcases List.mem_cons.mp hmem with heq | hmem'
    · cases heq
      unfold globalUPMDensity
      rw [twoQubitReducedState_replaceTwoQubit_same u v hab,
        globalUPMDensity_trace_one vBloch hv M hM', one_smul]
    · have huvM := mem_matchingVertices_of_mem hmem'
      have hbu : b ≠ u := fun h => hbM (h ▸ huvM.1)
      have hbv : b ≠ v := fun h => hbM (h ▸ huvM.2)
      have htr := traceOutOneQubit_replaceTwoQubit_right a b hab
        (filteredPairDensity (vBloch a) (vBloch b))
        (uniformBlochMarginal (vBloch a))
        (filteredPairDensity_left_marginal (vBloch a) (vBloch b) (hv a) (hv b))
        (globalUPMDensity vBloch M)
        (globalUPMDensity_hasVertexFactor vBloch M a haM)
      unfold globalUPMDensity
      rw [twoQubitReducedState_eq_of_traceOutOneQubit_eq u v b hbu hbv _ _ htr]
      exact ih hM' hmem'

/-- Every unmatched pair `u ≠ v` with `(u, v) ∉ M` and `(v, u) ∉ M` under a valid
matching `M` has two-qubit reduced state
`TensorGate (uniformBlochMarginal (vBloch u)) (uniformBlochMarginal (vBloch v))`,
whether its endpoints are unmatched or matched to other vertices in `M`. -/
theorem twoQubitReducedState_globalUPMDensity_of_not_mem {V : Type*} [DecidableEq V] [Fintype V]
    (vBloch : V → Fin 3 → ℝ) (hv : ∀ w : V, ∑ k : Fin 3, (vBloch w k) ^ 2 = 1)
    (M : List (V × V)) (hM : IsValidMatching M)
    (u v : V) (huv : u ≠ v) (hnot1 : (u, v) ∉ M) (hnot2 : (v, u) ∉ M) :
    twoQubitReducedState u v (globalUPMDensity vBloch M) =
      TensorGate (uniformBlochMarginal (vBloch u)) (uniformBlochMarginal (vBloch v)) := by
  induction M with
  | nil =>
    unfold globalUPMDensity
    rw [twoQubitReducedState_of_hasVertexFactor u v huv
      (uniformBlochMarginal (vBloch u)) (uniformBlochMarginal (vBloch v))
      (baseProductState vBloch)
      (baseProductState_hasVertexFactor vBloch u)
      (baseProductState_hasVertexFactor vBloch v),
      baseProductState_trace_one vBloch, one_smul]
  | cons e M ih =>
    rcases e with ⟨a, b⟩
    rcases isValidMatching_cons_iff.mp hM with ⟨hab, haM, hbM, hM'⟩
    simp only [List.mem_cons, not_or] at hnot1 hnot2
    rcases hnot1 with ⟨hne1, hnot1M⟩
    rcases hnot2 with ⟨hne2, hnot2M⟩
    by_cases hb_disj : b ≠ u ∧ b ≠ v
    · have htr := traceOutOneQubit_replaceTwoQubit_right a b hab
        (filteredPairDensity (vBloch a) (vBloch b))
        (uniformBlochMarginal (vBloch a))
        (filteredPairDensity_left_marginal (vBloch a) (vBloch b) (hv a) (hv b))
        (globalUPMDensity vBloch M)
        (globalUPMDensity_hasVertexFactor vBloch M a haM)
      unfold globalUPMDensity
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
        (filteredPairDensity (vBloch a) (vBloch b))
        (uniformBlochMarginal (vBloch b))
        (filteredPairDensity_right_marginal (vBloch a) (vBloch b) (hv a) (hv b))
        (globalUPMDensity vBloch M)
        (globalUPMDensity_hasVertexFactor vBloch M b hbM)
      unfold globalUPMDensity
      rw [twoQubitReducedState_eq_of_traceOutOneQubit_eq u v a ha_disj.1 ha_disj.2 _ _ htr]
      exact ih hM' hnot1M hnot2M

/-! ## Section 5: Whole-Graph Hamiltonian Trace and Physical `K_3`, `P_4`, `K_{1,3}` Consumers -/

/-- Genuine `n`-qubit Quantum Max-Cut Hamiltonian on vertex type `V` for an edge-indexed
graph `(E, w, src, dst)`:
`H_G = ∑ e : E, (w e : ℂ) • embedTwoQubit (src e) (dst e) qmcEdgeTerm`. -/
def globalGraphHamiltonian {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
    (w : E → ℝ) (src dst : E → V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ∑ e : E, (w e : ℂ) • embedTwoQubit (src e) (dst e) qmcEdgeTerm

theorem globalGraphHamiltonian_energy_eq_sum_reduced {V E : Type*}
    [DecidableEq V] [Fintype V] [Fintype E]
    (w : E → ℝ) (src dst : E → V) (hne : ∀ e : E, src e ≠ dst e)
    (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    (Matrix.trace (globalGraphHamiltonian w src dst * ρ)).re =
      ∑ e : E, w e * (Matrix.trace (qmcEdgeTerm * twoQubitReducedState (src e) (dst e) ρ)).re := by
  unfold globalGraphHamiltonian
  rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    trace_embedTwoQubit_mul (src e) (dst e) (hne e) qmcEdgeTerm ρ]

theorem globalUPMDensity_edge_energy_of_mem {V : Type*} [DecidableEq V] [Fintype V]
    (vBloch : V → Fin 3 → ℝ) (hv : ∀ w : V, ∑ k : Fin 3, (vBloch w k) ^ 2 = 1)
    (M : List (V × V)) (hM : IsValidMatching M)
    (u v : V) (hmem : (u, v) ∈ M) :
    (Matrix.trace (qmcEdgeTerm * twoQubitReducedState u v (globalUPMDensity vBloch M))).re =
      cardBaselineEnergy (blochInner (vBloch u) (vBloch v)) +
        cardPositiveGain (blochInner (vBloch u) (vBloch v)) := by
  rw [twoQubitReducedState_globalUPMDensity_of_mem vBloch hv M hM u v hmem]
  exact filteredPairDensity_energy (vBloch u) (vBloch v) (hv u) (hv v)

theorem globalUPMDensity_edge_energy_of_not_mem {V : Type*} [DecidableEq V] [Fintype V]
    (vBloch : V → Fin 3 → ℝ) (hv : ∀ w : V, ∑ k : Fin 3, (vBloch w k) ^ 2 = 1)
    (M : List (V × V)) (hM : IsValidMatching M)
    (u v : V) (huv : u ≠ v) (hnot1 : (u, v) ∉ M) (hnot2 : (v, u) ∉ M) :
    (Matrix.trace (qmcEdgeTerm * twoQubitReducedState u v (globalUPMDensity vBloch M))).re =
      cardBaselineEnergy (blochInner (vBloch u) (vBloch v)) := by
  rw [twoQubitReducedState_globalUPMDensity_of_not_mem vBloch hv M hM u v huv hnot1 hnot2]
  exact upm_unmatched_edge_energy (vBloch u) (vBloch v)

/-- Exact whole-graph Quantum Max-Cut energy of the physical `n`-qubit state
`globalUPMDensity vBloch M` on any simple graph `(E, w, src, dst)` whose matched edges
are oriented consistently with `(src e, dst e)`. -/
theorem globalGraphHamiltonian_upm_energy_decomposition {V E : Type*}
    [DecidableEq V] [Fintype V] [Fintype E]
    (w : E → ℝ) (src dst : E → V) (hne : ∀ e : E, src e ≠ dst e)
    (vBloch : V → Fin 3 → ℝ) (hv : ∀ v : V, ∑ k : Fin 3, (vBloch v k) ^ 2 = 1)
    (M : List (V × V)) (hM : IsValidMatching M)
    (horient : ∀ e : E, (dst e, src e) ∉ M) :
    (Matrix.trace (globalGraphHamiltonian w src dst * globalUPMDensity vBloch M)).re =
      ∑ e : E, w e * cardBaselineEnergy (blochInner (vBloch (src e)) (vBloch (dst e))) +
        ∑ e : E, w e * ((if (src e, dst e) ∈ M then 1 else 0) *
          cardPositiveGain (blochInner (vBloch (src e)) (vBloch (dst e)))) := by
  rw [globalGraphHamiltonian_energy_eq_sum_reduced w src dst hne, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hmem : (src e, dst e) ∈ M
  · rw [if_pos hmem, globalUPMDensity_edge_energy_of_mem vBloch hv M hM (src e) (dst e) hmem]
    ring
  · rw [if_neg hmem, globalUPMDensity_edge_energy_of_not_mem vBloch hv M hM (src e) (dst e)
      (hne e) hmem (horient e)]
    ring

theorem blochInner_north_north : blochInner northBloch northBloch = 1 := by
  simp [blochInner, northBloch, Fin.sum_univ_three]

theorem blochInner_north_south : blochInner northBloch southBloch = -1 := by
  simp [blochInner, northBloch, southBloch, Fin.sum_univ_three]

theorem blochInner_south_north : blochInner southBloch northBloch = -1 := by
  simp [blochInner, northBloch, southBloch, Fin.sum_univ_three]

theorem blochInner_south_south : blochInner southBloch southBloch = 1 := by
  simp [blochInner, southBloch, Fin.sum_univ_three]

/-- Physical vertex Bloch assignment on `K_3` (`V = Fin 3`): vertices `0, 2` at the
north pole and vertex `1` at the south pole. -/
def trianglePhysicalBloch : Fin 3 → Fin 3 → ℝ :=
  ![northBloch, southBloch, northBloch]

theorem trianglePhysicalBloch_unit (v : Fin 3) :
    ∑ k : Fin 3, (trianglePhysicalBloch v k) ^ 2 = 1 := by
  fin_cases v
  · exact northBloch_unit
  · exact southBloch_unit
  · exact northBloch_unit

/-- On the triangle `K_3`, a 2-edge subset `[(0, 1), (1, 2)]` violates physical vertex
disjointness (`IsValidMatching`) because vertex `1` is shared by both edges. -/
theorem triangle_two_edges_not_valid_matching :
    ¬ IsValidMatching ([(0, 1), (1, 2)] : List (Fin 3 × Fin 3)) := by
  decide

theorem triangle_one_edge_valid_matching :
    IsValidMatching ([(0, 1)] : List (Fin 3 × Fin 3)) := by
  decide

/-- Genuine 3-qubit triangle consumer: under the physical vertex Bloch assignment
`trianglePhysicalBloch = ![northBloch, southBloch, northBloch]` and the valid 1-edge
matching `[(0, 1)]`, the 3-qubit density matrix `globalUPMDensity trianglePhysicalBloch [(0, 1)]`
is positive semidefinite, has trace `1`, and achieves exact 3-qubit triangle Hamiltonian
energy `57 / 50 ≤ 3 / 2` (respecting the unconditional quantum cap `3 / 2`). -/
theorem triangle_physical_upm_energy :
    (globalUPMDensity trianglePhysicalBloch [(0, 1)]).PosSemidef ∧
      Matrix.trace (globalUPMDensity trianglePhysicalBloch [(0, 1)]) = 1 ∧
      (Matrix.trace (triangleHamiltonian * globalUPMDensity trianglePhysicalBloch [(0, 1)])).re =
        57 / 50 ∧
      (57 / 50 : ℝ) ≤ 3 / 2 := by
  refine ⟨globalUPMDensity_posSemidef trianglePhysicalBloch trianglePhysicalBloch_unit [(0, 1)],
    globalUPMDensity_trace_one trianglePhysicalBloch trianglePhysicalBloch_unit [(0, 1)]
      triangle_one_edge_valid_matching, ?_, by norm_num⟩
  have hH : triangleHamiltonian =
      globalGraphHamiltonian (fun _ : Fin 3 => (1 : ℝ)) ![0, 1, 0] ![1, 2, 2] := by
    unfold triangleHamiltonian globalGraphHamiltonian
    rw [Fin.sum_univ_three]
    simp only [Complex.ofReal_one, one_smul]
    rfl
  have hne : ∀ e : Fin 3, (![0, 1, 0] : Fin 3 → Fin 3) e ≠ (![1, 2, 2] : Fin 3 → Fin 3) e := by
    decide
  have horient : ∀ e : Fin 3,
      ((![1, 2, 2] : Fin 3 → Fin 3) e, (![0, 1, 0] : Fin 3 → Fin 3) e) ∉
        ([(0, 1)] : List (Fin 3 × Fin 3)) := by
    decide
  rw [hH, globalGraphHamiltonian_upm_energy_decomposition _ _ _ hne
    trianglePhysicalBloch trianglePhysicalBloch_unit [(0, 1)]
    triangle_one_edge_valid_matching horient]
  simp only [Fin.sum_univ_three]
  dsimp [trianglePhysicalBloch]
  rw [blochInner_north_south, blochInner_south_north, blochInner_north_north]
  norm_num [cardBaselineEnergy, cardPositiveGain, cardExcessGain]

/-- Genuine 4-qubit Hamiltonian on the 4-vertex path `P_4` (`0 - 1 - 2 - 3`). -/
def pathFourHamiltonian : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ :=
  globalGraphHamiltonian (fun _ : Fin 3 => (1 : ℝ)) ![0, 1, 2] ![1, 2, 3]

/-- Physical vertex Bloch assignment on `P_4` (`V = Fin 4`): vertices `0, 1` at the
north pole and vertices `2, 3` at the south pole, so the outer edges `(0, 1)` and `(2, 3)`
are parallel (`c = 1`) while the middle edge `(1, 2)` is antiparallel (`c = -1`). -/
def pathFourPhysicalBloch : Fin 4 → Fin 3 → ℝ :=
  ![northBloch, northBloch, southBloch, southBloch]

theorem pathFourPhysicalBloch_unit (v : Fin 4) :
    ∑ k : Fin 3, (pathFourPhysicalBloch v k) ^ 2 = 1 := by
  fin_cases v
  · exact northBloch_unit
  · exact northBloch_unit
  · exact southBloch_unit
  · exact southBloch_unit

theorem pathFour_outer_valid_matching :
    IsValidMatching ([(0, 1), (2, 3)] : List (Fin 4 × Fin 4)) := by
  decide

theorem pathFour_middle_valid_matching :
    IsValidMatching ([(1, 2)] : List (Fin 4 × Fin 4)) := by
  decide

/-- Genuine 4-qubit `P_4` consumer: under the vertex-consistent Bloch assignment
`pathFourPhysicalBloch`, both the 2-edge maximum-cardinality matching `[(0, 1), (2, 3)]`
and the 1-edge middle matching `[(1, 2)]` satisfy `IsValidMatching`, and on the actual
16-dimensional 4-qubit Hamiltonian `pathFourHamiltonian` the 1-edge middle matching
(`849 / 1250`) strictly outperforms the 2-edge maximum-cardinality matching
(`1299 / 2500`). -/
theorem pathFour_physical_middle_beats_max_cardinality :
    IsValidMatching ([(0, 1), (2, 3)] : List (Fin 4 × Fin 4)) ∧
      IsValidMatching ([(1, 2)] : List (Fin 4 × Fin 4)) ∧
      (Matrix.trace (pathFourHamiltonian *
          globalUPMDensity pathFourPhysicalBloch [(0, 1), (2, 3)])).re = 1299 / 2500 ∧
      (Matrix.trace (pathFourHamiltonian *
          globalUPMDensity pathFourPhysicalBloch [(1, 2)])).re = 849 / 1250 ∧
      (1299 / 2500 : ℝ) < 849 / 1250 := by
  have hne : ∀ e : Fin 3, (![0, 1, 2] : Fin 3 → Fin 4) e ≠ (![1, 2, 3] : Fin 3 → Fin 4) e := by
    decide
  have horient1 : ∀ e : Fin 3,
      ((![1, 2, 3] : Fin 3 → Fin 4) e, (![0, 1, 2] : Fin 3 → Fin 4) e) ∉
        ([(0, 1), (2, 3)] : List (Fin 4 × Fin 4)) := by
    decide
  have horient2 : ∀ e : Fin 3,
      ((![1, 2, 3] : Fin 3 → Fin 4) e, (![0, 1, 2] : Fin 3 → Fin 4) e) ∉
        ([(1, 2)] : List (Fin 4 × Fin 4)) := by
    decide
  refine ⟨pathFour_outer_valid_matching, pathFour_middle_valid_matching, ?_, ?_, by norm_num⟩
  · unfold pathFourHamiltonian
    rw [globalGraphHamiltonian_upm_energy_decomposition _ _ _ hne
      pathFourPhysicalBloch pathFourPhysicalBloch_unit [(0, 1), (2, 3)]
      pathFour_outer_valid_matching horient1]
    simp only [Fin.sum_univ_three]
    dsimp [pathFourPhysicalBloch]
    rw [blochInner_north_north, blochInner_north_south, blochInner_south_south]
    norm_num [cardBaselineEnergy, cardPositiveGain, cardExcessGain]
  · unfold pathFourHamiltonian
    rw [globalGraphHamiltonian_upm_energy_decomposition _ _ _ hne
      pathFourPhysicalBloch pathFourPhysicalBloch_unit [(1, 2)]
      pathFour_middle_valid_matching horient2]
    simp only [Fin.sum_univ_three]
    dsimp [pathFourPhysicalBloch]
    rw [blochInner_north_north, blochInner_north_south, blochInner_south_south]
    norm_num [cardBaselineEnergy, cardPositiveGain, cardExcessGain]

/-- Genuine 4-qubit Hamiltonian on the 4-vertex star `K_{1,3}` with center `0` and
leaves `1, 2, 3`. -/
def starThreeHamiltonian : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ :=
  globalGraphHamiltonian (fun _ : Fin 3 => (1 : ℝ)) ![0, 0, 0] ![1, 2, 3]

/-- Physical vertex Bloch assignment on `K_{1,3}` (`V = Fin 4`): center `0` and leaves
`1, 3` at the north pole, and leaf `2` at the south pole. -/
def starThreePhysicalBloch : Fin 4 → Fin 3 → ℝ :=
  ![northBloch, northBloch, southBloch, northBloch]

theorem starThreePhysicalBloch_unit (v : Fin 4) :
    ∑ k : Fin 3, (starThreePhysicalBloch v k) ^ 2 = 1 := by
  fin_cases v
  · exact northBloch_unit
  · exact northBloch_unit
  · exact southBloch_unit
  · exact northBloch_unit

/-- Any two edges of the star `K_{1,3}` share the center vertex `0` and are therefore
rejected by `IsValidMatching`. -/
theorem starThree_two_edges_not_valid_matching :
    ¬ IsValidMatching ([(0, 1), (0, 2)] : List (Fin 4 × Fin 4)) := by
  decide

theorem starThree_leaf1_valid_matching :
    IsValidMatching ([(0, 1)] : List (Fin 4 × Fin 4)) := by
  decide

theorem starThree_leaf2_valid_matching :
    IsValidMatching ([(0, 2)] : List (Fin 4 × Fin 4)) := by
  decide

/-- Genuine 4-qubit `K_{1,3}` consumer: two-edge subsets sharing the star center `0`
violate `IsValidMatching`, and among valid 1-edge matchings on `starThreeHamiltonian`,
matching the antiparallel leaf `(0, 2)` (`849 / 1250`) strictly outperforms
matching the parallel leaf `(0, 1)` (`1299 / 2500`). -/
theorem starThree_physical_leaf_selection :
    ¬ IsValidMatching ([(0, 1), (0, 2)] : List (Fin 4 × Fin 4)) ∧
      IsValidMatching ([(0, 1)] : List (Fin 4 × Fin 4)) ∧
      IsValidMatching ([(0, 2)] : List (Fin 4 × Fin 4)) ∧
      (Matrix.trace (starThreeHamiltonian *
          globalUPMDensity starThreePhysicalBloch [(0, 1)])).re = 1299 / 2500 ∧
      (Matrix.trace (starThreeHamiltonian *
          globalUPMDensity starThreePhysicalBloch [(0, 2)])).re = 849 / 1250 ∧
      (1299 / 2500 : ℝ) < 849 / 1250 := by
  have hne : ∀ e : Fin 3, (![0, 0, 0] : Fin 3 → Fin 4) e ≠ (![1, 2, 3] : Fin 3 → Fin 4) e := by
    decide
  have horient1 : ∀ e : Fin 3,
      ((![1, 2, 3] : Fin 3 → Fin 4) e, (![0, 0, 0] : Fin 3 → Fin 4) e) ∉
        ([(0, 1)] : List (Fin 4 × Fin 4)) := by
    decide
  have horient2 : ∀ e : Fin 3,
      ((![1, 2, 3] : Fin 3 → Fin 4) e, (![0, 0, 0] : Fin 3 → Fin 4) e) ∉
        ([(0, 2)] : List (Fin 4 × Fin 4)) := by
    decide
  refine ⟨starThree_two_edges_not_valid_matching, starThree_leaf1_valid_matching,
    starThree_leaf2_valid_matching, ?_, ?_, by norm_num⟩
  · unfold starThreeHamiltonian
    rw [globalGraphHamiltonian_upm_energy_decomposition _ _ _ hne
      starThreePhysicalBloch starThreePhysicalBloch_unit [(0, 1)]
      starThree_leaf1_valid_matching horient1]
    simp only [Fin.sum_univ_three]
    dsimp [starThreePhysicalBloch]
    rw [blochInner_north_north, blochInner_north_south]
    norm_num [cardBaselineEnergy, cardPositiveGain, cardExcessGain]
  · unfold starThreeHamiltonian
    rw [globalGraphHamiltonian_upm_energy_decomposition _ _ _ hne
      starThreePhysicalBloch starThreePhysicalBloch_unit [(0, 2)]
      starThree_leaf2_valid_matching horient2]
    simp only [Fin.sum_univ_three]
    dsimp [starThreePhysicalBloch]
    rw [blochInner_north_north, blochInner_north_south]
    norm_num [cardBaselineEnergy, cardPositiveGain, cardExcessGain]

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PhysicalGlobalState
