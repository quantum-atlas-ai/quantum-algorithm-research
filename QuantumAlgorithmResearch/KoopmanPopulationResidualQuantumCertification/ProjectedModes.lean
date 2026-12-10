module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.PhysicalDetector
public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.DoubleReflection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The compressed Gram operator is formed from the same selector and seed
register that the clock circuit acts on. Its spectral decomposition is
used only in the proof of the measured distribution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.ProjectedModes

open scoped BigOperators InnerProductSpace ComplexConjugate Classical
open ProjectedLCU PhysicalDetector PhaseEstimation
open LCUWalk hiding walk

noncomputable section

abbrev Space (S : Type*) := EuclideanSpace ℂ (Fin 8 × S)

/-- Pair the actual selector and seed addresses. -/
def joint {S : Type*} : Joint S ≃ₗ[ℂ] Space S where
  toFun f := WithLp.toLp 2 fun a => f a.1 a.2
  invFun f := fun j s => f.ofLp (j,s)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem joint_norm {S : Type*} [Fintype S] (f : Joint S) :
    ‖joint f‖^2 = ∑ j : Fin 8, ∑ s : S, Complex.normSq (f j s) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [← Complex.normSq_eq_norm_sq]
  rfl

private theorem joint_inner {S : Type*} [Fintype S] (f g : Joint S) :
    ⟪joint f, joint g⟫_ℂ = ∑ j : Fin 8, ∑ s : S, conj (f j s)*g j s := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
  change ⟪f j s,g j s⟫_ℂ = _
  rw [RCLike.inner_apply, mul_comm]

def prepareLinear {S : Type*} (x y : ℝ) : Joint S →ₗ[ℂ] Joint S where
  toFun := jointPrepare x y
  map_add' f g := by
    funext j s
    simp only [jointPrepare, prepare, overlap, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c f := by
    funext j s
    change prepare x y (fun k => c * f k s) j = c * prepare x y (fun k => f k s) j
    simp_rw [mul_comm c, prepare_mul]

def selectLinear {S : Type*} (perm : Equiv.Perm S) (x y : ℝ) :
    Joint S →ₗ[ℂ] Joint S where
  toFun := select perm x y
  map_add' f g := by
    funext j s
    fin_cases j <;> simp [select, mul_add, add_comm]
  map_smul' c f := by
    funext j s
    fin_cases j <;> simp [select] <;> ring

private theorem prepare_adjoint {S : Type*} [Fintype S] (x y : ℝ) (f g : Joint S) :
    ⟪joint (jointPrepare x y f), joint g⟫_ℂ =
      ⟪joint f, joint (jointPrepare x y g)⟫_ℂ := by
  rw [joint_inner, joint_inner]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hc : conj (overlap (mirror x y) (fun j => f j s)) =
      ∑ j, conj (f j s) * mirror x y j := by
    simp [overlap, mul_comm]
  simp only [jointPrepare, prepare, map_sub, map_mul, map_ofNat, sub_mul, mul_sub,
    Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [show (∑ j, conj (f j s) * (2 * ((overlap (mirror x y) fun i => g i s) * mirror x y j))) =
    (2 * (overlap (mirror x y) fun i => g i s)) * ∑ j, conj (f j s) * mirror x y j by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)]
  rw [← hc]
  change 2 * (conj (overlap (mirror x y) fun i => f i s) *
    overlap (mirror x y) (fun j => g j s)) = _
  ring

private theorem prepare_norm {S : Type*} [Fintype S] (x y : ℝ) (hs : |x|+|y| ≤ 3)
    (f : Joint S) : ‖joint (jointPrepare x y f)‖ = ‖joint f‖ := by
  have h := congrArg Complex.re (prepare_adjoint x y f (jointPrepare x y f))
  rw [jointPrepare_inverse x y hs f] at h
  have h' : ‖joint (jointPrepare x y f)‖^2 = ‖joint f‖^2 := by
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h'

private theorem select_norm {S : Type*} [Fintype S] (perm : Equiv.Perm S)
    (x y : ℝ) (f : Joint S) : ‖joint (select perm x y f)‖ = ‖joint f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [joint_norm, joint_norm]
  have hs (z : ℝ) : Complex.normSq (realSign z) = 1 := by
    by_cases h : 0 ≤ z <;> simp [realSign, h]
  refine Finset.sum_congr rfl fun j _ => ?_
  fin_cases j <;> simp [select, map_mul, hs, Complex.normSq_I]
  exact Equiv.sum_comp perm (fun s => Complex.normSq (f 0 s))

/-- The original PREP–SELECT–PREP program is an isometry on the entire
    selector-seed space. -/
def selectIsometry {S : Type*} [Fintype S] (perm : Equiv.Perm S)
    (x y : ℝ) (hs : |x|+|y| ≤ 3) : Space S →ₗᵢ[ℂ] Space S where
  toLinearMap := joint.toLinearMap.comp ((prepareLinear x y).comp
    ((selectLinear perm x y).comp ((prepareLinear x y).comp joint.symm.toLinearMap)))
  norm_map' f := by
    change ‖joint (lcu perm x y (joint.symm f))‖ = ‖f‖
    rw [lcu, prepare_norm _ _ hs, select_norm, prepare_norm _ _ hs, LinearEquiv.apply_symm_apply]

theorem selectIsometry_joint {S : Type*} [Fintype S] (perm : Equiv.Perm S)
    (x y : ℝ) (hs : |x|+|y| ≤ 3) (f : Joint S) :
    selectIsometry perm x y hs (joint f) = joint (lcu perm x y f) :=
  rfl

theorem selectIsometry_adjoint {S : Type*} [Fintype S] (perm : Equiv.Perm S)
    (x y : ℝ) (hs : |x|+|y| ≤ 3) (f : Joint S) :
    (selectIsometry perm x y hs).toLinearMap.adjoint (joint f) =
      joint (lcuInverse perm x y f) := by
  have h := LinearMap.congr_fun (selectIsometry perm x y hs).adjoint_comp_self'
    (joint (lcuInverse perm x y f))
  change (selectIsometry perm x y hs).toLinearMap.adjoint
    (selectIsometry perm x y hs (joint (lcuInverse perm x y f))) = _ at h
  rw [selectIsometry_joint, lcu_rightInverse perm x y hs f] at h
  exact h

private theorem zero_norm {S : Type*} [Fintype S] (f : S → ℂ) :
    ‖joint (zeroSeed f)‖^2 = ∑ s : S, Complex.normSq (f s) := by
  rw [joint_norm]
  simp [zeroSeed, coordinate, ite_mul, apply_ite Complex.normSq]

/-- The input isometry is the actual normalized, signed seed embedding. -/
def inputIsometry {V A : Type*} [Fintype V] [Fintype A] (α : ℂ)
    (hα : (Fintype.card (A × (Bool × Bool)) : ℝ) * Complex.normSq α = 1) :
    EuclideanSpace ℂ V →ₗᵢ[ℂ] Space (Seed V A) where
  toFun f := joint (zeroSeed (embedding α f.ofLp))
  map_add' f g := by
    rw [← joint.map_add]
    apply congrArg (fun p => joint (S := Seed V A) p)
    funext j s
    simp [zeroSeed, embedding, mul_add]
  map_smul' c f := by
    change joint _ = c • joint _
    rw [← joint.map_smul]
    apply congrArg (fun p => joint (S := Seed V A) p)
    funext j s
    simp only [zeroSeed, embedding, Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul]
    ring
  norm_map' f := by
    change ‖joint (zeroSeed (embedding α f.ofLp))‖ = ‖f‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [zero_norm, embedding_isometry α hα, EuclideanSpace.norm_sq_eq]
    simp [Complex.normSq_eq_norm_sq]

theorem inputIsometry_adjoint {V A : Type*} [Fintype V] [Fintype A] (α : ℂ)
    (hα : (Fintype.card (A × (Bool × Bool)) : ℝ) * Complex.normSq α = 1)
    (f : Joint (Seed V A)) :
    (inputIsometry α hα).toLinearMap.adjoint (joint f) = WithLp.toLp 2 (adjointSeed α (f 0)) := by
  apply ext_inner_right ℂ
  intro g
  rw [LinearMap.adjoint_inner_left]
  change ⟪joint f, joint (zeroSeed (embedding α g.ofLp))⟫_ℂ = _
  rw [joint_inner]
  classical
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · have hz (s : Seed V A) : zeroSeed (embedding α g.ofLp) 0 s = embedding α g.ofLp s := by
      simp [zeroSeed, coordinate]
    simp only [hz]
    rw [Fintype.sum_prod_type, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [RCLike.inner_apply]
    change (∑ a : A × (Bool × Bool), conj (f 0 (v,a)) * embedding α g.ofLp (v,a)) =
      g.ofLp v * conj (adjointSeed α (f 0) v)
    simp only [adjointSeed, map_sum, map_mul, starRingEnd_self_apply, Finset.mul_sum, embedding]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · intro j _ hj
    simp [zeroSeed, coordinate, hj]
  · simp

def readZero {S : Type*} : Space S →ₗ[ℂ] EuclideanSpace ℂ S where
  toFun f := WithLp.toLp 2 (joint.symm f 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem readZero_adjoint {S : Type*} [Fintype S] (f : S → ℂ) :
    readZero.adjoint (WithLp.toLp 2 f) = joint (zeroSeed f) := by
  classical
  apply ext_inner_right ℂ
  intro g
  obtain ⟨g,rfl⟩ := joint.surjective g
  rw [LinearMap.adjoint_inner_left, joint_inner]
  change ⟪WithLp.toLp 2 f, WithLp.toLp 2 (g 0)⟫_ℂ = _
  simp [PiLp.inner_apply, RCLike.inner_apply, zeroSeed, coordinate,
    apply_ite (starRingEnd ℂ), mul_ite, mul_comm]

def blockRead {S : Type*} [Fintype S] (perm : Equiv.Perm S)
    (x y : ℝ) (hs : |x|+|y| ≤ 3) : Space S →ₗ[ℂ] EuclideanSpace ℂ S :=
  readZero.comp (selectIsometry perm x y hs).toLinearMap

/-- Selector-zero projection, pulled back through the original LCU. -/
def outputProject {S : Type*} [Fintype S] (perm : Equiv.Perm S)
    (x y : ℝ) (hs : |x|+|y| ≤ 3) : Space S →ₗ[ℂ] Space S :=
  (blockRead perm x y hs).adjoint.comp (blockRead perm x y hs)

theorem outputProject_symmetric {S : Type*} [Fintype S] (perm : Equiv.Perm S)
    (x y : ℝ) (hs : |x|+|y| ≤ 3) : (outputProject perm x y hs).IsSymmetric :=
  LinearMap.isSymmetric_adjoint_comp_self _

theorem outputProject_joint {S : Type*} [Fintype S] (perm : Equiv.Perm S)
    (x y : ℝ) (hs : |x|+|y| ≤ 3) (f : Joint S) :
    outputProject perm x y hs (joint f) =
      joint (lcuInverse perm x y (zeroSeed (lcu perm x y f 0))) := by
  rw [outputProject, LinearMap.comp_apply, blockRead, LinearMap.adjoint_comp,
    LinearMap.comp_apply, LinearMap.comp_apply]
  change (selectIsometry perm x y hs).toLinearMap.adjoint
    (readZero.adjoint (readZero (selectIsometry perm x y hs (joint f)))) = _
  rw [selectIsometry_joint]
  change (selectIsometry perm x y hs).toLinearMap.adjoint
    (readZero.adjoint (WithLp.toLp 2 (lcu perm x y f 0))) = _
  rw [readZero_adjoint, selectIsometry_adjoint]

theorem outputProject_idempotent {S : Type*} [Fintype S] (perm : Equiv.Perm S)
    (x y : ℝ) (hs : |x|+|y| ≤ 3) (f : Space S) :
    outputProject perm x y hs (outputProject perm x y hs f) = outputProject perm x y hs f := by
  obtain ⟨f,rfl⟩ := joint.surjective f
  rw [outputProject_joint, outputProject_joint, lcu_rightInverse perm x y hs]
  have h (r : S → ℂ) : zeroSeed r 0 = r := by funext s; simp [zeroSeed, coordinate]
  rw [h]

private theorem output_reflection {S : Type*} (f : Joint S) :
    (2 : ℂ) • zeroSeed (f 0) - f = outputReflect f := by
  funext j s
  by_cases h : j = 0
  · subst j
    simp [zeroSeed, coordinate, outputReflect, two_mul]
  · simp [zeroSeed, coordinate, outputReflect, h]

theorem walk_eq {V A : Type*} [Fintype V] [Fintype A]
    (perm : Equiv.Perm (Seed V A)) (x y : ℝ) (α : ℂ) (hs : |x|+|y| ≤ 3)
    (hα : (Fintype.card (A × (Bool × Bool)) : ℝ) * Complex.normSq α = 1) (f : Joint (Seed V A)) :
    DoubleReflection.walk (inputIsometry α hα) (outputProject perm x y hs) (joint f) =
      joint (LCUWalk.walk perm x y α f) := by
  have hin : DoubleReflection.inputReflection (inputIsometry α hα) (joint f) =
      joint (inputReflect α f) := by
    simp only [DoubleReflection.inputReflection, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, inputIsometry_adjoint]
    change joint f - (2 : ℂ) • joint (zeroSeed (embedding α (adjointSeed α (f 0)))) = _
    rw [← joint.map_smul]
    exact ((joint (S := Seed V A)).map_sub f
      ((2 : ℂ) • zeroSeed (embedding α (adjointSeed α (f 0))))).symm
  let g := inputReflect α f
  rw [DoubleReflection.walk, LinearMap.comp_apply, hin]
  change DoubleReflection.outputReflection (outputProject perm x y hs) (joint g) = _
  rw [DoubleReflection.outputReflection, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smul_apply, outputProject_joint]
  let U := (selectIsometry perm x y hs).toLinearMap
  have hinv : U.adjoint (joint (lcu perm x y g)) = joint g := by
    rw [selectIsometry_adjoint, lcu_leftInverse perm x y hs g]
  change (2 : ℂ) • joint (lcuInverse perm x y (zeroSeed (lcu perm x y g 0))) - joint g =
    joint (lcuInverse perm x y (outputReflect (lcu perm x y g)))
  rw [← selectIsometry_adjoint perm x y hs (zeroSeed (lcu perm x y g 0)),
    ← selectIsometry_adjoint perm x y hs (outputReflect (lcu perm x y g))]
  change (2 : ℂ) • U.adjoint (joint (zeroSeed (lcu perm x y g 0))) - joint g =
    U.adjoint (joint (outputReflect (lcu perm x y g)))
  rw [← hinv, ← U.adjoint.map_smul, ← U.adjoint.map_sub]
  rw [← joint.map_smul]
  exact congrArg U.adjoint (((joint (S := Seed V A)).map_sub
    ((2 : ℂ) • zeroSeed (lcu perm x y g 0)) (lcu perm x y g)).symm.trans
    (congrArg (fun p => joint p) (output_reflection (lcu perm x y g))))

variable {V A : Type*} [Fintype V] [Fintype A]

abbrev Index (V : Type*) [Fintype V] := Fin (Fintype.card V)

/-- Compute the right singular coordinates by diagonalizing the actual
    selector-zero compression on the signed, normalized input. -/
def modes (perm : Equiv.Perm (Seed V A)) (x y : ℝ) (α : ℂ) (hs : |x|+|y| ≤ 3)
    (hα : (Fintype.card (A × (Bool × Bool)) : ℝ) * Complex.normSq α = 1) :
    DoubleReflection.Modes (inputIsometry α hα) (outputProject perm x y hs) (Index V) :=
  let G := DoubleReflection.gram (inputIsometry α hα) (outputProject perm x y hs)
  have hsym : G.IsSymmetric := DoubleReflection.gram_symmetric _ _
    (outputProject_symmetric perm x y hs)
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ V) = Fintype.card V :=
    finrank_euclideanSpace
  ⟨hsym.eigenvectorBasis hdim, hsym.eigenvalues hdim, hsym.apply_eigenvectorBasis hdim⟩

def coefficients {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    {I : Type*} [Fintype I] (B : OrthonormalBasis I ℂ D) : D ≃ₗ[ℂ] (I → ℂ) :=
  B.repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℂ _)

def coefficientInput : (V → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ V :=
  (WithLp.linearEquiv 2 ℂ _).symm

theorem phasor_singular (e t : ℝ) (hl : 0 ≤ e) (hu : e ≤ 1)
    (ht : t = Real.sqrt (e * (1 - e))) (b : Bool) :
    phasor (if b then -singularTurn (4*Real.sqrt e) else singularTurn (4*Real.sqrt e)) =
      (((1 - 2*e : ℝ) : ℂ) + (if b then -Complex.I else Complex.I) * (2*(t : ℂ))) := by
  let a := Real.sqrt e
  have ha : a^2 = e := Real.sq_sqrt hl
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha1 : a ≤ 1 := by nlinarith
  let θ := Real.arcsin a
  have hsin : Real.sin θ = a := Real.sin_arcsin (by linarith) ha1
  have hc : Real.cos θ = Real.sqrt (1-e) := by
    dsimp only [θ]
    rw [Real.cos_arcsin, ha]
  have hcos : Real.cos (2*θ) = 1-2*e := by
    rw [Real.cos_two_mul, hc, Real.sq_sqrt (by linarith : 0 ≤ 1-e)]
    ring
  have hs : Real.sin (2*θ) = 2*t := by
    rw [Real.sin_two_mul, hsin, hc, ht, Real.sqrt_mul hl]
    ring
  have hturn : 2*Real.pi*singularTurn (4*Real.sqrt e) = 2*θ := by
    unfold singularTurn phase
    rw [show 4*Real.sqrt e/4 = a by dsimp [a]; ring]
    field_simp [Real.pi_ne_zero]
    rfl
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    rw [phasor, hturn, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, hcos, hs]
    push_cast
    ring
  · simp only [ite_true]
    rw [phasor, mul_neg, hturn, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, hcos, hs]
    push_cast
    ring

/-- Complete phase coordinates on the same walk that executes in the clock
    block, including coincident phases at both endpoints. -/
def modeFrame (perm : Equiv.Perm (Seed V A)) (x y : ℝ) (α : ℂ) (hs : |x|+|y| ≤ 3)
    (hα : (Fintype.card (A × (Bool × Bool)) : ℝ) * Complex.normSq α = 1) :
    let m := modes perm x y α hs hα
    ModeFrame perm x y α (coefficientInput.trans (coefficients m.basis))
      (fun i => 4 * Real.sqrt (m.eigenvalue i)) := by
  let m := modes perm x y α hs hα
  have hQ := outputProject_symmetric perm x y hs
  have hQQ := outputProject_idempotent perm x y hs
  refine ⟨fun i b => (m.phaseCoordinate i b).comp joint.toLinearMap, ?_, ?_, ?_⟩
  · intro i b
    exact m.coordinate_prepared i b (WithLp.toLp 2 uniform)
  · intro i b f
    change m.phaseCoordinate i b (joint (LCUWalk.walk perm x y α f)) = _
    rw [← walk_eq perm x y α hs hα, m.coordinate_walk hQ hQQ i b (joint f)]
    obtain ⟨hl, hu⟩ := m.eigenvalue_range hQ hQQ i
    rw [phasor_singular _ (m.radius i) hl hu rfl b]
    rfl
  · intro f
    rw [← joint_norm f]
    exact m.coordinate_bessel hQ hQQ (joint f)

private theorem coeffNorm_eq {I : Type*} [Fintype I] (f : I → ℂ) :
    coeffNorm f = ‖WithLp.toLp 2 f‖^2 := by
  simp [coeffNorm, EuclideanSpace.norm_sq_eq, Complex.normSq_eq_norm_sq]

theorem mode_norm (perm : Equiv.Perm (Seed V A)) (x y : ℝ) (α : ℂ) (hs : |x|+|y| ≤ 3)
    (hα : (Fintype.card (A × (Bool × Bool)) : ℝ) * Complex.normSq α = 1) (f : V → ℂ) :
    coeffNorm ((coefficientInput.trans (coefficients (modes perm x y α hs hα).basis)) f) =
      coeffNorm f := by
  rw [coeffNorm_eq, coeffNorm_eq f]
  change ‖(modes perm x y α hs hα).basis.repr (WithLp.toLp 2 f)‖^2 = _
  rw [LinearIsometryEquiv.norm_map]

private theorem block_norm (perm : Equiv.Perm (Seed V A)) (x y : ℝ) (α : ℂ)
    (hs : |x|+|y| ≤ 3)
    (hα : (Fintype.card (A × (Bool × Bool)) : ℝ) * Complex.normSq α = 1)
    (f : EuclideanSpace ℂ V) :
    ‖blockRead perm x y hs (inputIsometry α hα f)‖^2 =
      ∑ j, (modes perm x y α hs hα).eigenvalue j *
        Complex.normSq ((modes perm x y α hs hα).basis.repr f j) := by
  let E := inputIsometry (V := V) (A := A) α hα
  let T := blockRead perm x y hs
  let m := modes perm x y α hs hα
  let G := DoubleReflection.gram E (outputProject perm x y hs)
  have hG : G.IsSymmetric := DoubleReflection.gram_symmetric _ _
    (outputProject_symmetric perm x y hs)
  have hnorm : ‖T (E f)‖^2 = (⟪f, G f⟫_ℂ).re := by
    simp only [G, DoubleReflection.gram, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
      outputProject, T]
    exact norm_sq_eq_re_inner (𝕜 := ℂ) (T (E f))
  have hd (i : Index V) : m.basis.repr (G f) i = (m.eigenvalue i : ℂ) * m.basis.repr f i := by
    rw [m.basis.repr_apply_apply, ← hG, m.diagonal i, inner_smul_left, Complex.conj_ofReal,
      m.basis.repr_apply_apply]
  change ‖T (E f)‖^2 = ∑ j, m.eigenvalue j * Complex.normSq (m.basis.repr f j)
  rw [hnorm, ← m.basis.repr.inner_map_map, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.inner_apply, hd]
  have hz : ((m.eigenvalue j : ℂ) * m.basis.repr f j * conj (m.basis.repr f j)) =
      (m.eigenvalue j : ℂ) * conj (m.basis.repr f j) * m.basis.repr f j := by ring
  rw [hz, mul_assoc, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem mode_energy {n L : ℕ} (x y : ℝ) (α : ℂ) (hs : |x|+|y| ≤ 3)
    (hα : (Fintype.card ((MGGSlot × Fin L) × (Bool × Bool)) : ℝ) * Complex.normSq α = 1)
    (flip : MGGVertex n → MGGVertex n) (hflip : Function.Involutive flip)
    (defect : MGGVertex n → MGGSlot × Fin L → Bool) (f : MGGVertex n → ℂ) :
    let m := modes (margulisTransport n L defect) x y α hs hα
    whitenedSnapshotEnergy α ((x : ℂ) + (y : ℂ)*Complex.I)
      (fun a : MGGSlot × Fin L => lazySlot n a.1) defect flip f =
      ∑ i, (4 * Real.sqrt (m.eigenvalue i))^2 *
        Complex.normSq ((coefficientInput.trans (coefficients m.basis)) f i) := by
  let p := margulisTransport n L defect
  let m := modes p x y α hs hα
  let r := residual α ((x : ℂ) + (y : ℂ)*Complex.I)
    (fun a : MGGSlot × Fin L => lazySlot n a.1) defect f
  have hb := block_norm p x y α hs hα (WithLp.toLp 2 f)
  have hcomp :
      blockRead p x y hs (inputIsometry α hα (WithLp.toLp 2 f)) =
        WithLp.toLp 2 (fun s => r s/4) := by
    change readZero (selectIsometry p x y hs (joint (zeroSeed (embedding α f)))) = _
    rw [selectIsometry_joint]
    change WithLp.toLp 2 (lcu p x y (zeroSeed (embedding α f)) 0) = _
    apply congrArg (WithLp.toLp 2)
    funext s
    exact (projection_lcu p x y _ s).trans
      (margulis_compressed_residual x y hs defect α f s)
  have hscale : ‖WithLp.toLp 2 (fun s => r s/4)‖^2 =
      (∑ s, Complex.normSq (r s))/16 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [← Complex.normSq_eq_norm_sq, map_div₀,
      ← Finset.sum_div]
    congr 1
    norm_num [Complex.normSq_apply]
  rw [hcomp, hscale] at hb
  rw [whitenedSnapshotEnergy_eq _ _ _ _ _ hflip]
  change (∑ s, Complex.normSq (r s)) = ∑ i, (4 * Real.sqrt (m.eigenvalue i))^2 *
    Complex.normSq (m.basis.repr (WithLp.toLp 2 f) i)
  have he (i : Index (MGGVertex n)) : 0 ≤ m.eigenvalue i :=
    (m.eigenvalue_range (outputProject_symmetric p x y hs)
      (outputProject_idempotent p x y hs) i).1
  simp_rw [mul_pow, Real.sq_sqrt (he _)]
  simp only [mul_assoc, ← Finset.mul_sum]
  linarith

/-- Supply the detector's spectral data from the physical compression.
    The only input that remains is the implementation of the clock word. -/
def instanceData {n L bits : ℕ} (x y : ℝ) (α : ℂ) (hs : |x|+|y| ≤ 3)
    (hα : (Fintype.card ((MGGSlot × Fin L) × (Bool × Bool)) : ℝ) * Complex.normSq α = 1)
    (flip : MGGVertex n → MGGVertex n) (hflip : Function.Involutive flip)
    (defect : MGGVertex n → MGGSlot × Fin L → Bool)
    (compiled : Compiled (b := bits) (margulisTransport n L defect) x y α)
    (herror : (compiled.blocks.map Synthesis.Block.error).sum ≤ 1/24) :
    InstanceData (bits := bits) (I := Index (MGGVertex n)) x y α flip defect :=
  let p := margulisTransport n L defect
  let m := modes p x y α hs hα
  { basis := coefficientInput.trans (coefficients m.basis)
    singular := fun j => 4 * Real.sqrt (m.eigenvalue j)
    normBasis := mode_norm p x y α hs hα
    energyBasis := mode_energy x y α hs hα flip hflip defect
    singularRange := fun j => by
      obtain ⟨hl,hu⟩ := m.eigenvalue_range (outputProject_symmetric p x y hs)
        (outputProject_idempotent p x y hs) j
      constructor
      · positivity
      · have hh := Real.sqrt_le_sqrt hu
        rw [Real.sqrt_one] at hh
        linarith
    frame := modeFrame p x y α hs hα
    compiled := compiled
    errorBudget := herror }

/-- Uniformly quantify the measured detector over all hidden defects.
    Its spectral coefficients, singular values and phase vectors are
    constructed from the actual projected LCU. -/
theorem full_projected_detector {n L : ℕ} (hn : 3 ≤ n)
    (flip : MGGVertex n → MGGVertex n) (hflip : Function.Involutive flip)
    (α : ℂ) (x y τ : ℝ) (ht : 0 < τ) (htop : τ ≤ 1/16)
    (hα : (Fintype.card ((MGGSlot × Fin L) × (Bool × Bool)) : ℝ)*Complex.normSq α = 1)
    (compile : ∀ defect : MGGVertex n → MGGSlot × Fin L → Bool,
      Compiled (b := phaseBits τ ht) (margulisTransport n L defect) x y α)
    (herror : ∀ defect, ((compile defect).blocks.map Synthesis.Block.error).sum ≤ 1/24) :
    let b := phaseBits τ ht
    let z : ℂ := (x : ℂ)+(y : ℂ)*Complex.I
    let report := fun defect => if rejectsPublicly z τ then 0 else (compile defect).observed τ
    (rawTape b).count .xorForward + (rawTape b).count .xorInverse + 4 = 4*2^b ∧
    2*(InverseFourier.tape b).length = b*(b+1) ∧
    τ*(2 : ℝ)^b < 2*(34*(32*Real.pi)) ∧
    ∀ defect : MGGVertex n → MGGSlot × Fin L → Bool,
      let e := whitenedSnapshotEnergy α z (fun a : MGGSlot × Fin L => lazySlot n a.1) defect flip
      ((∃ c, coeffNorm c = 1 ∧ e c ≤ τ^2) → 2/3 ≤ report defect) ∧
      ((∀ c, coeffNorm c = 1 → (2*τ)^2 ≤ e c) → 2/3 ≤ 1-report defect) ∧
      (¬ rejectsPublicly z τ → ∀ f s,
        lcu (margulisTransport n L defect) x y (zeroSeed (embedding α f)) 0 s =
          residual α z (fun a : MGGSlot × Fin L => lazySlot n a.1) defect f s/4) := by
  classical
  dsimp only
  let z : ℂ := (x : ℂ)+(y : ℂ)*Complex.I
  by_cases hguard : rejectsPublicly z τ
  · refine ⟨rawTape_queries _, InverseFourier.tape_length _, phaseBits_upper τ ht htop,
      fun defect => ?_⟩
    simp only [z] at hguard
    rw [ite_eq_left hguard]
    refine ⟨?_, by norm_num, fun h => (h hguard).elim⟩
    rintro ⟨f,hf,he⟩
    rw [whitenedSnapshotEnergy_eq _ _ _ _ _ hflip] at he
    exact ((outside_near_no_low hn α z τ ht htop defect f hf hα hguard).not_ge he).elim
  · have hs := (near_selector x y τ ht htop hguard).2
    let d := fun defect => instanceData x y α hs hα flip hflip defect (compile defect) (herror defect)
    exact full_promise_detector hn flip hflip α x y τ ht htop hα d

end

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.ProjectedModes
