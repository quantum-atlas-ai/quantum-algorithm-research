module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The walk of two orthogonal projections splits into actual two-dimensional
rotation planes. At an endpoint the plane collapses to one line, whose
coordinate is split equally between the coincident phase labels.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.DoubleReflection

open scoped BigOperators InnerProductSpace ComplexConjugate

noncomputable section

variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ D]
  [FiniteDimensional ℂ H]

/-- Pull back the output projector to the prepared input coordinates. -/
def gram (E : D →ₗᵢ[ℂ] H) (Q : H →ₗ[ℂ] H) : D →ₗ[ℂ] D :=
  E.toLinearMap.adjoint.comp (Q.comp E.toLinearMap)

theorem gram_symmetric (E : D →ₗᵢ[ℂ] H) (Q : H →ₗ[ℂ] H) (hQ : Q.IsSymmetric) :
    (gram E Q).IsSymmetric := by
  intro u v
  simp only [gram, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
    LinearMap.adjoint_inner_right]
  exact hQ _ _

/-- The first reflection is negative on the prepared input subspace. -/
def inputReflection (E : D →ₗᵢ[ℂ] H) : H →ₗ[ℂ] H :=
  LinearMap.id - (2 : ℂ) • E.toLinearMap.comp E.toLinearMap.adjoint

/-- The second reflection is positive on the accepted output subspace. -/
def outputReflection (Q : H →ₗ[ℂ] H) : H →ₗ[ℂ] H :=
  (2 : ℂ) • Q - LinearMap.id

def walk (E : D →ₗᵢ[ℂ] H) (Q : H →ₗ[ℂ] H) : H →ₗ[ℂ] H :=
  (outputReflection Q).comp (inputReflection E)

private theorem adjoint_embed (E : D →ₗᵢ[ℂ] H) (u : D) :
    E.toLinearMap.adjoint (E u) = u :=
  LinearMap.congr_fun E.adjoint_comp_self' u

omit [FiniteDimensional ℂ H] in
private theorem output_norm (Q : H →ₗ[ℂ] H) (hQ : Q.IsSymmetric)
    (hQQ : ∀ f, Q (Q f) = Q f) (f : H) : ‖outputReflection Q f‖ = ‖f‖ := by
  have hsym : (outputReflection Q).IsSymmetric := by
    intro x y
    simp only [outputReflection, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, map_ofNat, hQ x y]
  have hinv : outputReflection Q (outputReflection Q f) = f := by
    simp only [outputReflection, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_sub, map_smul, hQQ]
    module
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) (outputReflection Q f),
    norm_sq_eq_re_inner (𝕜 := ℂ) f, hsym, hinv]

/-- Both reflections preserve the whole working-state norm, including
    input directions outside the prepared subspace. -/
theorem walk_norm (E : D →ₗᵢ[ℂ] H) (Q : H →ₗ[ℂ] H) (hQ : Q.IsSymmetric)
    (hQQ : ∀ f, Q (Q f) = Q f) (f : H) : ‖walk E Q f‖ = ‖f‖ := by
  let P := E.toLinearMap.comp E.toLinearMap.adjoint
  have hsym : P.IsSymmetric := by
    intro x y
    simp only [P, LinearMap.comp_apply]
    rw [← LinearMap.adjoint_inner_right E.toLinearMap (E.toLinearMap.adjoint x) y,
      LinearMap.adjoint_inner_left E.toLinearMap (E.toLinearMap.adjoint y) x]
  have hid (g : H) : P (P g) = P g := by
    simp only [P, LinearMap.comp_apply]
    change E (E.toLinearMap.adjoint (E (E.toLinearMap.adjoint g))) = E (E.toLinearMap.adjoint g)
    rw [adjoint_embed]
  change ‖outputReflection Q (inputReflection E f)‖ = ‖f‖
  rw [output_norm Q hQ hQQ]
  have hi : inputReflection E f = -outputReflection P f := by
    change f - (2 : ℂ) • P f = -((2 : ℂ) • P f - f)
    exact (neg_sub _ _).symm
  rw [hi, norm_neg, output_norm P hsym hid]

variable {J : Type*}

/-- An eigenbasis of the compressed Gram operator specifies every phase
    of the walk that can carry prepared mass. -/
structure Modes (E : D →ₗᵢ[ℂ] H) (Q : H →ₗ[ℂ] H) (J : Type*) [Fintype J] where
  basis : OrthonormalBasis J ℂ D
  eigenvalue : J → ℝ
  diagonal : ∀ j, gram E Q (basis j) = (eigenvalue j : ℂ) • basis j

namespace Modes

variable {E : D →ₗᵢ[ℂ] H} {Q : H →ₗ[ℂ] H} [Fintype J]

def lifted (m : Modes E Q J) (j : J) : H := E (m.basis j)

/-- Component of the projected basis vector perpendicular to all
    prepared coordinates. -/
def transverse (m : Modes E Q J) (j : J) : H :=
  Q (m.lifted j) - (m.eigenvalue j : ℂ) • m.lifted j

def radius (m : Modes E Q J) (j : J) : ℝ :=
  Real.sqrt (m.eigenvalue j * (1 - m.eigenvalue j))

private theorem adjoint_lifted (m : Modes E Q J) (j : J) :
    E.toLinearMap.adjoint (m.lifted j) = m.basis j := adjoint_embed E _

private theorem adjoint_projected (m : Modes E Q J) (j : J) :
    E.toLinearMap.adjoint (Q (m.lifted j)) = (m.eigenvalue j : ℂ) • m.basis j :=
  m.diagonal j

private theorem adjoint_transverse (m : Modes E Q J) (j : J) :
    E.toLinearMap.adjoint (m.transverse j) = 0 := by
  simp [transverse, adjoint_projected, adjoint_lifted]

private theorem inner_lifted (m : Modes E Q J) [DecidableEq J] (i j : J) :
    ⟪m.lifted i, m.lifted j⟫_ℂ = if i = j then 1 else 0 := by
  simp only [lifted, E.inner_map_map]
  exact orthonormal_iff_ite.mp m.basis.orthonormal i j

private theorem inner_lifted_projected (m : Modes E Q J) [DecidableEq J] (i j : J) :
    ⟪m.lifted i, Q (m.lifted j)⟫_ℂ =
      (m.eigenvalue j : ℂ) * (if i = j then 1 else 0) := by
  change ⟪E.toLinearMap (m.basis i), Q (m.lifted j)⟫_ℂ = _
  rw [← LinearMap.adjoint_inner_right E.toLinearMap, adjoint_projected, inner_smul_right]
  exact congrArg ((m.eigenvalue j : ℂ) * ·) (orthonormal_iff_ite.mp m.basis.orthonormal i j)

private theorem inner_lifted_transverse (m : Modes E Q J) (i j : J) :
    ⟪m.lifted i, m.transverse j⟫_ℂ = 0 := by
  change ⟪E.toLinearMap (m.basis i), m.transverse j⟫_ℂ = _
  rw [← LinearMap.adjoint_inner_right E.toLinearMap, adjoint_transverse, inner_zero_right]

private theorem transverse_orthogonal (m : Modes E Q J)
    (hQ : Q.IsSymmetric) (hQQ : ∀ f, Q (Q f) = Q f) [DecidableEq J] (i j : J) :
    ⟪m.transverse i, m.transverse j⟫_ℂ =
      ((m.eigenvalue j * (1 - m.eigenvalue j) : ℝ) : ℂ) * (if i = j then 1 else 0) := by
  calc
    _ = ⟪Q (m.lifted i), m.transverse j⟫_ℂ := by
      rw [transverse, inner_sub_left, inner_smul_left, inner_lifted_transverse, mul_zero, sub_zero]
    _ = ⟪m.lifted i, Q (m.transverse j)⟫_ℂ := hQ _ _
    _ = _ := by
      rw [transverse, map_sub, map_smul, hQQ, inner_sub_right, inner_smul_right,
        inner_lifted_projected]
      push_cast
      ring

theorem eigenvalue_range (m : Modes E Q J) (hQ : Q.IsSymmetric)
    (hQQ : ∀ f, Q (Q f) = Q f) (j : J) :
    0 ≤ m.eigenvalue j ∧ m.eigenvalue j ≤ 1 := by
  classical
  have h : 0 ≤ m.eigenvalue j * (1 - m.eigenvalue j) := by
    have hh := congrArg Complex.re (m.transverse_orthogonal hQ hQQ j j)
    have hh' : ‖m.transverse j‖^2 = m.eigenvalue j * (1 - m.eigenvalue j) := by
      simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using hh
    rw [← hh']
    positivity
  constructor <;> by_contra! he <;> nlinarith

theorem radius_sq (m : Modes E Q J) (hQ : Q.IsSymmetric)
    (hQQ : ∀ f, Q (Q f) = Q f) (j : J) :
    (m.radius j)^2 = m.eigenvalue j * (1 - m.eigenvalue j) := by
  obtain ⟨hl,hu⟩ := m.eigenvalue_range hQ hQQ j
  exact Real.sq_sqrt (mul_nonneg hl (sub_nonneg.mpr hu))

private theorem transverse_zero (m : Modes E Q J) (hQ : Q.IsSymmetric)
    (hQQ : ∀ f, Q (Q f) = Q f) (j : J) (hr : m.radius j = 0) :
    m.transverse j = 0 := by
  classical
  have hh := congrArg Complex.re (m.transverse_orthogonal hQ hQQ j j)
  have hh' : ‖m.transverse j‖^2 = 0 := by
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, ← m.radius_sq hQ hQQ j, hr] using hh
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (m.transverse j)])

def normal (m : Modes E Q J) (j : J) : H :=
  ((m.radius j : ℂ)⁻¹) • m.transverse j

private theorem normal_zero (m : Modes E Q J) (j : J) (hr : m.radius j = 0) :
    m.normal j = 0 := by
  simp [normal, hr]

private theorem inner_lifted_normal (m : Modes E Q J) (i j : J) :
    ⟪m.lifted i, m.normal j⟫_ℂ = 0 := by
  rw [normal, inner_smul_right, inner_lifted_transverse, mul_zero]

private theorem inner_normals (m : Modes E Q J) (hQ : Q.IsSymmetric)
    (hQQ : ∀ f, Q (Q f) = Q f) [DecidableEq J] (i j : J)
    (hi : m.radius i ≠ 0) (hj : m.radius j ≠ 0) :
    ⟪m.normal i, m.normal j⟫_ℂ = if i = j then 1 else 0 := by
  simp only [normal, inner_smul_left, inner_smul_right, transverse_orthogonal _ hQ hQQ,
    map_inv₀, Complex.conj_ofReal]
  split_ifs with h
  · subst j
    rw [← m.radius_sq hQ hQQ i, Complex.ofReal_pow]
    have hc : (m.radius i : ℂ) ≠ 0 := by exact_mod_cast hi
    field_simp
  · simp

/-- The dual phase vector uses a normalized transverse direction when
    the rotation has two different eigenphases. At a collapsed plane its
    transverse part vanishes and both labels share the line. -/
def phaseVector (m : Modes E Q J) (j : J) (b : Bool) : H :=
  ((↑((1 : ℝ) / Real.sqrt 2) : ℂ)) •
    (m.lifted j + (if b then -Complex.I else Complex.I) • m.normal j)

def phaseCoordinate (m : Modes E Q J) (j : J) (b : Bool) : H →ₗ[ℂ] ℂ :=
  (innerSL ℂ (m.phaseVector j b)).toLinearMap

theorem coordinate_prepared (m : Modes E Q J) (j : J) (b : Bool) (f : D) :
    m.phaseCoordinate j b (E f) = m.basis.repr f j * (↑((1 : ℝ) / Real.sqrt 2) : ℂ) := by
  have hz : ⟪m.normal j, E f⟫_ℂ = 0 := by
    change ⟪m.normal j, E.toLinearMap f⟫_ℂ = 0
    rw [normal, inner_smul_left, ← LinearMap.adjoint_inner_left E.toLinearMap,
      adjoint_transverse, inner_zero_left, mul_zero]
  change ⟪m.phaseVector j b, E f⟫_ℂ = _
  simp only [phaseVector, inner_smul_left, Complex.conj_ofReal, inner_add_left,
    hz, mul_zero, add_zero, lifted, E.inner_map_map, OrthonormalBasis.repr_apply_apply]
  exact mul_comm _ _

private theorem reverse_lifted (m : Modes E Q J) (j : J) :
    inputReflection E (outputReflection Q (m.lifted j)) =
      ((1 - 2 * m.eigenvalue j : ℝ) : ℂ) • m.lifted j + (2 : ℂ) • m.transverse j := by
  simp only [inputReflection, outputReflection, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.comp_apply, map_sub, map_smul, adjoint_projected, adjoint_lifted,
    transverse, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat]
  simp only [lifted]
  module

private theorem reverse_transverse (m : Modes E Q J) (hQQ : ∀ f, Q (Q f) = Q f) (j : J) :
    inputReflection E (outputReflection Q (m.transverse j)) =
      (-2 * ((m.eigenvalue j * (1 - m.eigenvalue j) : ℝ) : ℂ)) • m.lifted j +
        ((1 - 2 * m.eigenvalue j : ℝ) : ℂ) • m.transverse j := by
  let a : ℂ := (m.eigenvalue j : ℂ)
  have hq : Q (m.transverse j) = (1-a) • Q (m.lifted j) := by
    simp only [transverse, map_sub, map_smul, hQQ, sub_smul, one_smul, a]
  have ht : outputReflection Q (m.transverse j) =
      (2 : ℂ) • ((1-a) • Q (m.lifted j)) - m.transverse j := by
    simp only [outputReflection, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hq]
  have hAdj : E.toLinearMap.adjoint (outputReflection Q (m.transverse j)) =
      (2 * (1-a) * a) • m.basis j := by
    rw [ht, map_sub, map_smul, map_smul, adjoint_projected, adjoint_transverse, sub_zero]
    change (2 : ℂ) • ((1-a) • (a • m.basis j)) = _
    rw [smul_smul, smul_smul, mul_assoc]
  simp only [inputReflection, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.comp_apply, hAdj, map_smul]
  rw [ht]
  change (2 : ℂ) • ((1-a) • Q (m.lifted j)) - m.transverse j -
    (2 : ℂ) • ((2 * (1-a) * a) • m.lifted j) = _
  simp only [transverse, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one,
    Complex.ofReal_ofNat, a]
  module

private theorem reverse_normal (m : Modes E Q J)
    (hQ : Q.IsSymmetric) (hQQ : ∀ f, Q (Q f) = Q f) (j : J) :
    inputReflection E (outputReflection Q (m.normal j)) =
      (-2 * (m.radius j : ℂ)) • m.lifted j +
        ((1 - 2 * m.eigenvalue j : ℝ) : ℂ) • m.normal j := by
  by_cases h : m.radius j = 0
  · simp [normal_zero _ _ h, h]
  have hc : (m.radius j : ℂ) ≠ 0 := by exact_mod_cast h
  rw [normal, map_smul, map_smul, reverse_transverse _ hQQ, ← m.radius_sq hQ hQQ j,
    Complex.ofReal_pow]
  match_scalars <;> field_simp

private theorem transverse_radius (m : Modes E Q J)
    (hQ : Q.IsSymmetric) (hQQ : ∀ f, Q (Q f) = Q f) (j : J) :
    m.transverse j = (m.radius j : ℂ) • m.normal j := by
  by_cases h : m.radius j = 0
  · simp [h, transverse_zero _ hQ hQQ _ h]
  · have hc : (m.radius j : ℂ) ≠ 0 := by exact_mod_cast h
    rw [normal, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- The actual walk multiplies each dual phase coordinate by its
    eigenphase. This also covers zero and unit compressed singular values. -/
theorem coordinate_walk (m : Modes E Q J) (hQ : Q.IsSymmetric)
    (hQQ : ∀ f, Q (Q f) = Q f) (j : J) (b : Bool) (f : H) :
    m.phaseCoordinate j b (walk E Q f) =
      (((1 - 2 * m.eigenvalue j : ℝ) : ℂ) +
        (if b then -Complex.I else Complex.I) * (2 * (m.radius j : ℂ))) *
      m.phaseCoordinate j b f := by
  have hinput : (inputReflection E).IsSymmetric := by
    intro x y
    simp only [inputReflection, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      map_ofNat, ← LinearMap.adjoint_inner_right E.toLinearMap,
      LinearMap.adjoint_inner_left E.toLinearMap]
  have houtput : (outputReflection Q).IsSymmetric := by
    intro x y
    simp only [outputReflection, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, map_ofNat, hQ x y]
  let c : ℂ := ((1 - 2 * m.eigenvalue j : ℝ) : ℂ)
  let s : ℂ := (2 * m.radius j : ℝ)
  let a : ℂ := if b then -Complex.I else Complex.I
  have ha : a ^ 2 = -1 := by cases b <;> simp [a, pow_two, Complex.I_mul_I]
  have hac : conj a = -a := by cases b <;> simp [a, Complex.conj_I]
  have hrev : inputReflection E (outputReflection Q (m.phaseVector j b)) =
      (c - a * s) • m.phaseVector j b := by
    simp only [phaseVector, ← show a = (if b then -Complex.I else Complex.I) from rfl,
      map_smul, map_add, reverse_lifted, reverse_normal _ hQ hQQ,
      transverse_radius _ hQ hQQ, c, s, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    match_scalars
    all_goals try ring
    have he : a*a = -1 := by rwa [← pow_two]
    linear_combination (2 * (m.radius j : ℂ) / (↑(Real.sqrt 2) : ℂ)) * he
  change ⟪m.phaseVector j b, outputReflection Q (inputReflection E f)⟫_ℂ =
    (c + a * (2 * (m.radius j : ℂ))) * ⟪m.phaseVector j b, f⟫_ℂ
  rw [← houtput, ← hinput, hrev, inner_smul_left]
  simp only [map_sub, map_mul, hac, c, s, Complex.conj_ofReal, Complex.ofReal_mul,
    Complex.ofReal_ofNat, sub_neg_eq_add, neg_mul, map_ofNat]

/-- Both phase labels together account for exactly the Bessel mass of
    the orthonormal lifted and nonzero transverse directions. -/
theorem coordinate_bessel (m : Modes E Q J) (hQ : Q.IsSymmetric)
    (hQQ : ∀ f, Q (Q f) = Q f) (f : H) :
    (∑ j, ∑ b : Bool, Complex.normSq (m.phaseCoordinate j b f)) ≤ ‖f‖^2 := by
  classical
  let K := {j : J // m.radius j ≠ 0}
  let v : J ⊕ K → H := Sum.elim m.lifted (fun j => m.normal j.val)
  have ho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    rintro (i|i) (j|j)
    · simpa [v] using m.inner_lifted i j
    · simp [v, inner_lifted_normal]
    · change ⟪m.normal i.val, m.lifted j⟫_ℂ = 0
      rw [← inner_conj_symm, inner_lifted_normal, map_zero]
    · have hh : (i.val = j.val) ↔ i = j := Subtype.ext_iff.symm
      simpa [v, hh] using m.inner_normals hQ hQQ i.val j.val i.property j.property
  have hb := ho.sum_inner_products_le f (s := Finset.univ)
  rw [Fintype.sum_sum_type] at hb
  simp only [v, Sum.elim_inl, Sum.elim_inr] at hb
  simp_rw [← Complex.normSq_eq_norm_sq] at hb
  have hsplit (j : J) :
      (∑ b : Bool, Complex.normSq (m.phaseCoordinate j b f)) =
        Complex.normSq ⟪m.lifted j, f⟫_ℂ + Complex.normSq ⟪m.normal j, f⟫_ℂ := by
    have hc : Complex.normSq (↑((1 : ℝ) / Real.sqrt 2) : ℂ) = 1/2 := by
      rw [Complex.normSq_ofReal, ← pow_two, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [Fintype.sum_bool]
    simp only [phaseCoordinate, ContinuousLinearMap.coe_coe, innerSL_apply_apply, phaseVector,
      inner_smul_left, Complex.conj_ofReal, inner_add_left, Bool.false_eq_true, ite_false, ite_true,
      Complex.conj_I, map_neg, neg_neg, map_mul, hc]
    generalize ⟪m.lifted j, f⟫_ℂ = z
    generalize ⟪m.normal j, f⟫_ℂ = w
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  convert hb using 1
  congr 1
  change _ = ∑ j : {j : J // m.radius j ≠ 0}, Complex.normSq ⟪m.normal j.val, f⟫_ℂ
  rw [show (Finset.univ : Finset {j : J // m.radius j ≠ 0}) =
    Finset.univ.subtype (fun j => m.radius j ≠ 0) by ext; simp]
  rw [Finset.sum_subtype_eq_sum_filter (fun j => Complex.normSq ⟪m.normal j, f⟫_ℂ)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : m.radius j = 0
  · simp [hj, normal_zero _ _ hj]
  · simp [hj]

end Modes

end

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.DoubleReflection
