module

public import Mathlib.Logic.Equiv.Fin.Basic
public import QuantumAlgorithmResearch.QlsParallelDepth.CarrierProjection
public import QuantumAlgorithmResearch.QlsParallelDepth.FilterParameters
public import QuantumAlgorithmResearch.QlsParallelDepth.MaskedFrame
public import QuantumAlgorithmResearch.QlsParallelDepth.SpectralPadding

/-!

A gap and bit-width choice fixes the refinement schedule before the point
table is supplied. Its Fourier and inverse-solution conclusions use the
spectral frame constructed from that same table.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator Classical
open scoped QuantumAlgorithmResearch.QlsParallelDepth.RoutedFrames

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.SparseRefinement

open SparsePointWalk PeriodicFilter CarrierProjection

/-- The physical logical-walk workspace prior to binary padding. -/
abbrev Workspace (aw slots ticks : ℕ) :=
  RoutedFrames.Workspace (aw + 1) (2 ^ slots) (2 ^ ticks) ⊕
    RoutedFrames.Workspace (aw + 1) (2 ^ slots) (2 ^ ticks)

/-- The size of the source, public-key and failure banks is computed
by arithmetic on public register sizes. -/
def workspaceSize (aw slots ticks : ℕ) : ℕ :=
  let A := 2 ^ (aw + 1)
  let S := A * (2 ^ slots * (4 * 2 ^ ticks))
  let K := A * (A * (4 * 2 ^ ticks))
  (S + (K + 2 * S)) + (S + (K + 2 * S))

theorem workspaceSize_card (aw slots ticks : ℕ) :
    Fintype.card (Workspace aw slots ticks) = workspaceSize aw slots ticks := by
  have h (n : ℕ) : Fintype.card (BitVec n) = 2 ^ n := by
    simpa using Fintype.card_congr (Equiv.ofBijective BitVec.toFin
      ⟨BitVec.toFin_injective, fun i => ⟨BitVec.ofFin i, rfl⟩⟩ : BitVec n ≃ Fin (2 ^ n))
  simp [Workspace, RoutedFrames.Workspace, PointRouting.Source, PointRouting.Key,
    workspaceSize, h]

/-- The padding width is executable without an enumerated Fintype. -/
def registerBits (aw slots ticks : ℕ) : ℕ :=
  max 1 (Nat.clog 2 (workspaceSize aw slots ticks))


/-- The literal integer represented by a binary address. -/
def binary (w : ℕ) : BitVec w ≃ Fin (2 ^ w) where
  toFun := BitVec.toFin
  invFun := BitVec.ofFin
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Arithmetic indexing of both routing banks and both signal sectors.
The product codes use their literal bit fields, and the sum codes
translate by the size of the preceding bank. -/
def layout (aw slots ticks : ℕ) : Workspace aw slots ticks ≃ Fin (workspaceSize aw slots ticks) :=
  let t := finProdFinEquiv (m := 4) (n := 2 ^ ticks)
  let keyT := ((binary (aw + 1)).prodCongr t).trans finProdFinEquiv
  let srcT := ((Equiv.refl (Fin (2 ^ slots))).prodCongr t).trans finProdFinEquiv
  let src := ((binary (aw + 1)).prodCongr srcT).trans finProdFinEquiv
  let shared := ((binary (aw + 1)).prodCongr keyT).trans finProdFinEquiv
  let failure := (Qatlib.Foundations.PureStateMath.boolEquivFin2.prodCongr src).trans finProdFinEquiv
  let key := (shared.sumCongr failure).trans finSumFinEquiv
  let bank := (src.sumCongr key).trans finSumFinEquiv
  (bank.sumCongr bank).trans finSumFinEquiv

/-- The layout addresses the zero-padded binary walk register without
an enumerated equivalence or a table of all basis states. -/
def address (aw slots ticks : ℕ) :
    Workspace aw slots ticks ↪ Fin (2 ^ registerBits aw slots ticks) :=
  (layout aw slots ticks).toEmbedding.trans (Fin.castLEEmb (by
    apply (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    exact Nat.pow_le_pow_right (by decide) (le_max_right _ _)))

/-- Embed the walk in the padded binary register before calling SELECT. -/
noncomputable def embedding (aw slots ticks : ℕ) :
    Matrix (Fin (2 ^ registerBits aw slots ticks)) (Workspace aw slots ticks) ℂ :=
  SpectralPadding.inclusion (address aw slots ticks)

/-- The upper-sector success block of the scheduled circuit on the
explicit masked walk. Both the frame and the embedding are derived. -/
noncomputable def idealBlock {aw slots ticks vw : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw) (h : ℝ) (u J : ℕ) :=
  let L := embedding aw slots ticks
  let V := SpectralPadding.extend L (MaskedAccess.walk D b)
  let S := MaskedFrame.signal aw slots ticks
  SignalFilter.compressedSuccess V (L * S * upper) h u J

local instance unitPeriod : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- The actual truncated polynomial is uniformly close to the normalized
inverse projector on every legal point instance with the given promise. -/
theorem uniform_ideal_at_rate {aw slots ticks vw : ℕ} (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (u J : ℕ) (hu : 0 < u) (hr : radius u J ≤ MaskedFrame.scale slots * γ / (2 * Real.pi) / 2) :
    let gap := MaskedFrame.scale slots * γ
    let h := gap / (2 * Real.pi)
    ∀ (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw)
      (A : (BitVec aw → ℂ) ≃ₗ[ℂ] (BitVec aw → ℂ)),
      D.encode = id → (∀ c, D.threshold 0 c = 0) →
      (∀ i j, decodedMatrix D i j ≠ 0 → D.matched i j = true) →
      (decodedMatrix D)ᴴ = decodedMatrix D → ‖decodedMatrix D‖ ≤ 1 →
      (∀ v : EuclideanSpace ℂ (BitVec aw), γ * ‖v‖ ≤ ‖(decodedMatrix D).toEuclideanLin v‖) →
      (∀ x, decodedMatrix D *ᵥ x = A x) →
      let mass := filter h u J 0
      let C := idealBlock D b h u J
      let T := (mass : ℂ) • Postselection.solutionProjector (WindowOnWalk.solution A b)
      1 / 2 ≤ mass ∧ ‖C‖ ≤ 1 ∧ ‖T‖ ≤ 1 ∧ ‖C - T‖ ≤ (1 / 4 : ℝ) ^ J := by
  dsimp only
  intro D b A he hzero hcover hherm hupper hlower hA
  let m := registerBits aw slots ticks
  let α := MaskedFrame.scale slots
  let gap := α * γ
  let h := gap / (2 * Real.pi)
  let L := embedding aw slots ticks
  let V := SpectralPadding.extend L (MaskedAccess.walk D b)
  let S := MaskedFrame.signal aw slots ticks
  let U := MaskedFrame.involution D b
  let H := Sᴴ * U * S
  let hH := MaskedFrame.compression_hermitian D b he hzero hcover hherm
  let eigen := hH.eigenvalues
  let Z := (hH.eigenvectorUnitary : Matrix (BitVec aw ⊕ BitVec aw) (BitVec aw ⊕ BitVec aw) ℂ)
  let B := ActiveFrame.frame (S * Z) (ActiveFrame.complement (S * Z) U eigen)
  let F := ActiveFrame.coordinates Z
  let E := F * (upper : Matrix (BitVec aw ⊕ BitVec aw) (BitVec aw) ℂ)
  obtain ⟨hspec, hB, hBF, hF, hV, hV'⟩ :=
    MaskedFrame.active_walk_data D b he hzero hcover hherm γ hupper hlower
  have hL : Lᴴ * L = 1 := SpectralPadding.inclusion_gram _
  obtain ⟨hlift, hforward, hback⟩ := SpectralPadding.lift_modes L (MaskedAccess.walk D b) B
    (ActiveFrame.labels eigen) hL hB hV hV'
  let eigen' := Sum.elim eigen eigen
  let sgn : (BitVec aw ⊕ BitVec aw) ⊕ (BitVec aw ⊕ BitVec aw) → ℝ := Sum.elim (fun _ => -1) (fun _ => 1)
  have hph : ActiveFrame.labels eigen = fun i => fourier 1 (WindowOnWalk.phase (sgn i) (eigen' i)) := by
    funext i
    cases i <;> rfl
  rw [hph] at hforward
  simp only [hph] at hback
  have hα0 : 0 < α := by unfold α MaskedFrame.scale; positivity
  have hα1 : α < 1 := by
    have hp : (1 : ℝ) ≤ 2 ^ slots := one_le_pow₀ (by norm_num)
    change (4 * (2 : ℝ) ^ slots)⁻¹ < 1
    exact (inv_lt_one₀ (by positivity)).2 (by linarith)
  have hnorm (i : (BitVec aw ⊕ BitVec aw) ⊕ (BitVec aw ⊕ BitVec aw)) :
      |eigen' i| ≤ α ∧ (eigen' i = 0 ∨ gap ≤ |eigen' i|) := by
    cases i <;> exact hspec _
  have hh : 0 < h := by dsimp only [h, gap]; positivity
  have hh' : h ≤ 1 / 2 := by
    change α * γ / (2 * Real.pi) ≤ 1 / 2
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).2
    have hαγ : α * γ ≤ 1 := by
      have he := mul_le_mul_of_nonneg_left hγ1 hα0.le
      linarith
    linarith [Real.two_le_pi]
  have hsep : h + radius u J ≤ gap / Real.pi := by
    have hg : gap / Real.pi = 2 * h := by dsimp only [h]; field_simp
    linarith
  have hE : ‖E‖ ≤ 1 := by
    let T₀ : Matrix (BitVec aw ⊕ BitVec aw) (BitVec aw) ℂ := upper
    have htop : T₀ᴴ * T₀ = 1 := by
      unfold T₀ upper
      rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
      simp
    have hEE : Eᴴ * E = 1 := by
      change (F * T₀)ᴴ * (F * T₀) = 1
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc T₀ᴴ, ← Matrix.mul_assoc Fᴴ, hF, Matrix.one_mul, htop]
    have hn := Matrix.l2_opNorm_conjTranspose_mul_self E
    rw [hEE, norm_one] at hn
    nlinarith [norm_nonneg E]
  have hm : 0 < m := by exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hfin := WindowOnWalk.stopband_operator V (L * B) E eigen' sgn h gap u J hu hm hh hh' hr hsep
    (fun i => (by linarith : -1 ≤ -α).trans (neg_le_of_abs_le (hnorm i).1))
    (fun i => (le_of_abs_le (hnorm i).1).trans hα1.le)
    (fun i => (hnorm i).2) (fun i => by cases i <;> norm_num [sgn]) hlift hE hforward hback
  have htarget : WindowOnWalk.zeroCorner E eigen' =
      Postselection.solutionProjector (WindowOnWalk.solution A b) := by
    change WindowOnWalk.zeroCorner (ActiveFrame.coordinates Z * upper) (Sum.elim eigen eigen) = _
    rw [paired_selector]
    obtain ⟨hq, hqimage, hqfix⟩ := zero_projection H hH
    have hc := (MaskedFrame.walk_in_sector_order D b he hzero hcover hherm).2.2.2.2
    change H = _ at hc
    let Q := ZeroModeMatrix.projector Z eigen
    change H * Q = 0 at hqimage
    change ∀ v, H *ᵥ v = 0 → Q *ᵥ v = v at hqfix
    rw [hc] at hqimage hqfix
    have hn : ((4 : ℂ) * (2 ^ slots : ℕ))⁻¹ ≠ 0 :=
      inv_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))))
    exact upper_solution A b hA _ hn _ hq hqimage hqfix
  have hW : (L * B) * E = L * S * upper := by
    change (L * B) * (F * upper) = _
    rw [← Matrix.mul_assoc, Matrix.mul_assoc L, show B * F = S from hBF]
  have hProj : ‖WindowOnWalk.zeroCorner E eigen'‖ ≤ 1 := by
    have hp := SignalFilter.compressed_diagonal_error E
      (fun i => if eigen' i = 0 then (1 : ℂ) else 0) 0 (by norm_num : (0 : ℝ) ≤ 1) hE
      (fun i => by split <;> simp)
    simpa [WindowOnWalk.zeroCorner] using hp
  rw [htarget] at hProj
  rw [hW, htarget] at hfin
  obtain ⟨hmass, hcn, he⟩ := hfin
  refine ⟨hmass, hcn, ?_, he⟩
  have hmass' : filter h u J 0 ≤ 1 := (pass_stop h hh hh' u J hu hr).2.1
  change ‖(filter h u J 0 : ℂ) • Postselection.solutionProjector (WindowOnWalk.solution A b)‖ ≤ 1
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  exact (mul_le_mul_of_nonneg_right hmass' (norm_nonneg _)).trans (by simpa using hProj)


/-- The actual truncated polynomial is uniformly close to the normalized
inverse projector on every legal point instance with the given promise. -/
theorem uniform_ideal {aw slots ticks vw : ℕ} (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (J : ℕ) :
    let gap := MaskedFrame.scale slots * γ
    let h := gap / (2 * Real.pi)
    let u := FilterParameters.rate h J
    ∀ (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw)
      (A : (BitVec aw → ℂ) ≃ₗ[ℂ] (BitVec aw → ℂ)),
      D.encode = id → (∀ c, D.threshold 0 c = 0) →
      (∀ i j, decodedMatrix D i j ≠ 0 → D.matched i j = true) →
      (decodedMatrix D)ᴴ = decodedMatrix D → ‖decodedMatrix D‖ ≤ 1 →
      (∀ v : EuclideanSpace ℂ (BitVec aw), γ * ‖v‖ ≤ ‖(decodedMatrix D).toEuclideanLin v‖) →
      (∀ x, decodedMatrix D *ᵥ x = A x) →
      let mass := filter h u J 0
      let C := idealBlock D b h u J
      let T := (mass : ℂ) • Postselection.solutionProjector (WindowOnWalk.solution A b)
      1 / 2 ≤ mass ∧ ‖C‖ ≤ 1 ∧ ‖T‖ ≤ 1 ∧ ‖C - T‖ ≤ (1 / 4 : ℝ) ^ J := by
  let h := MaskedFrame.scale slots * γ / (2 * Real.pi)
  have hh : 0 < h := by unfold h MaskedFrame.scale; positivity
  obtain ⟨hu, hr⟩ := FilterParameters.rate_support h hh J
  exact uniform_ideal_at_rate γ hγ0 hγ1 (FilterParameters.rate h J) J hu hr

end QuantumAlgorithmResearch.QlsParallelDepth.SparseRefinement
