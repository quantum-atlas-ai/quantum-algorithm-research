module

public import Mathlib.Data.Finset.Basic
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.GroundedResistance
import Mathlib.Tactic.Linarith

/-!

# Energy certificates for nested terminal reductions
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

@[expose] public section

variable {V : Type}

open scoped InnerProductSpace

/-- The grounded Schur form is a minimum over all interior potentials with the terminal
part prescribed. The minimum is attained by the harmonic extension. -/
theorem grounded_schur_minimum {X Y : Type}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (A : X ≃ₗ[ℝ] X) (B : Y →ₗ[ℝ] X) (C : X →ₗ[ℝ] Y) (D : Y →ₗ[ℝ] Y)
    (hA : ∀ u v, ⟪u, A v⟫_ℝ = ⟪A u, v⟫_ℝ)
    (hPos : ∀ u, 0 ≤ ⟪u, A u⟫_ℝ)
    (hBC : ∀ u y, ⟪u, B y⟫_ℝ = ⟪y, C u⟫_ℝ) (y : Y) :
    let q (x : X) := ⟪x, A x⟫_ℝ + 2 * ⟪x, B y⟫_ℝ + ⟪y, D y⟫_ℝ
    let reduced := ⟪y, GluedReadout.schurApply A B C D y⟫_ℝ
    q (-A.symm (B y)) = reduced ∧ ∀ x, reduced ≤ q x := by
  dsimp only
  let z := A.symm (B y)
  have hz : A z = B y := A.apply_symm_apply _
  have hSquare (x : X) :
      ⟪x, A x⟫_ℝ + 2 * ⟪x, B y⟫_ℝ + ⟪y, D y⟫_ℝ =
        ⟪x + z, A (x + z)⟫_ℝ + ⟪y, GluedReadout.schurApply A B C D y⟫_ℝ := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hA z x,
      hz, hBC z y, GluedReadout.schurApply, inner_sub_right]
    have hCross : ⟪B y, x⟫_ℝ = ⟪x, B y⟫_ℝ := real_inner_comm _ _
    rw [hCross, show A.symm (B y) = z from rfl]
    linarith
  refine ⟨?_, fun x => ?_⟩
  · rw [hSquare]
    change ⟪-z + z, A (-z + z)⟫_ℝ + _ = _
    simp
  · rw [hSquare]
    exact le_add_of_nonneg_left (hPos _)

/-- An extension copies every potential on the retained vertices. -/
def ExtendsOn (S : Finset V) (fixed extended : V → ℝ) : Prop :=
  ∀ v ∈ S, extended v = fixed v

/-- A reduced energy attains the minimum input energy with the retained potentials fixed. -/
def ReducesEnergy (S : Finset V) (q r : (V → ℝ) → ℝ) : Prop :=
  ∀ y, (∃ x, ExtendsOn S y x ∧ q x = r y) ∧ ∀ x, ExtendsOn S y x → r y ≤ q x

/-- Eliminating to a nested terminal set agrees with eliminating directly. -/
theorem ReducesEnergy.nested {S T : Finset V} {q r p : (V → ℝ) → ℝ}
    (hTS : T ⊆ S) (hS : ReducesEnergy S q r) (hT : ReducesEnergy T r p) :
    ReducesEnergy T q p := by
  intro y
  obtain ⟨⟨z, hzy, hz⟩, hLower⟩ := hT y
  obtain ⟨⟨x, hxz, hx⟩, _⟩ := hS z
  refine ⟨⟨x, fun v hv => (hxz v (hTS hv)).trans (hzy v hv), hx.trans hz⟩, ?_⟩
  intro w hw
  exact (hLower w hw).trans ((hS w).2 w fun _ _ => rfl)

/-- Sandwiching the input energy sandwiches its reductions to any one common terminal set.
Each inequality is tested at the minimizer on its bounding side. -/
theorem ReducesEnergy.spectral {S : Finset V} {q q' r r' : (V → ℝ) → ℝ} {l u : ℝ}
    (hl : 0 ≤ l)
    (h : ∀ x, l * q x ≤ q' x ∧ q' x ≤ u * q x)
    (hr : ReducesEnergy S q r) (hr' : ReducesEnergy S q' r') (y : V → ℝ) :
    l * r y ≤ r' y ∧ r' y ≤ u * r y := by
  obtain ⟨⟨x, hx, he⟩, hmin⟩ := hr y
  obtain ⟨⟨x', hx', he'⟩, hmin'⟩ := hr' y
  refine ⟨?_, ?_⟩
  · rw [← he']
    exact (mul_le_mul_of_nonneg_left (hmin x' hx') hl).trans (h x').1
  · rw [← he]
    exact (hmin' x hx).trans (h x).2

/-- Adding identical active-edge energy preserves the multiplicative certificate. -/
theorem commonEnergy_spectral {q q' w : (V → ℝ) → ℝ} {l u : ℝ}
    (hl : l ≤ 1) (hu : 1 ≤ u) (hw : ∀ x, 0 ≤ w x)
    (h : ∀ x, l * q x ≤ q' x ∧ q' x ≤ u * q x) (y : V → ℝ) :
    l * (q y + w y) ≤ q' y + w y ∧ q' y + w y ≤ u * (q y + w y) := by
  have hwl := mul_le_mul_of_nonneg_right hl (hw y)
  have hwu := mul_le_mul_of_nonneg_right hu (hw y)
  constructor <;> rw [mul_add]
  · exact add_le_add (h y).1 (by simpa only [one_mul] using hwl)
  · exact add_le_add (h y).2 (by simpa only [one_mul] using hwu)

/-- A layer may reduce the previous sparse energy and then apply its own spectral
approximation. The exact reference reduces the original energy to the same terminals. -/
theorem layeredEnergy_step {S T : Finset V}
    {original exactParent sparseParent exactChild intermediate sparseChild : (V → ℝ) → ℝ}
    {l u a b : ℝ} (hTS : T ⊆ S) (hl : 0 ≤ l) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hP : ReducesEnergy S original exactParent)
    (hI : ReducesEnergy T sparseParent intermediate)
    (hC : ReducesEnergy T exactParent exactChild)
    (hParent : ∀ x, l * exactParent x ≤ sparseParent x ∧ sparseParent x ≤ u * exactParent x)
    (hChild : ∀ x, a * intermediate x ≤ sparseChild x ∧ sparseChild x ≤ b * intermediate x) :
    ReducesEnergy T original exactChild ∧
      ∀ x, (a * l) * exactChild x ≤ sparseChild x ∧ sparseChild x ≤ (b * u) * exactChild x := by
  refine ⟨hP.nested hTS hC, fun x => ?_⟩
  have h := hC.spectral hl hParent hI x
  rw [mul_assoc a l, mul_assoc b u]
  exact ⟨(mul_le_mul_of_nonneg_left h.1 ha).trans (hChild x).1,
    (hChild x).2.trans (mul_le_mul_of_nonneg_left h.2 hb)⟩

/-- For a nested path with one local spectral tolerance, the endpoint distortion is
the product of the layer distortions. The exact endpoint is the direct reduction
of the original graph to the final terminal set. -/
theorem layeredEnergy_through (terminals : ℕ → Finset V)
    (original : (V → ℝ) → ℝ) (reference sparse : ℕ → (V → ℝ) → ℝ)
    {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hRoot : ReducesEnergy (terminals 0) original (reference 0))
    (hZero : sparse 0 = reference 0)
    (hNested : ∀ j, terminals (j + 1) ⊆ terminals j)
    (hReference : ∀ j, ReducesEnergy (terminals (j + 1)) (reference j) (reference (j + 1)))
    (hLocal : ∀ j, ∃ intermediate, ReducesEnergy (terminals (j + 1)) (sparse j) intermediate ∧
      ∀ x, (1 - η) * intermediate x ≤ sparse (j + 1) x ∧
        sparse (j + 1) x ≤ (1 + η) * intermediate x) (d : ℕ) :
    ReducesEnergy (terminals d) original (reference d) ∧
      ∀ x, (1 - η) ^ d * reference d x ≤ sparse d x ∧ sparse d x ≤ (1 + η) ^ d * reference d x := by
  induction d with
  | zero => simp [hRoot, hZero]
  | succ d ih =>
    obtain ⟨_, hMid, hLayer⟩ := hLocal d
    have hLow : 0 ≤ 1 - η := sub_nonneg.mpr hη₁
    have hHigh : 0 ≤ 1 + η := add_nonneg zero_le_one hη
    obtain ⟨hExact, hBound⟩ := layeredEnergy_step (hNested d)
      (pow_nonneg hLow d) hLow hHigh ih.1 hMid (hReference d) ih.2 hLayer
    exact ⟨hExact, fun x => by simpa only [pow_succ'] using hBound x⟩

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
