import QuantumAlgorithmResearch.QuantumMaxCutConstructive.IncidentProjectorCompression
set_option backward.isDefEq.respectTransparency false
/-!
# Singlet projector geometry for simple indexed edges

The conflict relation excludes the diagonal and records endpoint intersection.
Unoriented edge injectivity is explicit: parallel or reversed copies of an edge
do not satisfy the quarter-compression law. These lemmas connect actual qubit
operators to the hypotheses of the general matching spectral argument.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open PhysicalGlobalState TriangleSpectralBound StarBoundsAndGramRounding
open IncidentProjectorCompression

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.SimpleGraphProjectorGeometry

/-- Distinct edge indices conflict when at least one endpoint is shared. -/
def EdgeAdjacent {E V : Type*} (src dst : E → V) (e f : E) : Prop :=
  e ≠ f ∧ (src e = src f ∨ src e = dst f ∨ dst e = src f ∨ dst e = dst f)

instance {E V : Type*} [DecidableEq E] [DecidableEq V] (src dst : E → V) :
    DecidableRel (EdgeAdjacent src dst) := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

theorem edgeAdjacent_irrefl {E V : Type*} (src dst : E → V) :
    ∀ e, ¬ EdgeAdjacent src dst e e := by
  intro e h
  exact h.1 rfl

theorem edgeAdjacent_symm {E V : Type*} (src dst : E → V) :
    Symmetric (EdgeAdjacent src dst) := by
  intro e f ⟨hne, h⟩
  refine ⟨hne.symm, ?_⟩
  rcases h with h | h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Or.inr h.symm))

/-- A physical singlet edge is positive semidefinite in any ambient qubit space. -/
theorem singletProjector_posSemidef
    {V : Type*} [DecidableEq V] [Fintype V] (u v : V) (huv : u ≠ v) :
    (embedTwoQubit u v qmcEdgeTerm).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (embedTwoQubit u v qmcEdgeTerm)
  simpa only [(embedTwoQubit_qmcEdgeTerm_isHermitian u v huv).eq,
    embedTwoQubit_qmcEdgeTerm_idem u v huv] using h

/-- Singlet projectors on disjoint endpoint pairs commute. -/
theorem disjointSingletProjectors_commute
    {V : Type*} [DecidableEq V] [Fintype V]
    (u v a b : V) (huv : u ≠ v) (hab : a ≠ b)
    (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b) :
    embedTwoQubit u v qmcEdgeTerm * embedTwoQubit a b qmcEdgeTerm =
      embedTwoQubit a b qmcEdgeTerm * embedTwoQubit u v qmcEdgeTerm := by
  have hswap : Equiv.swap u v * Equiv.swap a b = Equiv.swap a b * Equiv.swap u v := by
    simpa only [Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne hua hub,
      Equiv.swap_apply_of_ne_of_ne hva hvb] using
      Equiv.swap_mul_eq_mul_swap (Equiv.swap a b) u v
  have hcomm : qubitPermMatrix (Equiv.swap u v) * qubitPermMatrix (Equiv.swap a b) =
      qubitPermMatrix (Equiv.swap a b) * qubitPermMatrix (Equiv.swap u v) := by
    simpa only [qubitPermMatrix_mul] using congrArg qubitPermMatrix hswap
  rw [embedTwoQubit_qmcEdgeTerm u v huv, embedTwoQubit_qmcEdgeTerm a b hab]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  simp only [sub_mul, mul_sub, one_mul, mul_one]
  rw [hcomm]
  abel

/-- In a simple indexed graph, conflicting edges satisfy the physical
quarter-compression law, in all four possible endpoint orientations. -/
theorem adjacentSingletProjectors_compress
    {E V : Type*} [DecidableEq V] [Fintype V]
    (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (e f : E) (h : EdgeAdjacent src dst e f) :
    embedTwoQubit (src e) (dst e) qmcEdgeTerm *
        embedTwoQubit (src f) (dst f) qmcEdgeTerm *
        embedTwoQubit (src e) (dst e) qmcEdgeTerm =
      (1 / 4 : ℂ) • embedTwoQubit (src e) (dst e) qmcEdgeTerm := by
  rcases h with ⟨hef, h | h | h | h⟩
  · have hother : dst e ≠ dst f := fun hd => hef (hsimple e f (Or.inl ⟨h, hd⟩))
    simpa only [← h] using embedTwoQubit_qmcEdgeTerm_compress_shared
      (src e) (dst e) (dst f) (hne e) hother (by simpa only [h] using hne f)
  · have hother : dst e ≠ src f := fun hd => hef (hsimple e f (Or.inr ⟨h, hd⟩))
    rw [← embedTwoQubit_qmcEdgeTerm_symm (src f) (dst f) (hne f)]
    simpa only [← h] using embedTwoQubit_qmcEdgeTerm_compress_shared
      (src e) (dst e) (src f) (hne e) hother (by simpa only [h] using (hne f).symm)
  · have hother : src e ≠ dst f := fun hs => hef (hsimple e f (Or.inr ⟨hs, h⟩))
    rw [← embedTwoQubit_qmcEdgeTerm_symm (src e) (dst e) (hne e)]
    simpa only [← h] using embedTwoQubit_qmcEdgeTerm_compress_shared
      (dst e) (src e) (dst f) (hne e).symm hother (by simpa only [h] using hne f)
  · have hother : src e ≠ src f := fun hs => hef (hsimple e f (Or.inl ⟨hs, h⟩))
    rw [← embedTwoQubit_qmcEdgeTerm_symm (src e) (dst e) (hne e),
      ← embedTwoQubit_qmcEdgeTerm_symm (src f) (dst f) (hne f)]
    simpa only [← h] using embedTwoQubit_qmcEdgeTerm_compress_shared
      (dst e) (src e) (src f) (hne e).symm hother
      (by simpa only [h] using (hne f).symm)

/-- Distinct nonconflicting graph edges give commuting physical projectors. -/
theorem nonadjacentSingletProjectors_commute
    {E V : Type*} [DecidableEq V] [Fintype V]
    (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (e f : E) (hef : e ≠ f) (h : ¬ EdgeAdjacent src dst e f) :
    embedTwoQubit (src e) (dst e) qmcEdgeTerm *
        embedTwoQubit (src f) (dst f) qmcEdgeTerm =
      embedTwoQubit (src f) (dst f) qmcEdgeTerm *
        embedTwoQubit (src e) (dst e) qmcEdgeTerm := by
  apply disjointSingletProjectors_commute _ _ _ _ (hne e) (hne f)
  · exact fun hh => h ⟨hef, Or.inl hh⟩
  · exact fun hh => h ⟨hef, Or.inr (Or.inl hh)⟩
  · exact fun hh => h ⟨hef, Or.inr (Or.inr (Or.inl hh))⟩
  · exact fun hh => h ⟨hef, Or.inr (Or.inr (Or.inr hh))⟩

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.SimpleGraphProjectorGeometry
