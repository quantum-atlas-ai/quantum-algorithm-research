import QuantumAlgorithmResearch.CouplingCPCharacterization.GraphModel
set_option backward.isDefEq.respectTransparency false
/-! # Complete unchanged-outside fibres of the original graph source

The finite sums are proof specifications, not an executed enumeration or
configuration lookup. Free fibres contain exactly the three original colours;
blocked legal fibres are singletons. These facts feed the original marginals.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
open scoped BigOperators Classical

/-- Original source support: every other site is unchanged. -/
def sameOutside {n : ℕ} (site : Fin n) (a x : SpinConfig n) : Prop :=
  ∀ u, u ≠ site → a u = x u

instance {n : ℕ} (site : Fin n) (a x : SpinConfig n) : Decidable (sameOutside site a x) :=
  inferInstanceAs (Decidable (∀ u, u ≠ site → a u = x u))

theorem sameOutside_refl {n : ℕ} (site : Fin n) (x : SpinConfig n) : sameOutside site x x := fun _ _ => rfl

theorem sameOutside_symm {n : ℕ} (site : Fin n) (a x : SpinConfig n)
    (h : sameOutside site a x) : sameOutside site x a := fun u hu => (h u hu).symm

theorem sameOutside_update {n : ℕ} (site : Fin n) (x : SpinConfig n) (j : Fin 3) :
    sameOutside site (Function.update x site j) x := by
  intro u hu
  exact Function.update_of_ne hu _ _

theorem sameOutside_eq_update {n : ℕ} (site : Fin n) (a x : SpinConfig n)
    (h : sameOutside site a x) : a = Function.update x site (a site) := by
  funext u
  by_cases hu : u = site
  · subst u
    simp
  · rw [Function.update_of_ne hu, h u hu]

theorem sameOutside_free_iff {n : ℕ} (G : SimpleGraph (Fin n)) (site : Fin n) (a x : SpinConfig n)
    (h : sameOutside site a x) : colouredFree G site a ↔ colouredFree G site x := by
  rw [colouredFree_iff, colouredFree_iff]
  constructor <;> intro hf u hu
  · rw [← h u hu.ne']
    exact hf u hu
  · rw [h u hu.ne']
    exact hf u hu

theorem sameOutside_blocked_iff {n : ℕ} (G : SimpleGraph (Fin n)) (site : Fin n)
    (a x : ColouredConfig G) (hf : ¬ colouredFree G site x.val) :
    sameOutside site a.val x.val ↔ a = x := by
  constructor
  · intro h
    have hfa : ¬ colouredFree G site a.val := fun hh => hf ((sameOutside_free_iff G site _ _ h).mp hh)
    have ha := colouredLegal_blocked_value G site a.val a.property hfa
    have hx := colouredLegal_blocked_value G site x.val x.property hf
    apply Subtype.ext
    rw [sameOutside_eq_update site a.val x.val h, ha, ← hx]
    simp
  · intro h
    subst a
    exact sameOutside_refl site x.val

/-- Sum over the actual legal free fibre, without a supplied cardinality or
surjectivity certificate. This retains arbitrary functions of the full output. -/
theorem sum_sameOutside_free {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (site : Fin n) (x : ColouredConfig G) (hf : colouredFree G site x.val)
    {M : Type*} [AddCommMonoid M] (F : ColouredConfig G → M) :
    (∑ a : ColouredConfig G, if sameOutside site a.val x.val then F a else 0) =
      ∑ j : Fin 3, F (colouredReplace G site x j) := by
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun a _ => a.val site)
  · intro a _
    exact Finset.mem_univ _
  · intro a ha b hb he
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    apply Subtype.ext
    rw [sameOutside_eq_update site a.val x.val ha', sameOutside_eq_update site b.val x.val hb', he]
  · intro j _
    refine ⟨colouredReplace G site x j, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa only [colouredReplace, dif_pos hf] using sameOutside_update site x.val j
    · simp [colouredReplace, hf]
  · intro a ha
    have ha' := (Finset.mem_filter.mp ha).2
    congr 1
    apply Subtype.ext
    simp only [colouredReplace, dif_pos hf]
    exact sameOutside_eq_update site a.val x.val ha'

theorem sum_sameOutside_blocked {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (site : Fin n) (x : ColouredConfig G) (hf : ¬ colouredFree G site x.val)
    {M : Type*} [AddCommMonoid M] (F : ColouredConfig G → M) :
    (∑ a : ColouredConfig G, if sameOutside site a.val x.val then F a else 0) = F x := by
  simp_rw [sameOutside_blocked_iff G site _ x hf]
  simp

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
