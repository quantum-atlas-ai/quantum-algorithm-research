module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Finiteness of global real zeros for finite sums of real exponentials.
Coefficients and exponents need not be nonzero or distinct beforehand; the
only hypothesis is one nonzero test value. The complex-coordinate algebra is
included for finite matrix determinants. -/
open Set
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

private theorem finite_zeros_of_deriv_and_witness {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hx : ∃ x, g x ≠ 0) (h : (∃ x, deriv g x ≠ 0) → {t | deriv g t=0}.Finite) :
    {t | g t=0}.Finite := by
  classical
  obtain ⟨x,hx⟩ := hx
  by_cases hd : ∃ x, deriv g x ≠ 0
  · let ds := (h hd).toFinset
    by_contra hn
    obtain ⟨s,hs,hcard⟩ := Set.Infinite.exists_subset_card_eq hn (ds.card+2)
    have hle : s.card ≤ ds.card+1 := Finset.card_le_of_interleaved (fun a ha b hb hab _ => by
      obtain ⟨c,hc,hc'⟩ := exists_deriv_eq_zero hab hg.continuous.continuousOn
        ((hs ha : g a=0).trans (hs hb : g b=0).symm)
      exact ⟨c,(h hd).mem_toFinset.mpr hc',hc⟩)
    omega
  · have he : ∀ u, deriv g u=0 := by simpa using hd
    have hz : {t | g t=0}=∅ := Set.eq_empty_iff_forall_notMem.mpr fun t ht =>
      hx ((is_const_of_deriv_eq_zero hg he x t).trans ht)
    rw [hz]; exact finite_empty

/-- A nonzero real exponential polynomial has only finitely many real zeros,
on the whole real line. The reduction drops a term before applying Rolle. -/
theorem finite_zeros_real_exp_sum {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (h : ∃ x : ℝ, (∑ j ∈ s,a j*Real.exp (b j*x)) ≠ 0) :
    {t : ℝ | (∑ j ∈ s,a j*Real.exp (b j*t))=0}.Finite := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty => simp at h
  | @insert i s hi ih =>
    let G := fun t : ℝ => a i+∑ j ∈ s,a j*Real.exp ((b j-b i)*t)
    have hf (t) : (∑ j ∈ insert i s,a j*Real.exp (b j*t))=Real.exp (b i*t)*G t := by
      rw [Finset.sum_insert hi]
      dsimp only [G]
      rw [mul_add,Finset.mul_sum,mul_comm (Real.exp _) (a i)]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_left_comm,← Real.exp_add,show b i*t+(b j-b i)*t=b j*t by ring]
    have hc : Differentiable ℝ G := by dsimp only [G]; fun_prop
    have hd (t) : deriv G t = ∑ j ∈ s,(a j*(b j-b i))*Real.exp ((b j-b i)*t) := by
      dsimp only [G]
      simp (disch := fun_prop) [deriv_fun_sum,deriv_exp]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hG : ∃ t, G t ≠ 0 := by
      obtain ⟨t,ht⟩ := h
      exact ⟨t,fun he => ht (by rw [hf,he,mul_zero])⟩
    have hn := finite_zeros_of_deriv_and_witness hc hG (fun hder => by
      simpa only [hd] using ih (fun j => a j*(b j-b i)) (fun j => b j-b i)
        (by simpa only [hd] using hder))
    exact hn.subset fun t ht => (mul_eq_zero.mp ((hf t).symm.trans ht)).resolve_left (Real.exp_ne_zero _)

/-- Character sending a real exponent to the scalar function exp(exponent*x). -/
noncomputable def realExpCharacter : Multiplicative ℝ →* (ℝ → ℂ) where
  toFun := fun b t => (Real.exp (b.toAdd*t) : ℂ)
  map_one' := by ext t; simp
  map_mul' := by intro a b; ext t; simp [add_mul,Real.exp_add]

/-- Complex functions that are finite real-exponent exponential sums. -/
noncomputable def realExpPolyAlg : Subalgebra ℂ (ℝ → ℂ) :=
  (AddMonoidAlgebra.lift ℂ (ℝ→ℂ) ℝ realExpCharacter).range

theorem realExpPolyAlg_exp (a : ℝ) : (fun t : ℝ => (Real.exp (a*t) : ℂ)) ∈ realExpPolyAlg := by
  refine ⟨AddMonoidAlgebra.single a 1,?_⟩
  change AddMonoidAlgebra.lift ℂ (ℝ→ℂ) ℝ realExpCharacter (AddMonoidAlgebra.single a 1) = _
  simp only [AddMonoidAlgebra.lift_single,one_smul]
  rfl

/-- A complex exponential polynomial with value 1 at zero has a finite
zero set. No assumptions about real coefficients or conjugation of the basis. -/
theorem realExpPolyAlg_finite_zeros {f : ℝ → ℂ} (hf : f ∈ realExpPolyAlg) (h0 : f 0 = 1) :
    {t | f t = 0}.Finite := by
  classical
  obtain ⟨p,hp⟩ := hf
  change AddMonoidAlgebra.lift ℂ (ℝ→ℂ) ℝ realExpCharacter p = f at hp
  have he (t : ℝ) : (f t).re = ∑ j ∈ p.coeff.support,(p.coeff j).re*Real.exp (j*t) := by
    rw [← hp,AddMonoidAlgebra.lift_apply]
    simp [Finsupp.sum, realExpCharacter, Complex.mul_re, -Complex.ofReal_exp, -Complex.ofReal_mul]
  apply (finite_zeros_real_exp_sum p.coeff.support (fun j => (p.coeff j).re) id
    ⟨0,by simpa only [id_eq,← he,h0,Complex.one_re] using (one_ne_zero : (1:ℝ)≠0)⟩).subset
  intro t ht
  change _ = 0
  simp only [id_eq,← he,show f t=0 from ht,Complex.zero_re]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
