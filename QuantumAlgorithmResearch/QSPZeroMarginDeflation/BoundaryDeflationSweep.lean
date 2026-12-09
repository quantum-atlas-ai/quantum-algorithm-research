import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryDeflationPreservation
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ExecutionRemainder
open Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridProgram
set_option backward.isDefEq.respectTransparency false
/-! A finite candidate table controls actual exact divisions. Discovered
multiplicities, not supplied multiplicities, build the returned root list. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- G602: the actual sweep removes every candidate root, returns its recovered
factor list and preserves the entire original finite polynomial. -/
theorem boundary_deflation_sweep_certificate : ∀ (a : BoundaryReinsertionPacket) (rs : List GaussianIntegerFraction),
  0<a.denominator → (∀ r∈rs,0<r.denominator) → boundaryReinsertionPolynomial a≠0 →
  let out := boundaryDeflationSweep a rs
  0<out.residue.denominator ∧ boundaryReinsertionPolynomial out.residue≠0 ∧
  (∀ r∈out.roots,r∈rs) ∧
  (∀ r∈rs,(boundaryReinsertionPolynomial out.residue).eval (gaussianPointValue r)≠0) ∧
  boundaryReinsertionPolynomial a=
    boundaryRootProduct (out.roots.map gaussianPointValue)*boundaryReinsertionPolynomial out.residue ∧
  out.roots.length+out.residue.coefficients.length=a.coefficients.length := by
  intro a rs
  induction rs generalizing a with
  | nil =>
    intro ha _ hp
    exact ⟨ha,hp,by simp [boundaryDeflationSweep],by simp,
      by simp [boundaryDeflationSweep,boundaryRootProduct],by simp [boundaryDeflationSweep]⟩
  | cons r rs ih =>
    intro ha hrs hp
    have hr := hrs r List.mem_cons_self
    let h := boundaryDeflationExtract a r
    have hh := (boundary_deflation_extract_certificate a r ha hr).2.2 hp
    have hn : boundaryReinsertionPolynomial h.residue≠0 := by
      intro he
      apply hh.2.1
      rw [he,Polynomial.eval_zero]
    have htail := ih h.residue hh.1 (fun z hz => hrs z (List.mem_cons_of_mem r hz)) hn
    let t := boundaryDeflationSweep h.residue rs
    change 0<t.residue.denominator ∧ boundaryReinsertionPolynomial t.residue≠0 ∧
      (∀ z∈t.roots,z∈rs) ∧
      (∀ z∈rs,(boundaryReinsertionPolynomial t.residue).eval (gaussianPointValue z)≠0) ∧
      boundaryReinsertionPolynomial h.residue=
        boundaryRootProduct (t.roots.map gaussianPointValue)*boundaryReinsertionPolynomial t.residue ∧
      t.roots.length+t.residue.coefficients.length=h.residue.coefficients.length at htail
    change 0<t.residue.denominator ∧ boundaryReinsertionPolynomial t.residue≠0 ∧
      (∀ z∈List.replicate h.removed r++t.roots,z∈r::rs) ∧
      (∀ z∈r::rs,(boundaryReinsertionPolynomial t.residue).eval (gaussianPointValue z)≠0) ∧
      boundaryReinsertionPolynomial a=
        boundaryRootProduct ((List.replicate h.removed r++t.roots).map gaussianPointValue)*
          boundaryReinsertionPolynomial t.residue ∧
      (List.replicate h.removed r++t.roots).length+t.residue.coefficients.length=a.coefficients.length
    refine ⟨htail.1,htail.2.1,?_,?_,?_,?_⟩
    · intro z hz
      rcases List.mem_append.mp hz with hrp | htp
      · have hz' := List.eq_of_mem_replicate hrp
        exact List.mem_cons.mpr (Or.inl hz')
      · exact List.mem_cons_of_mem r (htail.2.2.1 z htp)
    · intro z hz
      rcases List.mem_cons.mp hz with he | ht
      · subst z
        intro hzero
        have hbad : (boundaryReinsertionPolynomial h.residue).eval (gaussianPointValue r)=0 := by
          rw [htail.2.2.2.2.1,Polynomial.eval_mul,hzero,mul_zero]
        exact hh.2.1 hbad
      · exact htail.2.2.2.1 z ht
    · rw [List.map_append,List.map_replicate,boundary_deflation_product_append,
        boundary_deflation_product_replicate,hh.2.2.1,htail.2.2.2.2.1,mul_assoc]
    · simp only [List.length_append,List.length_replicate]
      have hlen := hh.2.2.2.2
      change h.removed+h.residue.coefficients.length=a.coefficients.length at hlen
      have htl := htail.2.2.2.2.2
      omega

theorem boundary_deflation_sweep_nonroots (a : BoundaryReinsertionPacket) (rs : List GaussianIntegerFraction)
    (ha : 0<a.denominator) (hrs : ∀ r∈rs,0<r.denominator)
    (hn : ∀ r∈rs,(boundaryReinsertionPolynomial a).eval (gaussianPointValue r)≠0) :
    boundaryDeflationSweep a rs=⟨a,[]⟩ := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have he := boundary_deflation_extract_nonroot a r ha (hrs r List.mem_cons_self) (hn r List.mem_cons_self)
    have ht := ih (fun z hz => hrs z (List.mem_cons_of_mem r hz))
      (fun z hz => hn z (List.mem_cons_of_mem r hz))
    simp only [boundaryDeflationSweep,he,List.replicate_zero,List.nil_append]
    exact ht

private theorem root_product_nonroot (rs : List GaussianIntegerFraction) (z : ℂ)
    (h : ∀ r∈rs,gaussianPointValue r≠z) :
    (boundaryRootProduct (rs.map gaussianPointValue)).eval z≠0 := by
  induction rs with
  | nil => simp [boundaryRootProduct]
  | cons r rs ih =>
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem r hx))
    simp only [List.map_cons,boundaryRootProduct,Polynomial.eval_mul,Polynomial.eval_sub,
      Polynomial.eval_X,Polynomial.eval_C]
    exact mul_ne_zero (sub_ne_zero.mpr (h r List.mem_cons_self).symm) ht

/-- G603: the actual discovered counts are original multiplicities, roots
outside the candidate list are untouched, and a repeated sweep does nothing. -/
theorem boundary_deflation_sweep_multiplicity_certificate : ∀ (a : BoundaryReinsertionPacket) (rs : List GaussianIntegerFraction),
  0<a.denominator → (∀ r∈rs,0<r.denominator) → boundaryReinsertionPolynomial a≠0 →
  let out := boundaryDeflationSweep a rs
  (∀ r∈rs, boundaryRootCount out.roots (gaussianPointValue r)=
    (boundaryReinsertionPolynomial a).rootMultiplicity (gaussianPointValue r)) ∧
  (∀ z : ℂ, (∀ r∈rs,gaussianPointValue r≠z) →
    (boundaryReinsertionPolynomial out.residue).rootMultiplicity z=
      (boundaryReinsertionPolynomial a).rootMultiplicity z) ∧
  boundaryDeflationSweep out.residue rs=⟨out.residue,[]⟩ := by
  intro a rs ha hrs hp
  let out := boundaryDeflationSweep a rs
  have h := boundary_deflation_sweep_certificate a rs ha hrs hp
  have he : boundaryReinsertionPolynomial a=
      boundaryRootProduct (out.roots.map gaussianPointValue)*boundaryReinsertionPolynomial out.residue := h.2.2.2.2.1
  have hmul : boundaryRootProduct (out.roots.map gaussianPointValue)*boundaryReinsertionPolynomial out.residue≠0 := by
    rw [←he]
    exact hp
  refine ⟨?_,?_,boundary_deflation_sweep_nonroots out.residue rs h.1 hrs h.2.2.2.1⟩
  · intro r hr
    have hm := rootMultiplicity_eq_zero (h.2.2.2.1 r hr)
    rw [he,rootMultiplicity_mul hmul,hm,Nat.add_zero,boundary_root_product_multiplicity]
    rfl
  · intro z hz
    have hn := root_product_nonroot out.roots z (fun r hr => hz r (h.2.2.1 r hr))
    rw [he,rootMultiplicity_mul hmul,rootMultiplicity_eq_zero hn,Nat.zero_add]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
