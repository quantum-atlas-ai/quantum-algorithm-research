import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryDeflationSweep
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPBoundaryDeflationSweepRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Polynomial

example : ∀ (a : BoundaryReinsertionPacket) (r : GaussianIntegerFraction),
  0<a.denominator → 0<r.denominator → boundaryReinsertionPolynomial a≠0 →
  let out := boundaryDeflationExtract a r
  (∀ z : ℂ, z≠gaussianPointValue r →
    (boundaryReinsertionPolynomial out.residue).rootMultiplicity z=
      (boundaryReinsertionPolynomial a).rootMultiplicity z) ∧
  (∀ s : GaussianIntegerFraction, 0<s.denominator → gaussianPointValue s=gaussianPointValue r →
    let other := boundaryDeflationExtract a s
    other.removed=out.removed ∧
    boundaryReinsertionPolynomial other.residue=boundaryReinsertionPolynomial out.residue)
 := boundary_deflation_preservation_certificate
#print axioms boundary_deflation_preservation_certificate

example : ∀ (a : BoundaryReinsertionPacket) (rs : List GaussianIntegerFraction),
  0<a.denominator → (∀ r∈rs,0<r.denominator) → boundaryReinsertionPolynomial a≠0 →
  let out := boundaryDeflationSweep a rs
  0<out.residue.denominator ∧ boundaryReinsertionPolynomial out.residue≠0 ∧
  (∀ r∈out.roots,r∈rs) ∧
  (∀ r∈rs,(boundaryReinsertionPolynomial out.residue).eval (gaussianPointValue r)≠0) ∧
  boundaryReinsertionPolynomial a=
    boundaryRootProduct (out.roots.map gaussianPointValue)*boundaryReinsertionPolynomial out.residue ∧
  out.roots.length+out.residue.coefficients.length=a.coefficients.length
 := boundary_deflation_sweep_certificate
#print axioms boundary_deflation_sweep_certificate

example : ∀ (a : BoundaryReinsertionPacket) (rs : List GaussianIntegerFraction),
  0<a.denominator → (∀ r∈rs,0<r.denominator) → boundaryReinsertionPolynomial a≠0 →
  let out := boundaryDeflationSweep a rs
  (∀ r∈rs, boundaryRootCount out.roots (gaussianPointValue r)=
    (boundaryReinsertionPolynomial a).rootMultiplicity (gaussianPointValue r)) ∧
  (∀ z : ℂ, (∀ r∈rs,gaussianPointValue r≠z) →
    (boundaryReinsertionPolynomial out.residue).rootMultiplicity z=
      (boundaryReinsertionPolynomial a).rootMultiplicity z) ∧
  boundaryDeflationSweep out.residue rs=⟨out.residue,[]⟩
 := boundary_deflation_sweep_multiplicity_certificate
#print axioms boundary_deflation_sweep_multiplicity_certificate

private def oneRoot : GaussianIntegerFraction := ⟨(1,0),1⟩
private def sameRoot : GaussianIntegerFraction := ⟨(2,0),2⟩
private def nonAxis : GaussianIntegerFraction := ⟨(3,4),5⟩
private def zeroPoint : GaussianIntegerFraction := ⟨(0,0),1⟩
private def packet : BoundaryReinsertionPacket :=
  ⟨20,[(-6,-8),(22,16),(-26,-8),(10,0)]⟩

private theorem strip_one : boundaryDeflationExtract packet oneRoot=
    ⟨⟨20,[(-6,-8),(10,0)]⟩,2,false⟩ := by decide
private theorem skip_duplicate : boundaryDeflationExtract ⟨20,[(-6,-8),(10,0)]⟩ sameRoot=
    ⟨⟨20,[(-6,-8),(10,0)]⟩,0,false⟩ := by decide
private theorem strip_nonaxis : boundaryDeflationExtract ⟨20,[(-6,-8),(10,0)]⟩ nonAxis=
    ⟨⟨100,[(50,0)]⟩,1,false⟩ := by decide

-- Repeated candidate locations do not duplicate already recovered factors.
example : boundaryDeflationSweep packet [oneRoot,sameRoot,nonAxis]=
    ⟨⟨100,[(50,0)]⟩,[oneRoot,oneRoot,nonAxis]⟩ := by
  simp only [boundaryDeflationSweep,strip_one,skip_duplicate,strip_nonaxis,
    List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append]

-- Adding a nonroot candidate neither changes the original polynomial nor invents a factor.
example : boundaryDeflationSweep packet [zeroPoint,oneRoot,sameRoot,nonAxis]=
    ⟨⟨100,[(50,0)]⟩,[oneRoot,oneRoot,nonAxis]⟩ := by
  have hz : boundaryDeflationExtract packet zeroPoint=⟨packet,0,false⟩ := by decide
  simp only [boundaryDeflationSweep,hz,strip_one,skip_duplicate,strip_nonaxis,
    List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append]

-- No proposed multiplicities are read by the program.
example : (boundaryDeflationSweep packet [sameRoot]).roots.length=2 := by decide
example : (boundaryDeflationSweep packet []).residue=packet := rfl

private theorem packet_nonzero : boundaryReinsertionPolynomial packet≠0 := by
  intro hp
  have hz := (boundary_deflation_zero_certificate packet (by decide)).2 hp
  have hf : boundaryDeflationZero packet=false := by decide
  rw [hf] at hz
  cases hz

example : let out := boundaryDeflationSweep packet [oneRoot,sameRoot,nonAxis]
    boundaryDeflationSweep out.residue [oneRoot,sameRoot,nonAxis]=⟨out.residue,[]⟩ := by
  have hD : ∀ r∈[oneRoot,sameRoot,nonAxis],0<r.denominator := by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl <;> decide
  exact (boundary_deflation_sweep_multiplicity_certificate packet _ (by decide) hD packet_nonzero).2.2

-- Feeding the actually recovered table back through R102 reconstructs the same polynomial.
example (a : BoundaryReinsertionPacket) (rs : List GaussianIntegerFraction)
    (ha : 0<a.denominator) (hrs : ∀ r∈rs,0<r.denominator) (hp : boundaryReinsertionPolynomial a≠0) :
    let out := boundaryDeflationSweep a rs
    boundaryReinsertionPolynomial (boundaryReinsertionRun out.residue out.roots).output=
      boundaryReinsertionPolynomial a := by
  have h := boundary_deflation_sweep_certificate a rs ha hrs hp
  have hD : ∀ r∈(boundaryDeflationSweep a rs).roots,0<r.denominator :=
    fun r hr => hrs r (h.2.2.1 r hr)
  have hm := boundary_reinsertion_run_certificate (boundaryDeflationSweep a rs).residue
    (boundaryDeflationSweep a rs).roots hD
  exact hm.2.2.1.trans h.2.2.2.2.1.symm

-- All other complex roots, not just rational candidates, keep their multiplicities.
example (z : ℂ) (hz : z≠gaussianPointValue oneRoot) :
    (boundaryReinsertionPolynomial (boundaryDeflationExtract packet oneRoot).residue).rootMultiplicity z=
      (boundaryReinsertionPolynomial packet).rootMultiplicity z :=
  (boundary_deflation_preservation_certificate packet oneRoot (by decide) (by decide) packet_nonzero).1 z hz

end Qatlib.Tests.QSPBoundaryDeflationSweepRegression
