import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryDeflationZero
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ExecutionRemainder
open Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridProgram
set_option backward.isDefEq.respectTransparency false
/-! Repeated exact division recovers, rather than assumes, the multiplicity
at a supplied rational point. Nominal length also covers leading zero words. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

theorem boundary_deflation_loop_nonzero (r : GaussianIntegerFraction) (hr : 0<r.denominator)
    (n : ℕ) (a : BoundaryReinsertionPacket) (ha : 0<a.denominator)
    (hp : boundaryReinsertionPolynomial a≠0) (hn : a.coefficients.length≤n) :
    let out := boundaryDeflationLoop r n a
    out.zeroInput=false ∧ 0<out.residue.denominator ∧
    (boundaryReinsertionPolynomial out.residue).eval (gaussianPointValue r)≠0 ∧
    boundaryReinsertionPolynomial a=(X-C (gaussianPointValue r))^out.removed*
      boundaryReinsertionPolynomial out.residue ∧
    out.removed+out.residue.coefficients.length=a.coefficients.length := by
  induction n generalizing a with
  | zero =>
    have he : a.coefficients=[] := List.length_eq_zero_iff.mp (by omega)
    apply (hp ?_).elim
    simp only [boundaryReinsertionPolynomial,he,boundaryReinsertionCoefficients,mul_zero]
  | succ n ih =>
    let q := boundaryDeflationDivide a r
    have hq := boundary_deflation_divide_certificate a r ha hr
    change q.quotient.denominator=a.denominator*r.denominator^(a.coefficients.length-1) ∧
      q.quotient.coefficients.length=a.coefficients.length-1 ∧ 0<q.quotient.denominator ∧
      boundaryReinsertionPolynomial a=(X-C (gaussianPointValue r))*boundaryReinsertionPolynomial q.quotient+
        C (gaussianPointValue ⟨q.remainder,q.quotient.denominator⟩) ∧
      gaussianPointValue ⟨q.remainder,q.quotient.denominator⟩=
        (boundaryReinsertionPolynomial a).eval (gaussianPointValue r) ∧
      (q.remainder=(0,0) ↔ (boundaryReinsertionPolynomial a).eval (gaussianPointValue r)=0) at hq
    by_cases hc : q.remainder=(0,0) ∧ 1<a.coefficients.length
    · have he : gaussianPointValue ⟨q.remainder,q.quotient.denominator⟩=0 :=
        (boundary_deflation_fraction_zero _ _ hq.2.2.1).2 hc.1
      have hid : boundaryReinsertionPolynomial a=
          (X-C (gaussianPointValue r))*boundaryReinsertionPolynomial q.quotient := by
        simpa only [he,C_0,add_zero] using hq.2.2.2.1
      have hqp : boundaryReinsertionPolynomial q.quotient≠0 := by
        intro hz
        exact hp (hid.trans (by rw [hz,mul_zero]))
      have hqn : q.quotient.coefficients.length≤n := by rw [hq.2.1]; omega
      have ht := ih q.quotient hq.2.2.1 hqp hqn
      let t := boundaryDeflationLoop r n q.quotient
      change t.zeroInput=false ∧ 0<t.residue.denominator ∧
        (boundaryReinsertionPolynomial t.residue).eval (gaussianPointValue r)≠0 ∧
        boundaryReinsertionPolynomial q.quotient=(X-C (gaussianPointValue r))^t.removed*
          boundaryReinsertionPolynomial t.residue ∧
        t.removed+t.residue.coefficients.length=q.quotient.coefficients.length at ht
      have hout : boundaryDeflationLoop r (n+1) a=⟨t.residue,t.removed+1,false⟩ := by
        change (if q.remainder=(0,0) ∧ 1<a.coefficients.length then
          BoundaryDeflationResult.mk t.residue (t.removed+1) false
          else BoundaryDeflationResult.mk a 0 false)=_
        exact if_pos hc
      dsimp only
      rw [hout]
      dsimp only
      refine ⟨rfl,ht.2.1,ht.2.2.1,?_,?_⟩
      · rw [hid,ht.2.2.2.1,pow_succ',mul_assoc]
      · have hl := ht.2.2.2.2
        rw [hq.2.1] at hl
        omega
    · have hnonroot : (boundaryReinsertionPolynomial a).eval (gaussianPointValue r)≠0 := by
        intro hz
        have hrem := hq.2.2.2.2.2.mpr hz
        have hlen : 1<a.coefficients.length := by
          by_contra hle
          have hconst := boundary_deflation_constant a (by omega) (gaussianPointValue r)
          exact hp (hconst.trans (by rw [hz,C_0]))
        exact hc ⟨hrem,hlen⟩
      have hout : boundaryDeflationLoop r (n+1) a=⟨a,0,false⟩ := by
        change (if q.remainder=(0,0) ∧ 1<a.coefficients.length then
          BoundaryDeflationResult.mk (boundaryDeflationLoop r n q.quotient).residue
            ((boundaryDeflationLoop r n q.quotient).removed+1) false
          else BoundaryDeflationResult.mk a 0 false)=_
        exact if_neg hc
      dsimp only
      rw [hout]
      dsimp only
      exact ⟨rfl,ha,hnonroot,by rw [pow_zero,one_mul],by omega⟩

/-- G599: the finite program returns the exact recovered multiplicity and a
remainder that cannot be further divided at this point. -/
theorem boundary_deflation_extract_certificate : ∀ (a : BoundaryReinsertionPacket) (r : GaussianIntegerFraction),
  0<a.denominator → 0<r.denominator →
  let p := boundaryReinsertionPolynomial a
  let v := gaussianPointValue r
  let out := boundaryDeflationExtract a r
  (out.zeroInput=true ↔ p=0) ∧
  (p=0 → out.removed=0 ∧ out.residue=a) ∧
  (p≠0 → 0<out.residue.denominator ∧
    (boundaryReinsertionPolynomial out.residue).eval v≠0 ∧
    p=(X-C v)^out.removed*boundaryReinsertionPolynomial out.residue ∧
    out.removed=p.rootMultiplicity v ∧
    out.removed+out.residue.coefficients.length=a.coefficients.length) := by
  intro a r ha hr
  dsimp only
  by_cases hp : boundaryReinsertionPolynomial a=0
  · have hz := (boundary_deflation_zero_certificate a ha).2 hp
    rw [boundaryDeflationExtract,if_pos hz]
    exact ⟨by simp only [hp],fun _ => ⟨rfl,rfl⟩,fun hn => (hn hp).elim⟩
  · have hz : boundaryDeflationZero a≠true := by
      intro h
      exact hp ((boundary_deflation_zero_certificate a ha).1 h)
    rw [boundaryDeflationExtract,if_neg hz]
    have h := boundary_deflation_loop_nonzero r hr a.coefficients.length a ha hp le_rfl
    let t := boundaryDeflationLoop r a.coefficients.length a
    change t.zeroInput=false ∧ 0<t.residue.denominator ∧
      (boundaryReinsertionPolynomial t.residue).eval (gaussianPointValue r)≠0 ∧
      boundaryReinsertionPolynomial a=(X-C (gaussianPointValue r))^t.removed*
        boundaryReinsertionPolynomial t.residue ∧
      t.removed+t.residue.coefficients.length=a.coefficients.length at h
    refine ⟨by rw [h.1]; simp only [Bool.false_eq_true,hp],fun he => (hp he).elim,fun _ => ?_⟩
    have hres : boundaryReinsertionPolynomial t.residue≠0 := by
      intro he
      apply h.2.2.1
      rw [he,Polynomial.eval_zero]
    have hmult : (boundaryReinsertionPolynomial t.residue).rootMultiplicity (gaussianPointValue r)=0 :=
      rootMultiplicity_eq_zero h.2.2.1
    have hm := rootMultiplicity_mul_X_sub_C_pow
      (a:=gaussianPointValue r) (n:=t.removed) hres
    rw [hmult,zero_add,mul_comm,←h.2.2.2.1] at hm
    exact ⟨h.2.1,h.2.2.1,h.2.2.2.1,hm.symm,h.2.2.2.2⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
