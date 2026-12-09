import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryReinsertionAlgebra
set_option backward.isDefEq.respectTransparency false
/-! Separation-free finite-product perturbation. The argument never divides
by a root factor, so it remains valid at repeated and coincident boundary roots. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

theorem boundary_root_distance_nonneg (ts ss : List ℂ) : 0≤boundaryRootDistance ts ss := by
  induction ts generalizing ss with
  | nil => simp [boundaryRootDistance]
  | cons t ts ih =>
    cases ss with
    | nil => simp [boundaryRootDistance]
    | cons s ss =>
      change 0≤‖s-t‖+boundaryRootDistance ts ss
      exact add_nonneg (norm_nonneg _) (ih ss)

private theorem factor_norm (z s : ℂ) (hz : ‖z‖=1) (hs : ‖s‖=1) : ‖z-s‖≤2 := by
  simpa only [hz,hs,one_add_one_eq_two] using norm_sub_le z s

theorem boundary_root_product_norm (ss : List ℂ) (hs : ∀ s∈ss,‖s‖=1)
    (z : ℂ) (hz : ‖z‖=1) : ‖(boundaryRootProduct ss).eval z‖≤(2:ℝ)^ss.length := by
  induction ss with
  | nil => simp [boundaryRootProduct]
  | cons s ss ih =>
    have hhead := factor_norm z s hz (hs s List.mem_cons_self)
    have htail := ih (fun r hr => hs r (List.mem_cons_of_mem s hr))
    simp only [boundaryRootProduct,eval_mul,eval_sub,eval_X,eval_C,norm_mul,List.length_cons,pow_succ]
    calc
      _ ≤ 2*(2:ℝ)^ss.length := mul_le_mul hhead htail (norm_nonneg _) (by norm_num)
      _ = _ := by ring

theorem boundary_root_product_sq (ss : List ℂ) (hs : ∀ s∈ss,‖s‖=1)
    (z : ℂ) (hz : ‖z‖=1) : ‖(boundaryRootProduct ss).eval z‖^2≤(4:ℝ)^ss.length := by
  calc
    _ ≤ ((2:ℝ)^ss.length)^2 := pow_le_pow_left₀ (norm_nonneg _) (boundary_root_product_norm ss hs z hz) 2
    _ = _ := by simp only [sq,←mul_pow]; norm_num

private theorem factor_sq_error (z t s : ℂ) (hz : ‖z‖=1) (ht : ‖t‖=1) (hs : ‖s‖=1) :
    |‖z-s‖^2-‖z-t‖^2|≤4*‖s-t‖ := by
  have ha := factor_norm z s hz hs
  have hb := factor_norm z t hz ht
  have hd : |‖z-s‖-‖z-t‖|≤‖s-t‖ := by
    apply (abs_norm_sub_norm_le (z-s) (z-t)).trans_eq
    rw [show (z-s)-(z-t)=t-s by ring,norm_sub_rev]
  have hsum : ‖z-s‖+‖z-t‖≤4 := by linarith
  have hn : 0≤‖z-s‖+‖z-t‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    _ = |(‖z-s‖-‖z-t‖)*(‖z-s‖+‖z-t‖)| := by congr 1; ring
    _ = |‖z-s‖-‖z-t‖| *(‖z-s‖+‖z-t‖) := by rw [abs_mul,abs_of_nonneg hn]
    _ ≤ ‖s-t‖*4 := mul_le_mul hd hsum hn (norm_nonneg _)
    _ = _ := by ring

private theorem product_sq_error (ts ss : List ℂ) (hlen : ts.length=ss.length)
    (ht : ∀ r∈ts,‖r‖=1) (hs : ∀ r∈ss,‖r‖=1) (z : ℂ) (hz : ‖z‖=1) :
    |‖(boundaryRootProduct ss).eval z‖^2-‖(boundaryRootProduct ts).eval z‖^2|≤
      (4:ℝ)^ts.length*boundaryRootDistance ts ss := by
  induction ts generalizing ss with
  | nil =>
    have hnil : ss=[] := List.length_eq_zero_iff.mp hlen.symm
    subst ss
    simp [boundaryRootProduct,boundaryRootDistance]
  | cons t ts ih =>
    cases ss with
    | nil => simp at hlen
    | cons s ss =>
      have htail : ts.length=ss.length := Nat.succ.inj hlen
      have htt : ∀ r∈ts,‖r‖=1 := fun r hr => ht r (List.mem_cons_of_mem t hr)
      have hss : ∀ r∈ss,‖r‖=1 := fun r hr => hs r (List.mem_cons_of_mem s hr)
      have hprev := ih ss htail htt hss
      have hroot := factor_sq_error z t s hz (ht t List.mem_cons_self) (hs s List.mem_cons_self)
      have hs0 : 0≤‖z-s‖^2 := sq_nonneg _
      have hs4 : ‖z-s‖^2≤4 := by
        have h := factor_norm z s hz (hs s List.mem_cons_self)
        nlinarith [norm_nonneg (z-s)]
      have ht4 := boundary_root_product_sq ts htt z hz
      have ht0 : 0≤‖(boundaryRootProduct ts).eval z‖^2 := sq_nonneg _
      have hfirst : ‖z-s‖^2*|‖(boundaryRootProduct ss).eval z‖^2-‖(boundaryRootProduct ts).eval z‖^2|≤
          4*((4:ℝ)^ts.length*boundaryRootDistance ts ss) :=
        mul_le_mul hs4 hprev (abs_nonneg _) (by norm_num)
      have hsecond : |‖z-s‖^2-‖z-t‖^2| *‖(boundaryRootProduct ts).eval z‖^2≤
          (4*‖s-t‖)*(4:ℝ)^ts.length :=
        mul_le_mul hroot ht4 ht0 (mul_nonneg (by norm_num) (norm_nonneg _))
      have hid : ‖z-s‖^2*‖(boundaryRootProduct ss).eval z‖^2-
          ‖z-t‖^2*‖(boundaryRootProduct ts).eval z‖^2 =
          ‖z-s‖^2*(‖(boundaryRootProduct ss).eval z‖^2-‖(boundaryRootProduct ts).eval z‖^2)+
          (‖z-s‖^2-‖z-t‖^2)*‖(boundaryRootProduct ts).eval z‖^2 := by ring
      simp only [boundaryRootProduct,eval_mul,eval_sub,eval_X,eval_C,norm_mul,mul_pow]
      rw [hid]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg hs0,abs_mul,abs_of_nonneg ht0]
      apply (add_le_add hfirst hsecond).trans_eq
      change 4*((4:ℝ)^ts.length*boundaryRootDistance ts ss)+(4*‖s-t‖)*(4:ℝ)^ts.length=
        (4:ℝ)^(ts.length+1)*(‖s-t‖+boundaryRootDistance ts ss)
      rw [pow_succ]
      ring

/-- G568: simultaneous root perturbations require no separation or distinctness. -/
theorem boundary_reinsertion_perturbation_certificate : ∀ (ts ss : List ℂ), ts.length=ss.length →
  (∀ r∈ts,‖r‖=1) → (∀ r∈ss,‖r‖=1) →
  ∀ z : ℂ, ‖z‖=1 →
  ‖(boundaryRootProduct ss).eval z‖≤(2:ℝ)^ss.length ∧
  |‖(boundaryRootProduct ss).eval z‖^2-‖(boundaryRootProduct ts).eval z‖^2|≤
    (4:ℝ)^ts.length*boundaryRootDistance ts ss := by
  intro ts ss hlen ht hs z hz
  exact ⟨boundary_root_product_norm ss hs z hz,product_sq_error ts ss hlen ht hs z hz⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
