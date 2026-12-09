module

public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeSuzukiPath
public import Qatlib.Foundations.IntervalArith.IntervalOps.RationalIntervalArithmetic
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

@[expose] public section

/-! Executed rational enclosures for the original signed Suzuki paths.
Integer nth roots generate the root brackets. The existing four-corner
interval product propagates them with a linear-in-path-length width bound. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace TrotterLongRangeResearch
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps
open Qatlib.Foundations.IntervalArith.IntervalOps

def suzukiRootFloor (j work : ℕ) : ℕ :=
  Nat.nthRoot (2*j+3) (4*(2^work)^(2*j+3))

def suzukiRootInterval (j work : ℕ) : Interval :=
  ⟨(suzukiRootFloor j work : ℚ)/(2^work : ℕ),
    ((suzukiRootFloor j work : ℚ)+1)/(2^work : ℕ)⟩

def suzukiScaleInterval (j work : ℕ) : Interval :=
  let r := suzukiRootInterval j work
  ⟨1/(4-r.lo),1/(4-r.hi)⟩

def suzukiBranchInterval (j : ℕ) (b : Fin 5) (work : ℕ) : Interval :=
  let a := suzukiScaleInterval j work
  if b = 2 then ⟨1-4*a.hi,1-4*a.lo⟩ else a

def suzukiPathInterval : List (Fin 5) → ℕ → Interval
  | [], _ => ⟨1,1⟩
  | b :: rest, work => mul (suzukiBranchInterval rest.length b work) (suzukiPathInterval rest work)

def suzukiTimeInterval (path : List (Fin 5)) (work : ℕ) (t : ℚ) (r : ℕ) : Interval :=
  mul ⟨t/(2*r),t/(2*r)⟩ (suzukiPathInterval path work)

private theorem root_floor_bounds (j work : ℕ) :
    2^work ≤ suzukiRootFloor j work ∧ suzukiRootFloor j work+1 ≤ 2*(2^work) := by
  have hn : 2*j+3 ≠ 0 := by omega
  constructor
  · apply (Nat.le_nthRoot_iff hn).mpr
    omega
  · have hp : 4 < (2 : ℕ)^(2*j+3) := by
      have h := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (by omega : 3 ≤ 2*j+3)
      norm_num at h
      omega
    have hs : 0 < (2^work : ℕ)^(2*j+3) := by positivity
    have hlt : suzukiRootFloor j work < 2*(2^work) := by
      apply (Nat.nthRoot_lt_iff hn).mpr
      rw [mul_pow]
      exact Nat.mul_lt_mul_of_pos_right hp hs
    omega

/-- The actual integer-root output encloses the true Suzuki root. -/
theorem suzukiRootInterval_spec (j work : ℕ) :
    Valid (suzukiRootInterval j work) ∧
    1 ≤ (suzukiRootInterval j work).lo ∧ (suzukiRootInterval j work).hi ≤ 2 ∧
    width (suzukiRootInterval j work) = unit work ∧
    Contains (suzukiRootInterval j work) ((4 : ℝ)^(1/(2*j+3 : ℝ))) := by
  let n := 2*j+3
  let s := 2^work
  let z := suzukiRootFloor j work
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hs : 0 < s := by dsimp [s]; positivity
  have hsQ : (0 : ℚ) < s := by exact_mod_cast hs
  obtain ⟨hzlo,hzhi⟩ := root_floor_bounds j work
  have hvalid : Valid (suzukiRootInterval j work) := by
    change (z : ℚ)/s ≤ ((z : ℚ)+1)/s
    exact div_le_div_of_nonneg_right (by linarith) hsQ.le
  have hlo : 1 ≤ (suzukiRootInterval j work).lo := by
    change 1 ≤ (z : ℚ)/s
    apply (le_div_iff₀ hsQ).mpr
    simpa only [one_mul] using! (show (s : ℚ) ≤ z from by exact_mod_cast hzlo)
  have hhi : (suzukiRootInterval j work).hi ≤ 2 := by
    change ((z : ℚ)+1)/s ≤ 2
    apply (div_le_iff₀ hsQ).mpr
    exact_mod_cast hzhi
  have hwidth : width (suzukiRootInterval j work) = unit work := by
    dsimp [suzukiRootInterval,width,unit]
    push_cast
    ring
  refine ⟨hvalid,hlo,hhi,hwidth,?_⟩
  have hpow : ((4 : ℝ)^((n : ℝ)⁻¹))^n = 4 :=
    Real.rpow_inv_natCast_pow (by norm_num) hn
  have hroot : 0 ≤ (4 : ℝ)^((n : ℝ)⁻¹) := Real.rpow_nonneg (by norm_num) _
  have hloNat : z^n ≤ 4*s^n := Nat.pow_nthRoot_le (Or.inl hn)
  have hhiNat : 4*s^n < (z+1)^n := Nat.lt_pow_nthRoot_add_one hn _
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hloR : (z : ℝ)^n ≤ 4*(s : ℝ)^n := by exact_mod_cast hloNat
  have hhiR : 4*(s : ℝ)^n ≤ ((z : ℝ)+1)^n := by exact_mod_cast hhiNat.le
  have hl : (z : ℝ)/(s : ℝ) ≤ (4 : ℝ)^((n : ℝ)⁻¹) := by
    apply le_of_pow_le_pow_left₀ hn hroot
    rw [div_pow,hpow]
    exact (div_le_iff₀ (pow_pos hsR _)).mpr hloR
  have hu : (4 : ℝ)^((n : ℝ)⁻¹) ≤ ((z : ℝ)+1)/(s : ℝ) := by
    apply le_of_pow_le_pow_left₀ hn (by positivity)
    rw [div_pow,hpow]
    exact (le_div_iff₀ (pow_pos hsR _)).mpr hhiR
  simpa only [Contains,suzukiRootInterval,Rat.cast_div,Rat.cast_add,Rat.cast_natCast,
    Rat.cast_one,n,s,z,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,one_div] using! And.intro hl hu

private theorem scale_interval_spec (j work : ℕ) :
    Valid (suzukiScaleInterval j work) ∧
    0 ≤ (suzukiScaleInterval j work).lo ∧ (suzukiScaleInterval j work).hi ≤ 1/2 ∧
    4*width (suzukiScaleInterval j work) ≤ unit work ∧
    Contains (suzukiScaleInterval j work) (recursiveSuzukiScale j) := by
  obtain ⟨hv,hl,hu,hw,hc⟩ := suzukiRootInterval_spec j work
  let r := suzukiRootInterval j work
  have hdenlo : (0 : ℚ) < 4-r.lo := by change 0 < 4-(suzukiRootInterval j work).lo; dsimp [Valid] at hv; linarith
  have hdenhi : (0 : ℚ) < 4-r.hi := by change 0 < 4-(suzukiRootInterval j work).hi; linarith
  have hscale : Valid (suzukiScaleInterval j work) := by
    exact one_div_le_one_div_of_le hdenhi (by linarith [show r.lo ≤ r.hi from hv])
  have hnonneg : 0 ≤ (suzukiScaleInterval j work).lo := by
    exact (one_div_pos.mpr hdenlo).le
  have hhalf : (suzukiScaleInterval j work).hi ≤ 1/2 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [show r.hi ≤ 2 from hu])
  have hprod : (4 : ℚ) ≤ (4-r.hi)*(4-r.lo) := by
    have h1 : 2 ≤ 4-r.hi := by dsimp [r]; linarith
    have h2 : 2 ≤ 4-r.lo := by dsimp [r]; dsimp [Valid] at hv; linarith
    nlinarith
  have hid : width (suzukiScaleInterval j work)*((4-r.hi)*(4-r.lo)) = width r := by
    change (1/(4-r.hi)-1/(4-r.lo))*((4-r.hi)*(4-r.lo)) = r.hi-r.lo
    field_simp
    ring
  have hw0 : 0 ≤ width (suzukiScaleInterval j work) := sub_nonneg.mpr hscale
  have hwscale : 4*width (suzukiScaleInterval j work) ≤ unit work := by
    calc
      _ ≤ width (suzukiScaleInterval j work)*((4-r.hi)*(4-r.lo)) :=
        by nlinarith [mul_le_mul_of_nonneg_right hprod hw0]
      _ = unit work := hid.trans hw
  refine ⟨hscale,hnonneg,hhalf,hwscale,?_⟩
  rcases hc with ⟨hcl,hcu⟩
  have hden : (0 : ℝ) < 4-(4 : ℝ)^(1/(2*j+3 : ℝ)) := by
    have huR : ((suzukiRootInterval j work).hi : ℝ) ≤ 2 := by exact_mod_cast hu
    linarith
  have hloR : (0 : ℝ) < 4-(r.lo : ℝ) := by exact_mod_cast hdenlo
  have hhiR : (0 : ℝ) < 4-(r.hi : ℝ) := by exact_mod_cast hdenhi
  constructor
  · change ((1/(4-r.lo) : ℚ) : ℝ) ≤ (4-(4 : ℝ)^(1/(2*j+3 : ℝ)))⁻¹
    push_cast
    simpa only [one_div] using! one_div_le_one_div_of_le hden (sub_le_sub_left hcl 4)
  · change (4-(4 : ℝ)^(1/(2*j+3 : ℝ)))⁻¹ ≤ ((1/(4-r.hi) : ℚ) : ℝ)
    push_cast
    simpa only [one_div] using! one_div_le_one_div_of_le hhiR (sub_le_sub_left hcu 4)

private theorem interval_radius_le_one {a : Interval} (ha : Valid a)
    (hl : -1 ≤ a.lo) (hu : a.hi ≤ 1) : radius a ≤ 1 := by
  apply max_le
  · exact abs_le.mpr ⟨hl,ha.trans hu⟩
  · exact abs_le.mpr ⟨hl.trans ha,hu⟩

theorem suzukiBranchInterval_spec (j : ℕ) (b : Fin 5) (work : ℕ) :
    Valid (suzukiBranchInterval j b work) ∧
    Contains (suzukiBranchInterval j b work) (suzukiBranchCoefficient j b) ∧
    radius (suzukiBranchInterval j b work) ≤ 1 ∧
    width (suzukiBranchInterval j b work) ≤ unit work := by
  obtain ⟨hv,hl,hu,hw,hc⟩ := scale_interval_spec j work
  have hw0 : 0 ≤ width (suzukiScaleInterval j work) := sub_nonneg.mpr hv
  unfold suzukiBranchInterval suzukiBranchCoefficient
  try dsimp only
  split_ifs with hb
  · have hvalid : Valid (⟨1-4*(suzukiScaleInterval j work).hi,
        1-4*(suzukiScaleInterval j work).lo⟩ : Interval) := by
      try dsimp only [Valid]
      try dsimp only [Valid] at hv
      linarith
    refine ⟨hvalid,?_,?_,?_⟩
    · rcases hc with ⟨hcl,hcu⟩
      change ((1-4*(suzukiScaleInterval j work).hi : ℚ) : ℝ) ≤ _ ∧
        _ ≤ ((1-4*(suzukiScaleInterval j work).lo : ℚ) : ℝ)
      push_cast
      constructor <;> linarith
    · apply interval_radius_le_one hvalid <;> try dsimp only <;> linarith
    · change (1-4*(suzukiScaleInterval j work).lo) -
        (1-4*(suzukiScaleInterval j work).hi) ≤ _
      change 4*((suzukiScaleInterval j work).hi-(suzukiScaleInterval j work).lo) ≤ _ at hw
      linarith
  · refine ⟨hv,hc,?_,?_⟩
    · exact interval_radius_le_one hv (by linarith) (by linarith)
    · linarith

private theorem mul_radius_le_one (a b : Interval) (ha : Valid a) (hb : Valid b)
    (hra : radius a ≤ 1) (hrb : radius b ≤ 1) : radius (mul a b) ≤ 1 := by
  have habs (x : ℚ) (hx : |x| ≤ 1) (y : ℚ) (hy : |y| ≤ 1) : -1 ≤ x*y ∧ x*y ≤ 1 := by
    apply abs_le.mp
    rw [abs_mul]
    exact (mul_le_mul hx hy (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
  have hal : |a.lo| ≤ 1 := (le_max_left _ _).trans hra
  have hah : |a.hi| ≤ 1 := (le_max_right _ _).trans hra
  have hbl : |b.lo| ≤ 1 := (le_max_left _ _).trans hrb
  have hbh : |b.hi| ≤ 1 := (le_max_right _ _).trans hrb
  have h00 := habs _ hal _ hbl
  have h01 := habs _ hal _ hbh
  have h10 := habs _ hah _ hbl
  have h11 := habs _ hah _ hbh
  apply interval_radius_le_one (g2 a b ha hb).2.1
  · exact le_min (le_min h00.1 h01.1) (le_min h10.1 h11.1)
  · exact max_le (max_le h00.2 h01.2) (max_le h10.2 h11.2)

/-- Membership and width are conclusions of the generated rational interval. -/
theorem suzukiPathInterval_spec (path : List (Fin 5)) (work : ℕ) :
    Valid (suzukiPathInterval path work) ∧
    Contains (suzukiPathInterval path work) (truePathCoefficient path) ∧
    radius (suzukiPathInterval path work) ≤ 1 ∧
    width (suzukiPathInterval path work) ≤ (path.length : ℚ)*unit work := by
  induction path with
  | nil => norm_num [suzukiPathInterval,truePathCoefficient,Valid,Contains,radius,width]
  | cons b rest ih =>
    obtain ⟨hv,hc,hr,hw⟩ := suzukiBranchInterval_spec rest.length b work
    obtain ⟨htv,htc,htr,htw⟩ := ih
    have hg := g2 (suzukiBranchInterval rest.length b work) (suzukiPathInterval rest work) hv htv
    refine ⟨hg.2.1,(hg.2.2.2.2 _ _ hc htc).2,mul_radius_le_one _ _ hv htv hr htr,?_⟩
    change width (mul _ _) ≤ _
    have hw0 : 0 ≤ width (suzukiBranchInterval rest.length b work) := sub_nonneg.mpr hv
    have htw0 : 0 ≤ width (suzukiPathInterval rest work) := sub_nonneg.mpr htv
    calc
      _ ≤ radius (suzukiBranchInterval rest.length b work)*width (suzukiPathInterval rest work)+
          radius (suzukiPathInterval rest work)*width (suzukiBranchInterval rest.length b work) := hg.2.2.2.1
      _ ≤ width (suzukiPathInterval rest work)+width (suzukiBranchInterval rest.length b work) := by
        exact add_le_add ((mul_le_mul_of_nonneg_right hr htw0).trans_eq (one_mul _))
          ((mul_le_mul_of_nonneg_right htr hw0).trans_eq (one_mul _))
      _ ≤ _ := by simp only [List.length_cons,Nat.cast_add,Nat.cast_one]; linarith

theorem suzukiPathInterval_endpoints (path : List (Fin 5)) (work : ℕ) :
    |(suzukiPathInterval path work).lo| ≤ 1 ∧ |(suzukiPathInterval path work).hi| ≤ 1 := by
  have hr := (suzukiPathInterval_spec path work).2.2.1
  exact ⟨(le_max_left _ _).trans hr,(le_max_right _ _).trans hr⟩

/-- Signed rational half-step time; the enclosure never reduces phases modulo 2π. -/
theorem suzukiTimeInterval_spec (path : List (Fin 5)) (work : ℕ) (t : ℚ) (r : ℕ) :
    Valid (suzukiTimeInterval path work t r) ∧
    Contains (suzukiTimeInterval path work t r)
      (((t/(2*r) : ℚ) : ℝ)*truePathCoefficient path) ∧
    width (suzukiTimeInterval path work t r) ≤ |t/(2*r)| * (path.length : ℚ)*unit work := by
  obtain ⟨hv,hc,_,hw⟩ := suzukiPathInterval_spec path work
  let a : Interval := ⟨t/(2*r),t/(2*r)⟩
  have ha : Valid a := le_rfl
  have hca : Contains a ((t/(2*r) : ℚ) : ℝ) := ⟨le_rfl,le_rfl⟩
  have hg := g2 a (suzukiPathInterval path work) ha hv
  refine ⟨hg.2.1,(hg.2.2.2.2 _ _ hca hc).2,?_⟩
  change width (mul a _) ≤ _
  calc
    _ ≤ radius a*width (suzukiPathInterval path work)+
        radius (suzukiPathInterval path work)*width a := hg.2.2.2.1
    _ = |t/(2*r)| * width (suzukiPathInterval path work) := by simp [a,radius,width]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hw (abs_nonneg (t/(2*r) : ℚ))
      simpa only [mul_assoc] using! h

#print axioms suzukiRootFloor
#print axioms suzukiRootInterval
#print axioms suzukiScaleInterval
#print axioms suzukiBranchInterval
#print axioms suzukiPathInterval
#print axioms suzukiTimeInterval
#print axioms suzukiRootInterval_spec
#print axioms suzukiBranchInterval_spec
#print axioms suzukiPathInterval_spec
#print axioms suzukiPathInterval_endpoints
#print axioms suzukiTimeInterval_spec
end TrotterLongRangeResearch
