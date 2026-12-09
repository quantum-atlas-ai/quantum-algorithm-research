import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurMaterialThreshold
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurMaterialRounding
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurMaterialMean
open Matrix
open ShiftedSchurMaterialThreshold
set_option autoImplicit false

/-- The ACTUAL rationally generated count fits the finite threshold and has
the strict inward error in the real interpretation of the same rational data. -/
theorem count_bounds (ell a sigma : ℚ) (H q : ℕ)
    (hell : 0 < ell) (hlea : ell ≤ a) (has : a ≤ sigma)
    (hH : 2*sigma/ell ≤ (H : ℚ)) :
    count q a sigma (H:ℚ) < 2^q ∧
      0 ≤ (1-(a:ℝ)/(sigma:ℝ))-(1-1/(H:ℝ))*(count q a sigma (H:ℚ):ℝ)/(2:ℝ)^q ∧
      (1-(a:ℝ)/(sigma:ℝ))-(1-1/(H:ℝ))*(count q a sigma (H:ℚ):ℝ)/(2:ℝ)^q <
        (1-1/(H:ℝ))/(2:ℝ)^q := by
  let K := count q a sigma (H:ℚ)
  have h := ShiftedSchurMaterialRounding.rational_floor_bounds ell a sigma H q hell hlea has hH
  have hk : K < 2^q := by
    simpa only [K,count,Nat.cast_pow,Nat.cast_ofNat] using h.2.2.2.1
  have hlo : (0:ℚ) ≤ (1-a/sigma)-(1-1/(H:ℚ))*(K:ℚ)/(2:ℚ)^q := by
    simpa only [K,count,Nat.cast_pow,Nat.cast_ofNat] using h.2.2.2.2.1
  have hhi : (1-a/sigma)-(1-1/(H:ℚ))*(K:ℚ)/(2:ℚ)^q < (1-1/(H:ℚ))/(2:ℚ)^q := by
    simpa only [K,count,Nat.cast_pow,Nat.cast_ofNat] using h.2.2.2.2.2
  refine ⟨hk,?_,?_⟩
  · have hR : (0:ℝ) ≤ (((1-a/sigma)-(1-1/(H:ℚ))*(K:ℚ)/(2:ℚ)^q : ℚ):ℝ) := by
      exact_mod_cast hlo
    push_cast at hR
    exact hR
  · have hR : (((1-a/sigma)-(1-1/(H:ℚ))*(K:ℚ)/(2:ℚ)^q : ℚ):ℝ) <
        (((1-1/(H:ℚ))/(2:ℚ)^q : ℚ):ℝ) := by
      exact_mod_cast hhi
    push_cast at hR
    exact hR

noncomputable def value (n J q : ℕ) (a b sigma : ℚ) (H : ℕ)
    (x : Reg (inputWidth n)) : ℝ :=
  if x (lowWire n) && x (highWire n) then 0 else
    if x (materialWire n J) then (count q b sigma (H:ℚ):ℝ)/(2:ℝ)^q
    else (count q a sigma (H:ℚ):ℝ)/(2:ℝ)^q

theorem selected_mean (n J q : ℕ) (ell a b sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ)) (x : Reg (inputWidth n)) :
    q1ComparisonValue (q+1)
      (selectedWord n J q (count q a sigma (H:ℚ)) (count q b sigma (H:ℚ)) x)=
      value n J q a b sigma H x := by
  have hka := (count_bounds ell a sigma H q hell ha.1 ha.2 hH).1
  have hkb := (count_bounds ell b sigma H q hell hb.1 hb.2 hH).1
  unfold selectedWord value
  split_ifs
  · exact invalid_mean q
  · exact threshold_mean q _ hkb
  · exact threshold_mean q _ hka

theorem produced_mean (n J q : ℕ) (ell a b sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ)) (x : Reg (inputWidth n)) :
    q1ComparisonValue (q+1) (q1ComputedMeanWord (program n J q a b sigma (H:ℚ)) x)=
      value n J q a b sigma H x :=
  (congrArg (q1ComparisonValue (q+1)) (produced_word n J q a b sigma (H:ℚ) x)).trans
    (selected_mean n J q ell a b sigma H hell ha hb hH x)

theorem literal_mean (n J q : ℕ) (hJ : 1 ≤ J) (hJn : J ≤ n)
    (ell a b sigma : ℚ) (H : ℕ) (hell : 0 < ell)
    (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ)) (cell : Reg n) (lo hi : Bool) :
    q1ComparisonValue (q+1)
      (q1ComputedMeanWord (program n J q a b sigma (H:ℚ)) (input n cell lo hi)) =
      if lo && hi then 0 else
      if cell ⟨n-J,by omega⟩ then (count q b sigma (H:ℚ):ℝ)/(2:ℝ)^q
      else (count q a sigma (H:ℚ):ℝ)/(2:ℝ)^q := by
  rw [produced_literal n J q hJ hJn]
  split_ifs
  · exact invalid_mean q
  · exact threshold_mean q _ (count_bounds ell b sigma H q hell hb.1 hb.2 hH).1
  · exact threshold_mean q _ (count_bounds ell a sigma H q hell ha.1 ha.2 hH).1

/-- The successful corner of the SAME paid mean word is the actual inward
material diagonal. Comparison failure work is retained by the full unitary;
this is a corner identity, not a nonunitary whole-state execution claim. -/
theorem corner (n J q : ℕ) (ell a b sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ)) :
    let p := program n J q a b sigma (H:ℚ)
    (q1ComputedMeanFrame p)ᴴ * reflectionProgramMatrix (steps n J q a b sigma (H:ℚ)) *
      q1ComputedMeanFrame p = Matrix.diagonal (fun x => (value n J q a b sigma H x:ℂ)) := by
  have hc := ShiftedSchurMaterialThreshold.corner n J q a b sigma (H:ℚ)
  dsimp only at hc ⊢
  refine hc.trans ?_
  congr 1
  funext x
  exact congrArg (fun r : ℝ => (r:ℂ)) (selected_mean n J q ell a b sigma H hell ha hb hH x)

theorem value_range (n J q : ℕ) (ell a b sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ)) (x : Reg (inputWidth n)) :
    0 ≤ value n J q a b sigma H x ∧ value n J q a b sigma H x < 1 := by
  have hfit (K : ℕ) (hK : K < 2^q) : 0 ≤ (K:ℝ)/(2:ℝ)^q ∧ (K:ℝ)/(2:ℝ)^q < 1 := by
    constructor
    · positivity
    · apply (div_lt_one (by positivity : (0:ℝ) < (2:ℝ)^q)).mpr
      exact_mod_cast hK
  unfold value
  split_ifs
  · norm_num
  · exact hfit _ (count_bounds ell b sigma H q hell hb.1 hb.2 hH).1
  · exact hfit _ (count_bounds ell a sigma H q hell ha.1 ha.2 hH).1

/-- The inward scalar mask retains the EXACT contrast contraction bound.
The H upper bound belongs to later cost analysis, not this scalar guarantee. -/
theorem scaled_value_bounds (n J q : ℕ) (ell a b sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hb : ell ≤ b ∧ b ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ)) (x : Reg (inputWidth n)) :
    0 ≤ (1-1/(H:ℝ))*value n J q a b sigma H x ∧
      (1-1/(H:ℝ))*value n J q a b sigma H x ≤ 1-(ell:ℝ)/(sigma:ℝ) := by
  have hp := ShiftedSchurMaterialRounding.rational_parameters ell a sigma H hell ha.1 ha.2 hH
  have hsigma : (0:ℝ) < (sigma:ℝ) := by exact_mod_cast hp.1
  have hr : (0:ℝ) < 1-1/(H:ℝ) := by
    have hc : (0:ℝ) < ((1-1/(H:ℚ) : ℚ) : ℝ) := by exact_mod_cast hp.2.2.1
    push_cast at hc
    exact hc
  have hls : (ell:ℝ) ≤ (sigma:ℝ) := by exact_mod_cast ha.1.trans ha.2
  have htarget : (0:ℝ) ≤ 1-(ell:ℝ)/(sigma:ℝ) :=
    sub_nonneg.mpr ((div_le_one hsigma).mpr hls)
  have hscaled (c : ℚ) (hc : ell ≤ c ∧ c ≤ sigma) :
      0 ≤ (1-1/(H:ℝ))*((count q c sigma (H:ℚ):ℝ)/(2:ℝ)^q) ∧
        (1-1/(H:ℝ))*((count q c sigma (H:ℚ):ℝ)/(2:ℝ)^q) ≤ 1-(ell:ℝ)/(sigma:ℝ) := by
    have hround := (count_bounds ell c sigma H q hell hc.1 hc.2 hH).2.1
    have hdiv : (ell:ℝ)/(sigma:ℝ) ≤ (c:ℝ)/(sigma:ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hc.1) hsigma.le
    refine ⟨mul_nonneg hr.le (by positivity),?_⟩
    rw [← mul_div_assoc]
    exact (sub_nonneg.mp hround).trans (by linarith only [hdiv])
  unfold value
  split_ifs
  · simpa only [mul_zero] using And.intro (le_refl (0:ℝ)) htarget
  · exact hscaled b hb
  · exact hscaled a ha

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurMaterialMean
