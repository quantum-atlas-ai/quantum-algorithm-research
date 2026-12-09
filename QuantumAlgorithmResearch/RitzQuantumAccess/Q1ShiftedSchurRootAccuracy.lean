import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurBracketDecodedRun
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurRootScalar
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurWeightSearch
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurRootAccuracy
open ShiftedSchurBracketStep ShiftedSchurRootScalar
set_option autoImplicit false
attribute [local irreducible] q1ShiftedSchurProducedWeight q1CosWordValue
  ShiftedSchurWeightSearch.program ShiftedSchurWeightPair.program

noncomputable def wrappedSquare (b j : ℕ) : ℝ :=
  (Real.cos (Real.pi*((j % 2^b : ℕ):ℝ)/(2:ℝ)^b))^2

theorem native_sample_cos (b qe j : ℕ) :
    nativeSample b qe j =
      nativeCos b qe ⟨j % 2^b,Nat.mod_lt _ (by positivity)⟩ := by
  unfold nativeSample nativeCos
  rw [q1_cos_word_label]

/-- All-Nat noisy branches of the actual integer predicate. The modulo is
retained here; actual interval geometry removes it at the final endpoints. -/
theorem actual_wrapped_branches (n Q b qe : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l ≠ 0) :
    let qw := Q+2*n+4
    let x := q1NodalGreenInput (2^n) k l (0,e)
    let w0 := q1ShiftedSchurProducedWeight (2^n) (2^n).size qw 0 x
    let w2 := q1ShiftedSchurProducedWeight (2^n) (2^n).size qw 1 x
    let p : ℝ := 2*(w0:ℝ)/(2*(w0:ℝ)+(w2:ℝ))
    0 ≤ p ∧ p ≤ 1 ∧ ∀ j,
      (nativeKeep b qe w0 w2 j=true → p-2*epsilon qe ≤ wrappedSquare b j) ∧
      (nativeKeep b qe w0 w2 j=false → wrappedSquare b j ≤ p+2*epsilon qe) := by
  let qw := Q+2*n+4
  let x := q1NodalGreenInput (2^n) k l (0,e)
  let w0 := q1ShiftedSchurProducedWeight (2^n) (2^n).size qw 0 x
  let w2 := q1ShiftedSchurProducedWeight (2^n) (2^n).size qw 1 x
  let p : ℝ := 2*(w0:ℝ)/(2*(w0:ℝ)+(w2:ℝ))
  have hz := actual_integer_noisy_branches n Q b qe k l e hne
    (⟨0,by positivity⟩ : Fin (2^b))
  change 0 ≤ p ∧ p ≤ 1 ∧ ∀ j,
    (nativeKeep b qe w0 w2 j=true → p-2*epsilon qe ≤ wrappedSquare b j) ∧
    (nativeKeep b qe w0 w2 j=false → wrappedSquare b j ≤ p+2*epsilon qe)
  refine ⟨hz.2.1,hz.2.2.1,?_⟩
  intro j
  have hj := actual_integer_noisy_branches n Q b qe k l e hne
    (⟨j % 2^b,Nat.mod_lt _ (by positivity)⟩ : Fin (2^b))
  have ht := hj.2.2.2.2.1
  have hf := hj.2.2.2.2.2
  rw [←native_sample_cos b qe j] at ht hf
  constructor
  · intro hk
    have htest : (2:ℤ)^(2*qe)*(2*w0) ≤ (nativeSample b qe j)^2*(2*w0+w2) := by
      exact of_decide_eq_true hk
    simpa only [wrappedSquare,Nat.cast_pow,Nat.cast_ofNat] using ht htest
  · intro hk
    have htest : ¬(2:ℤ)^(2*qe)*(2*w0) ≤ (nativeSample b qe j)^2*(2*w0+w2) := by
      exact of_decide_eq_false hk
    simpa only [wrappedSquare,Nat.cast_pow,Nat.cast_ofNat] using hf htest

/-- Decode the actual original-label source and search as a fixed native run.
Zero-round source readback identifies the weights before any search update. -/
theorem actual_decoded_run (N n qw b qe r : ℕ) (hb : 1 ≤ b)
    (x : Reg (q1NodalGreenInputWidth n)) :
    decodedBracket (ShiftedSchurWeightPair.width qw) b
        (ShiftedSchurWeightSearch.result N n qw b qe r x) =
      NoisyBisectionMath.run
        (nativeKeep b qe (q1ShiftedSchurProducedWeight N n qw 0 x)
          (q1ShiftedSchurProducedWeight N n qw 1 x)) r ⟨0,2^(b-1)⟩ := by
  let w := ShiftedSchurWeightPair.width qw
  let y := word (ShiftedSchurWeightPair.program N n qw) x
  let z := initializedFrame w b y
  have hz : ShiftedSchurWeightSearch.result N n qw b qe 0 x = z := by
    simpa only [Nat.iterate] using ShiftedSchurWeightSearch.value N n qw b qe 0 x
  have hw := ShiftedSchurWeightSearch.produced_weights N n qw b qe 0 x
  rw [hz] at hw
  calc
    _ = decodedBracket w b
        (Nat.iterate (ShiftedSchurBracketStep.result w b qe) r z) :=
      congrArg (decodedBracket w b) (ShiftedSchurWeightSearch.value N n qw b qe r x)
    _ = NoisyBisectionMath.run
        (nativeKeep b qe (originalWeight w b z 0) (originalWeight w b z 1))
        r (decodedBracket w b z) := decoded_iterate w b qe r z
    _ = _ := by
      rw [hw.1,hw.2,decoded_initialization w b hb y]

theorem epsilon_fraction (qe : ℕ) : epsilon qe = (13/4:ℝ)/(2:ℝ)^qe := by
  unfold epsilon
  rw [pow_add]
  norm_num
  ring

theorem root_dyadic_budget (t : ℕ) :
    2*epsilon (2*t+8)+Real.pi/(2:ℝ)^(2*t+8) <
      (21/512:ℝ)/(2:ℝ)^(2*t) := by
  rw [epsilon_fraction]
  have hd : (0:ℝ) < (2:ℝ)^(2*t+8) := by positivity
  have hn : 2*(13/4:ℝ)+Real.pi < 21/2 := by
    have hp := Real.pi_lt_four
    linarith
  have h := (div_lt_div_iff_of_pos_right hd).mpr hn
  convert h using 1 <;> simp only [pow_add] <;> norm_num <;> ring

/-- True endpoint invariant and actual integer geometry, without monotone
approximate samples. The conclusion includes the essential positive-angle range. -/
theorem wrapped_cosine_run_error (b : ℕ) (hb : 1 ≤ b) (keep : ℕ → Bool)
    (p eta : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (heta : 0 ≤ eta)
    (htrue : ∀ j, keep j=true → p-eta ≤ wrappedSquare b j)
    (hfalse : ∀ j, keep j=false → wrappedSquare b j ≤ p+eta) :
    let s := NoisyBisectionMath.run keep (b-1) ⟨0,2^(b-1)⟩
    let theta := Real.pi*(s.lo:ℝ)/(2:ℝ)^b
    s.lo ≤ 2^(b-1) ∧ 0 ≤ theta ∧ theta ≤ Real.pi/2 ∧
      |(Real.cos theta)^2-p| ≤ eta+Real.pi/(2:ℝ)^b := by
  let H : ℕ := 2^(b-1)
  let D : ℝ := (2:ℝ)^b
  let s : NoisyBisectionMath.Bracket := NoisyBisectionMath.run keep (b-1) ⟨0,H⟩
  let theta : ℝ := Real.pi*(s.lo:ℝ)/D
  let phi : ℝ := Real.pi*(s.hi:ℝ)/D
  let F : ℕ → ℝ := wrappedSquare b
  have hpow : (2^b:ℕ)=2*H := by
    calc
      (2^b:ℕ)=2^((b-1)+1) := congrArg (fun k:ℕ => (2:ℕ)^k) (by omega)
      _ = 2*H := by rw [pow_succ]; exact Nat.mul_comm _ _
  have hD : D=2*(H:ℝ) := by
    have hc := congrArg (fun k:ℕ => (k:ℝ)) hpow
    simpa only [D,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using hc
  have hDpos : 0 < D := by dsimp only [D]; positivity
  have hHpos : 0 < H := by dsimp only [H]; positivity
  have hHM : H < 2^b := by omega
  have hg := math_run_bounds keep (b-1)
    (⟨0,H⟩ : NoisyBisectionMath.Bracket) (by simp)
  change 0 ≤ s.lo ∧ s.hi ≤ H ∧ s.lo ≤ s.hi at hg
  have hLH : s.lo ≤ H := hg.2.2.trans hg.2.1
  have hLM : s.lo < 2^b := hLH.trans_lt hHM
  have hUM : s.hi < 2^b := hg.2.1.trans_lt hHM
  have hw := NoisyBisectionMath.run_width keep (b-1) 1
    (⟨0,H⟩ : NoisyBisectionMath.Bracket) (by simp) (by simp [H])
  change s.hi-s.lo ≤ 1 at hw
  have hgapNat : s.hi ≤ s.lo+1 := by omega
  have hordR : (s.lo:ℝ) ≤ (s.hi:ℝ) := by exact_mod_cast hg.2.2
  have hgapR : (s.hi:ℝ)-(s.lo:ℝ) ≤ 1 := by
    have hc : (s.hi:ℝ) ≤ (s.lo:ℝ)+1 := by exact_mod_cast hgapNat
    linarith
  have hthetaH : Real.pi*(H:ℝ)/D=Real.pi/2 := by
    apply (div_eq_iff hDpos.ne').mpr
    rw [hD]
    ring
  have hF0 : F 0=1 := by simp [F,wrappedSquare]
  have hFH : F H=0 := by
    dsimp only [F,wrappedSquare]
    rw [Nat.mod_eq_of_lt hHM,hthetaH,Real.cos_pi_div_two]
    norm_num
  have hinv := NoisyBisectionMath.run_invariant keep F p eta htrue hfalse
    (b-1) ⟨0,H⟩ (by rw [hF0]; linarith) (by rw [hFH]; linarith)
  change p-eta ≤ F s.lo ∧ F s.hi ≤ p+eta at hinv
  have hFlo : F s.lo=(Real.cos theta)^2 := by
    dsimp only [F,wrappedSquare,theta]
    rw [Nat.mod_eq_of_lt hLM]
  have hFhi : F s.hi=(Real.cos phi)^2 := by
    dsimp only [F,wrappedSquare,phi]
    rw [Nat.mod_eq_of_lt hUM]
  have hlo : p-eta ≤ (Real.cos theta)^2 := by simpa only [hFlo] using hinv.1
  have hhi : (Real.cos phi)^2 ≤ p+eta := by simpa only [hFhi] using hinv.2
  have ht0 : 0 ≤ theta := by dsimp only [theta]; positivity
  have ht1 : theta ≤ Real.pi/2 := by
    dsimp only [theta]
    apply (div_le_iff₀ hDpos).mpr
    have hLR : (s.lo:ℝ) ≤ (H:ℝ) := by exact_mod_cast hLH
    have hm := mul_le_mul_of_nonneg_left hLR Real.pi_pos.le
    rw [hD]
    nlinarith only [hm]
  have hedge : 0 ≤ Real.pi/D := by positivity
  have hangle : |theta-phi| ≤ Real.pi/D := by
    have heq : theta-phi = -(Real.pi/D*((s.hi:ℝ)-(s.lo:ℝ))) := by
      dsimp only [theta,phi]
      ring
    calc
      |theta-phi|=Real.pi/D*((s.hi:ℝ)-(s.lo:ℝ)) := by
        rw [heq,abs_neg,abs_mul,abs_of_nonneg hedge,abs_of_nonneg (sub_nonneg.mpr hordR)]
      _ ≤ Real.pi/D*1 := mul_le_mul_of_nonneg_left hgapR hedge
      _ = Real.pi/D := mul_one _
  have hnear : |(Real.cos theta)^2-(Real.cos phi)^2| ≤ Real.pi/D :=
    (cosine_square_lipschitz theta phi).trans hangle
  have herr := NoisyBisectionMath.final_endpoint_error p ((Real.cos theta)^2)
    ((Real.cos phi)^2) eta (Real.pi/D) heta hedge hlo hhi hnear
  change s.lo ≤ H ∧ 0 ≤ theta ∧ theta ≤ Real.pi/2 ∧
    |(Real.cos theta)^2-p| ≤ eta+Real.pi/D
  exact ⟨hLH,ht0,ht1,herr⟩

/-- The returned lowerword of the actual original-label source/search is in
the positive-angle range and has the root-probability error bound. No correct
sample, weight, comparison, returned range or probability is supplied. -/
theorem actual_lower_square_error (n Q b qe : ℕ) (hb : 1 ≤ b)
    (k l : Fin (2^n)) (e : Fin 2) (hne : q1AliasIndex (2^n) e l ≠ 0) :
    let qw := Q+2*n+4
    let x := q1NodalGreenInput (2^n) k l (0,e)
    let w0 := q1ShiftedSchurProducedWeight (2^n) (2^n).size qw 0 x
    let w2 := q1ShiftedSchurProducedWeight (2^n) (2^n).size qw 1 x
    let p : ℝ := 2*(w0:ℝ)/(2*(w0:ℝ)+(w2:ℝ))
    let d := decodedBracket (ShiftedSchurWeightPair.width qw) b
      (ShiftedSchurWeightSearch.result (2^n) (2^n).size qw b qe (b-1) x)
    let theta := Real.pi*(d.lo:ℝ)/(2:ℝ)^b
    d.lo ≤ 2^(b-1) ∧ 0 ≤ theta ∧ theta ≤ Real.pi/2 ∧
      |(Real.cos theta)^2-p| ≤ 2*epsilon qe+Real.pi/(2:ℝ)^b := by
  let qw := Q+2*n+4
  let x := q1NodalGreenInput (2^n) k l (0,e)
  let w0 := q1ShiftedSchurProducedWeight (2^n) (2^n).size qw 0 x
  let w2 := q1ShiftedSchurProducedWeight (2^n) (2^n).size qw 1 x
  let p : ℝ := 2*(w0:ℝ)/(2*(w0:ℝ)+(w2:ℝ))
  have ha := actual_wrapped_branches n Q b qe k l e hne
  have hg := wrapped_cosine_run_error b hb (nativeKeep b qe w0 w2) p
    (2*epsilon qe) ha.1 ha.2.1 (by unfold epsilon; positivity)
    (fun j hk => (ha.2.2 j).1 hk) (fun j hk => (ha.2.2 j).2 hk)
  let claim (d : NoisyBisectionMath.Bracket) : Prop :=
    d.lo ≤ 2^(b-1) ∧ 0 ≤ Real.pi*(d.lo:ℝ)/(2:ℝ)^b ∧
      Real.pi*(d.lo:ℝ)/(2:ℝ)^b ≤ Real.pi/2 ∧
      |(Real.cos (Real.pi*(d.lo:ℝ)/(2:ℝ)^b))^2-p| ≤
        2*epsilon qe+Real.pi/(2:ℝ)^b
  have hd := congrArg claim (actual_decoded_run (2^n) (2^n).size qw b qe (b-1) hb x)
  exact hd.mpr hg

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurRootAccuracy
