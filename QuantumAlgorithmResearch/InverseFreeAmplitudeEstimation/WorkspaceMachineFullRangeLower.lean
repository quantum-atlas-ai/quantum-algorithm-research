import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.WorkspaceMachineLower
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonAllRankLower
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonGapParameter
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
# Full-range lower bound for actual growing-workspace native executions

Each seed may start in its own workspace and density. Known rectangular CP
instruments may change that workspace without a global width bound. The oracle
remains the same ordinary forward data matrix at every width. Complementary
reports are transported directly on actual positive native traces and each
seed's own infinite halt supremum. No fixed-space simulation of an infinite
machine, common stopping time, or per-seed query bound is assumed.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical ComplexOrder ENNReal Matrix.Norms.L2Operator

private theorem workspace_complement_sum_map_mono {A : Type*} (xs : List A) (f g : A → ℝ)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

private theorem workspace_complement_halt_event_mono {d k : ℕ} {C : ℕ → Type*}
    (M : WorkspaceMachine d C) (U : Operator d) (T : ℕ) (c : C k) (rho : Operator (d*k))
    (hrho : rho.PosSemidef) (E F : (l : ℕ) → C l → Bool → List (ℕ×ℕ) → Bool)
    (hEF : ∀ l e b rec, E l e b rec = true → F l e b rec = true) :
    workspaceMachineHaltMass M U T c rho E ≤ workspaceMachineHaltMass M U T c rho F := by
  unfold workspaceMachineHaltMass
  apply workspace_complement_sum_map_mono
  intro t ht
  have hn : 0 ≤ workspaceMass t.toWorkspaceTrace :=
    (RCLike.nonneg_iff.mp
      (workspaceMachineTraces_posSemidef M U T c rho hrho t ht).trace_nonneg).1
  by_cases hh : t.halted = true
  · by_cases he : E t.width t.control t.accepted t.outcomes = true
    · have hf := hEF t.width t.control t.accepted t.outcomes he
      simp [hh, he, hf]
    · by_cases hf : F t.width t.control t.accepted t.outcomes = true
      · simpa [hh, he, hf] using hn
      · simp [hh, he, hf]
  · simp [hh]

private theorem workspace_complement_seed_infinite_event_mono {d r : ℕ} {C : ℕ → Type*}
    (p : FinDist (Fin r)) (M : Fin r → WorkspaceMachine d C) (U : Operator d)
    (k : Fin r → ℕ) (c : (j : Fin r) → C (k j))
    (rho : (j : Fin r) → Operator (d*k j)) (hrho : ∀ j, (rho j).PosSemidef)
    (E F : Fin r → (l : ℕ) → C l → Bool → List (ℕ×ℕ) → Bool)
    (hEF : ∀ j l e b rec, E j l e b rec = true → F j l e b rec = true) :
    workspaceMachineSeedInfiniteHaltMass p M U k c rho E ≤
      workspaceMachineSeedInfiniteHaltMass p M U k c rho F := by
  unfold workspaceMachineSeedInfiniteHaltMass
  apply Finset.sum_le_sum
  intro j _
  have h : workspaceMachineInfiniteHaltMass (M j) U (c j) (rho j) (E j) ≤
      workspaceMachineInfiniteHaltMass (M j) U (c j) (rho j) (F j) := by
    unfold workspaceMachineInfiniteHaltMass
    apply iSup_mono
    intro T
    apply ENNReal.ofReal_le_ofReal
    exact workspace_complement_halt_event_mono (M j) U T (c j) (rho j) (hrho j)
      (E j) (F j) (hEF j)
  exact mul_le_mul_right h _

private theorem workspace_complement_success_transport {d r : ℕ} {C : ℕ → Type*}
    (Pi : Operator d) (hPi : IsOrthogonalProjector Pi)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (alpha beta epsilon : ℝ) (prob : ℝ≥0∞)
    (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1) (he : 0 ≤ epsilon)
    (k : Fin r → ℕ) (p : FinDist (Fin r)) (M : Fin r → WorkspaceMachine d C)
    (c : (j : Fin r) → C (k j)) (rho : (j : Fin r) → Operator (d*k j))
    (hrho : ∀ j, (rho j).PosSemidef)
    (decode : Fin r → (l : ℕ) → C l → Bool → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      prob ≤ workspaceMachineSeedInfiniteHaltMass p M U k c rho
        (fun j l e b rec => decide (|decode j l e b rec-poissonBlockAmplitude Pi v U| ≤ epsilon))) :
    ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      Real.sqrt (1-beta^2) ≤ poissonBlockAmplitude (1-Pi) v U →
      poissonBlockAmplitude (1-Pi) v U ≤ Real.sqrt (1-alpha^2) →
      prob ≤ workspaceMachineSeedInfiniteHaltMass p M U k c rho
        (fun j l e b rec => decide
          (|poissonComplementReport alpha beta (decode j l e b rec)-
            poissonBlockAmplitude (1-Pi) v U| ≤ (beta/Real.sqrt (1-beta^2))*epsilon)) := by
  intro U hU hl hh
  obtain ⟨halpha,hbeta⟩ := poisson_complement_promise Pi U hPi hU v hv
    alpha beta ha hab hb hl hh
  apply (hsuccess U hU halpha hbeta).trans
  apply workspace_complement_seed_infinite_event_mono p M U k c rho hrho
  intro j l e b rec ht
  apply decide_eq_true
  rw [poisson_complement_amplitude Pi U hPi hU v hv]
  exact poisson_complement_report_error alpha beta (poissonBlockAmplitude Pi v U)
    (decode j l e b rec) epsilon ha hab hb halpha hbeta he (of_decide_eq_true ht)

private theorem native_min_scaled_lower (a b n r : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 ≤ n) (hr : 0 ≤ r) :
    min a b * min n r ≤ min (a*r) (b*n) := by
  exact le_min (mul_le_mul (min_le_left a b) (min_le_right n r)
    (le_min hn hr) ha) (mul_le_mul (min_le_right a b) (min_le_left n r)
      (le_min hn hr) hb)

private theorem native_nullity_scaled {d r : ℕ} {C : ℕ → Type*}
    (Pi : Operator d) (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : Fin r → ℕ)
    (p : FinDist (Fin r)) (Mmachine : Fin r → WorkspaceMachine d C)
    (hM : ∀ j, workspaceMachineWellFormed (Mmachine j)) (c0 : (j : Fin r) → C (k j))
    (sigma : (j : Fin r) → Operator (d*k j)) (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → (l : ℕ) → C l → Bool → List (ℕ×ℕ) → ℝ) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      ENNReal.ofReal (2/3:ℝ) ≤ workspaceMachineSeedInfiniteHaltMass p Mmachine
        U k c0 sigma
        (fun j l e z rec => decide (|decode j l e z rec-poissonBlockAmplitude Pi v U| ≤ epsilon)))
    (hQ : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      workspaceMachineSeedInfiniteExpectedQueries p Mmachine U k c0 sigma ≤
        ENNReal.ofReal Q) :
    (poissonRankOneLowerConstant alpha beta/4) *
      min (((d-Matrix.rank Pi:ℕ):ℝ)+1) (1/epsilon^2) ≤ 24*Q := by
  let n := d-Matrix.rank Pi
  obtain ⟨nn,rr,e,W,hnn,_hW,_hPW,hd,hrank⟩ :=
    poisson_projector_block_basis Pi hPi h0 h1 0 (by norm_num) (by norm_num)
  have hn : 0 < n := by dsimp [n]; omega
  let q := 1-(alpha+beta)/2
  let w := beta-alpha
  let M := 2400*q^2/w^2
  let A := (25/1296:ℝ)*min (q^2/4) (1/384)
  let c := min A (1/(1+M))
  let r := 1/epsilon^2
  have hq : 0 < q := by dsimp [q]; linarith
  have hw : 0 < w := by dsimp [w]; linarith
  have hMnonneg : 0 ≤ M := by dsimp [M]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hc : 0 ≤ c := by dsimp [c,A]; positivity
  have hmiddle : (c/4)*min (n:ℝ) r ≤ (24*Q) := by
    by_cases hlarge : M ≤ (n:ℝ)
    · have hw5 : epsilon ≤ w/5 := by dsimp [w]; linarith
      have hwq : w < 2*q := by dsimp [w,q]; linarith
      have hnreal : 0 < (n:ℝ) :=
        (show 0 < M by dsimp [M]; positivity).trans_le hlarge
      have hnpos : 0 < n := Nat.cast_pos.mp hnreal
      have hp := poisson_gap_parameter_valid n hnpos q w epsilon hq hw hwq he hw5 hlarge
      let rho := poissonGapParameter n q epsilon
      have hbnd := workspace_machine_expected_poisson_lower Pi hPi h0 h1
        alpha beta epsilon rho ha hab hb he hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
        v hv k p Mmachine hM c0 sigma hsigma decode Q hQ0 hsuccess hQ
      have hlower : (25:ℝ)/(5184*rho^2) ≤ 24*Q := by
        calc
          _ = (25/5184:ℝ)*(1/rho^2) := by ring
          _ ≤ (24*((2*(5/8:ℝ)*(23/24)-1)^2/96))*(1/rho^2) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = 24*((2*(5/8:ℝ)*(23/24)-1)^2/(96*rho^2)) := by ring
          _ ≤ 24*Q := mul_le_mul_of_nonneg_left hbnd (by norm_num)
      have hi := poisson_gap_parameter_inverse n hnpos q epsilon hq he
      have hl : (25/5184:ℝ)*min (q^2/(4*epsilon^2)) ((n:ℝ)/384) ≤ 24*Q := by
        calc
          _ = (25/5184:ℝ)*(1/rho^2) := by rw [hi]
          _ = (25:ℝ)/(5184*rho^2) := by ring
          _ ≤ 24*Q := hlower
      have hs := native_min_scaled_lower (q^2/4) (1/384) (n:ℝ) r
        (by positivity) (by positivity) (Nat.cast_nonneg n) hr
      have heq : min (q^2/4*r) ((1/384)*(n:ℝ)) =
          min (q^2/(4*epsilon^2)) ((n:ℝ)/384) := by
        dsimp [r]
        congr 1 <;> ring
      rw [heq] at hs
      calc
        _ ≤ (A/4)*min (n:ℝ) r := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (min_le_left A _) (by norm_num))
          (le_min (Nat.cast_nonneg n) hr)
        _ ≤ (25/5184:ℝ)*min (q^2/(4*epsilon^2)) ((n:ℝ)/384) := by
          calc
            _ = (25/5184:ℝ)*(min (q^2/4) (1/384)*min (n:ℝ) r) := by
              dsimp only [A]
              ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hs
              (by norm_num : (0:ℝ) ≤ 25/5184)
        _ ≤ 24*Q := hl
    · have hprecision := workspace_machine_expected_precision_lower
        Pi hPi h0 h1 alpha beta epsilon ha hab hb he hew v hv k p Mmachine hM c0
        sigma hsigma decode Q hQ0 hsuccess hQ
      have hpositiveR : (1:ℝ) ≤ 24*Q := by
        have hx := (le_max_right ((1-beta)/(12*epsilon)) (1/6:ℝ)).trans hprecision
        linarith
      have hsmallCoefficient : c/4 ≤ 1/(1+M) := by
        have hcB : c ≤ 1/(1+M) := min_le_right A _
        linarith
      calc
        _ ≤ (1/(1+M))*(n:ℝ) :=
          mul_le_mul hsmallCoefficient (min_le_left (n:ℝ) r)
            (le_min (Nat.cast_nonneg n) hr) (by positivity)
        _ ≤ 1 := by
          rw [one_div, inv_mul_eq_div]
          apply (div_le_iff₀ (by positivity : 0 < 1+M)).2
          simp only [one_mul]
          have hsmall : (n:ℝ) < M := lt_of_not_ge hlarge
          linarith
        _ ≤ 24*Q := hpositiveR
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hhalf : min (n+1:ℝ) r / 2 ≤ min (n:ℝ) r := by
    apply le_min
    · have h := min_le_left (n+1:ℝ) r
      linarith
    · have h := min_le_right (n+1:ℝ) r
      linarith
  calc
    _ = (c/4)*(min (n+1:ℝ) r/2) := by
      dsimp only [poissonRankOneLowerConstant,c,A,M,q,w,r,n]
      ring
    _ ≤ (c/4)*min (n:ℝ) r :=
      mul_le_mul_of_nonneg_left hhalf (by positivity)
    _ ≤ 24*Q := hmiddle

private theorem native_half_min_le (d n x : ℝ) (hd : d/2 ≤ n) (hx : 0 ≤ x) :
    min d x/2 ≤ min n x := by
  apply le_min
  · have h := min_le_left d x
    linarith
  · have h := min_le_right d x
    linarith

private theorem native_complement_scale_min (d epsilon L : ℝ)
    (hd : 0 ≤ d) (he : 0 < epsilon) (hL : 0 < L) :
    min 1 (1/L^2)*min d (1/epsilon^2) ≤ min d (1/(L*epsilon)^2) := by
  apply le_min
  · calc
      _ ≤ 1*min d (1/epsilon^2) := mul_le_mul_of_nonneg_right (min_le_left _ _)
        (le_min hd (by positivity))
      _ ≤ d := by simpa only [one_mul] using min_le_left d (1/epsilon^2)
  · calc
      _ ≤ (1/L^2)*(1/epsilon^2) := mul_le_mul (min_le_right _ _) (min_le_right _ _)
        (le_min hd (by positivity)) (by positivity)
      _ = _ := by simp only [mul_pow, one_div, _root_.mul_inv_rev]; ring

private theorem native_allrank_scaled {d r : ℕ} {C : ℕ → Type*}
    (Pi : Operator d) (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : Fin r → ℕ)
    (p : FinDist (Fin r)) (M : Fin r → WorkspaceMachine d C)
    (hM : ∀ j, workspaceMachineWellFormed (M j)) (c : (j : Fin r) → C (k j))
    (sigma : (j : Fin r) → Operator (d*k j)) (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → (l : ℕ) → C l → Bool → List (ℕ×ℕ) → ℝ) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      ENNReal.ofReal (2/3:ℝ) ≤ workspaceMachineSeedInfiniteHaltMass p M
        U k c sigma
        (fun j l e z rec => decide (|decode j l e z rec-poissonBlockAmplitude Pi v U| ≤ epsilon)))
    (hQ : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      workspaceMachineSeedInfiniteExpectedQueries p M U k c sigma ≤
        ENNReal.ofReal Q) :
    (poissonAllRankLowerConstant alpha beta/4) * min (d:ℝ) (1/epsilon^2) ≤ 24*Q := by
  let B := poissonRankOneLowerConstant alpha beta
  let x := min (d:ℝ) (1/epsilon^2)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hC : 0 < B := poisson_rankOne_lower_constant_pos alpha beta ha hab hb
  have hC4 : 0 < B/4 := div_pos hC (by norm_num)
  have hbase := native_nullity_scaled Pi hPi h0 h1 alpha beta epsilon
    ha hab hb he hew v hv k p M hM c sigma hsigma decode Q hQ0 hsuccess hQ
  have hprecision := workspace_machine_expected_precision_lower
    Pi hPi h0 h1 alpha beta epsilon ha hab hb he hew v hv k p M hM c sigma hsigma
    decode Q hQ0 hsuccess hQ
  have hT : (1:ℝ) ≤ 24*Q := by
    have hx := (le_max_right ((1-beta)/(12*epsilon)) (1/6:ℝ)).trans hprecision
    linarith
  have hRank := poisson_projector_complement_rank Pi hPi
  by_cases hlow : 2*Matrix.rank Pi ≤ d
  · have hdim : (d:ℝ)/2 ≤ ((d-Matrix.rank Pi:ℕ):ℝ)+1 := by
      have hn : d ≤ 2*(d-Matrix.rank Pi+1) := by omega
      have hnR : (d:ℝ) ≤ 2*(((d-Matrix.rank Pi:ℕ):ℝ)+1) := by exact_mod_cast hn
      linarith
    have hh := native_half_min_le (d:ℝ) (((d-Matrix.rank Pi:ℕ):ℝ)+1)
      (1/epsilon^2) hdim (by positivity)
    have hc0 : poissonAllRankLowerConstant alpha beta ≤ B/2 := min_le_left _ _
    have hc : poissonAllRankLowerConstant alpha beta/4 ≤ B/8 := by linarith
    calc
      _ ≤ (B/8)*x := mul_le_mul_of_nonneg_right hc hx
      _ = (B/4)*(x/2) := by ring
      _ ≤ (B/4)*min (((d-Matrix.rank Pi:ℕ):ℝ)+1) (1/epsilon^2) :=
        mul_le_mul_of_nonneg_left hh hC4.le
      _ ≤ 24*Q := hbase
  · let a := Real.sqrt (1-beta^2)
    let b := Real.sqrt (1-alpha^2)
    let L := beta/a
    let D := poissonRankOneLowerConstant a b
    let s := min 1 (1/L^2)
    let Comp : Operator d := 1-Pi
    have hi := poisson_complement_interval alpha beta ha hab hb
    have hL : 0 < L := div_pos (ha.trans hab) hi.1
    have hw : 0 < b-a := sub_pos.mpr hi.2.1
    have hD : 0 < D := poisson_rankOne_lower_constant_pos a b hi.1 hi.2.1 hi.2.2
    have hD4 : 0 < D/4 := div_pos hD (by norm_num)
    have hComp : IsOrthogonalProjector Comp := isOrthogonalProjector_compl hPi
    have hComp0 : Comp ≠ 0 := by intro h; exact h1 (sub_eq_zero.mp h).symm
    have hComp1 : Comp ≠ 1 := by
      intro h
      have he : (1:Operator d)-Pi = 1-0 := by simpa only [sub_zero] using h
      exact h0 (sub_right_inj.mp he)
    have hdim : (d:ℝ)/2 ≤ ((d-Matrix.rank Comp:ℕ):ℝ)+1 := by
      have hn : d ≤ 2*(d-Matrix.rank Comp+1) := by dsimp [Comp]; omega
      have hnR : (d:ℝ) ≤ 2*(((d-Matrix.rank Comp:ℕ):ℝ)+1) := by exact_mod_cast hn
      linarith
    by_cases hsmall : L*epsilon ≤ (b-a)/8
    · have hsuc := workspace_complement_success_transport Pi hPi v hv
        alpha beta epsilon (ENNReal.ofReal (2/3:ℝ)) ha hab hb he.le
        k p M c sigma (fun j => (hsigma j).1) decode hsuccess
      have hcostComp : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
          a ≤ poissonBlockAmplitude Comp v U → poissonBlockAmplitude Comp v U ≤ b →
          workspaceMachineSeedInfiniteExpectedQueries p M U k
            c sigma ≤ ENNReal.ofReal Q := by
        intro U hU hl hh
        have hp := poisson_complement_promise Pi U hPi hU v hv alpha beta ha hab hb hl hh
        exact hQ U hU hp.1 hp.2
      have hl := native_nullity_scaled Comp hComp hComp0 hComp1 a b (L*epsilon)
        hi.1 hi.2.1 hi.2.2 (mul_pos hL he) hsmall v hv k p M hM c sigma hsigma
        (fun j l e z rec => poissonComplementReport alpha beta (decode j l e z rec))
        Q hQ0 hsuc hcostComp
      have hs := native_complement_scale_min (d:ℝ) epsilon L (Nat.cast_nonneg _) he hL
      have hh := native_half_min_le (d:ℝ) (((d-Matrix.rank Comp:ℕ):ℝ)+1)
        (1/(L*epsilon)^2) hdim (by positivity)
      have hhalf : s*x/2 ≤ min (((d-Matrix.rank Comp:ℕ):ℝ)+1) (1/(L*epsilon)^2) :=
        (div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 2)).trans hh
      have hc0 : poissonAllRankLowerConstant alpha beta ≤ (D/2)*s :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hc : poissonAllRankLowerConstant alpha beta/4 ≤ (D/8)*s := by
        calc
          _ ≤ ((D/2)*s)/4 := div_le_div_of_nonneg_right hc0 (by norm_num)
          _ = _ := by ring
      calc
        _ ≤ ((D/8)*s)*x := mul_le_mul_of_nonneg_right hc hx
        _ = (D/4)*(s*x/2) := by ring
        _ ≤ (D/4)*min (((d-Matrix.rank Comp:ℕ):ℝ)+1) (1/(L*epsilon)^2) :=
          mul_le_mul_of_nonneg_left hhalf hD4.le
        _ ≤ 24*Q := hl
    · have hc0 : poissonAllRankLowerConstant alpha beta ≤ (b-a)^2/(64*L^2) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hnonneg : 0 ≤ (b-a)^2/(64*L^2) := by positivity
      have hc : poissonAllRankLowerConstant alpha beta/4 ≤ (b-a)^2/(64*L^2) := by
        linarith
      have he2 : 0 < epsilon^2 := pow_pos he 2
      have hden : 0 < 64*L^2 := by positivity
      have hgap : (b-a)^2 ≤ 64*L^2*epsilon^2 := by
        have hlt : (b-a)/8 < L*epsilon := lt_of_not_ge hsmall
        have hp := mul_nonneg (by linarith : 0 ≤ 8*L*epsilon-(b-a))
          (by positivity : 0 ≤ 8*L*epsilon+(b-a))
        nlinarith
      calc
        _ ≤ ((b-a)^2/(64*L^2))*(1/epsilon^2) :=
          mul_le_mul hc (min_le_right _ _) hx hnonneg
        _ = (b-a)^2/(64*L^2*epsilon^2) := by ring
        _ ≤ 1 := (div_le_iff₀ (mul_pos hden he2)).2 (by simpa only [one_mul] using hgap)
        _ ≤ 24*Q := hT

/-- All ranks and data sizes obey a dimension/precision lower bound in actual
seed-averaged infinite expected queries, with no nullity-size premise. -/
private theorem workspace_uniform_lower_internal {d r : ℕ} {C : ℕ → Type*}
    (Pi : Operator d) (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : Fin r → ℕ)
    (p : FinDist (Fin r)) (M : Fin r → WorkspaceMachine d C)
    (hM : ∀ j, workspaceMachineWellFormed (M j)) (c : (j : Fin r) → C (k j))
    (sigma : (j : Fin r) → Operator (d*k j)) (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → (l : ℕ) → C l → Bool → List (ℕ×ℕ) → ℝ) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      ENNReal.ofReal (2/3:ℝ) ≤ workspaceMachineSeedInfiniteHaltMass p M
        U k c sigma
        (fun j l e z rec => decide (|decode j l e z rec-poissonBlockAmplitude Pi v U| ≤ epsilon)))
    (hQ : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      workspaceMachineSeedInfiniteExpectedQueries p M U k c sigma ≤
        ENNReal.ofReal Q) :
    (poissonAllRankLowerConstant alpha beta/96) * min (d:ℝ) (1/epsilon^2) ≤ Q := by
  have h := native_allrank_scaled Pi hPi h0 h1 alpha beta epsilon ha hab hb he hew v hv k p M hM c sigma hsigma decode Q hQ0 hsuccess hQ
  have hdiv := div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 24)
  calc
    _ = ((poissonAllRankLowerConstant alpha beta/4)*min (d:ℝ) (1/epsilon^2))/24 := by ring
    _ ≤ (24*Q)/24 := hdiv
    _ = Q := by ring

/-- The original precision and all-rank dimension lower bounds hold together
for the same native machine family and actual infinite average query cost. -/
private theorem workspace_combined_lower_internal {d r : ℕ} {C : ℕ → Type*}
    (Pi : Operator d) (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : Fin r → ℕ)
    (p : FinDist (Fin r)) (M : Fin r → WorkspaceMachine d C)
    (hM : ∀ j, workspaceMachineWellFormed (M j)) (c : (j : Fin r) → C (k j))
    (sigma : (j : Fin r) → Operator (d*k j)) (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → (l : ℕ) → C l → Bool → List (ℕ×ℕ) → ℝ) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      ENNReal.ofReal (2/3:ℝ) ≤ workspaceMachineSeedInfiniteHaltMass p M
        U k c sigma
        (fun j l e z rec => decide (|decode j l e z rec-poissonBlockAmplitude Pi v U| ≤ epsilon)))
    (hQ : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      workspaceMachineSeedInfiniteExpectedQueries p M U k c sigma ≤
        ENNReal.ofReal Q) :
    max ((1-beta)/(12*epsilon))
      ((poissonAllRankLowerConstant alpha beta/96)*min (d:ℝ) (1/epsilon^2)) ≤ Q := by
  exact max_le ((le_max_left _ _).trans (workspace_machine_expected_precision_lower Pi hPi h0 h1 alpha beta epsilon ha hab hb he hew v hv k p M hM c sigma hsigma decode Q hQ0 hsuccess hQ))
    (workspace_uniform_lower_internal Pi hPi h0 h1 alpha beta epsilon ha hab hb he hew v hv k p M hM c sigma hsigma decode Q hQ0 hsuccess hQ)


private theorem full_range_block_amplitude_local {d : ℕ}
    (Pi U : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) :
    poissonBlockAmplitude Pi v U = localBaseAmplitude Pi U v := by
  let x := ApplyGate Pi (ApplyGate U v)
  change Real.sqrt (branchMass x) = ‖toEuclidean_fromVec x‖
  have hx : branchMass x = ‖toEuclidean_fromVec x‖^2 :=
    (norm_toEuclidean_fromVec_sq x).symm
  rw [hx, Real.sqrt_sq (norm_nonneg _)]

private theorem native_full_range_pair {d r : ℕ} {C : ℕ → Type*}
    (Pi : Operator d) (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon < (beta-alpha)/4)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : Fin r → ℕ)
    (p : FinDist (Fin r)) (M : Fin r → WorkspaceMachine d C)
    (hM : ∀ j, workspaceMachineWellFormed (M j)) (c : (j : Fin r) → C (k j))
    (sigma : (j : Fin r) → Operator (d*k j)) (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → (l : ℕ) → C l → Bool → List (ℕ×ℕ) → ℝ) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      ENNReal.ofReal (2/3:ℝ) ≤ workspaceMachineSeedInfiniteHaltMass p M
        U k c sigma
        (fun j l e z rec => decide (|decode j l e z rec-poissonBlockAmplitude Pi v U| ≤ epsilon)))
    (hQ : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      workspaceMachineSeedInfiniteExpectedQueries p M U k c sigma ≤
        ENNReal.ofReal Q) :
    2*(1-beta)/(3*(beta-alpha)) ≤ Q := by
  have hd : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    subst d
    exact h0 (Subsingleton.elim _ _)
  let delta := (beta-alpha)/8
  have hdelta : 0 < delta := by dsimp [delta]; linarith
  obtain ⟨U,V,hU,hV,hlU,huU,hlV,huV,hgap,hdist⟩ :=
    amplitude_original_hard_pair Pi v ⟨0,hd⟩ hPi h0 h1 hv alpha beta delta ha hab hb hdelta le_rfl
  have hsep : 2*epsilon < localBaseAmplitude Pi V v-localBaseAmplitude Pi U v := by
    rw [hgap]; dsimp [delta]; linarith
  have hpU : alpha ≤ poissonBlockAmplitude Pi v U ∧ poissonBlockAmplitude Pi v U ≤ beta := by
    simpa only [full_range_block_amplitude_local] using And.intro hlU huU
  have hpV : alpha ≤ poissonBlockAmplitude Pi v V ∧ poissonBlockAmplitude Pi v V ≤ beta := by
    simpa only [full_range_block_amplitude_local] using And.intro hlV huV
  have ht := workspace_machine_two_point_expected_lower k p M hM c sigma hsigma decode
    U V hU hV (localBaseAmplitude Pi U v) (localBaseAmplitude Pi V v) epsilon Q hsep hQ0
    (by intro s; cases s with
        | false => simpa only [Bool.false_eq_true, ↓reduceIte, full_range_block_amplitude_local] using
            hsuccess U hU hpU.1 hpU.2
        | true => simpa only [↓reduceIte, full_range_block_amplitude_local] using
            hsuccess V hV hpV.1 hpV.2)
    (by intro s; cases s with
        | false => exact hQ U hU hpU.1 hpU.2
        | true => exact hQ V hV hpV.1 hpV.2)
  have hbound := ht.trans (mul_le_mul_of_nonneg_right hdist hQ0)
  have hmult : (1/3:ℝ) ≤ Q*(4*delta)/(1-beta) := by
    calc
      _ ≤ (4*delta/(1-beta))*Q := hbound
      _ = _ := by ring
  have hc := (le_div_iff₀ (by linarith : 0 < 1-beta)).mp hmult
  apply (div_le_iff₀ (by linarith : 0 < 3*(beta-alpha))).mpr
  dsimp [delta] at hc
  nlinarith

private theorem native_large_error_arithmetic (w beta epsilon C d Q : ℝ) (hw : 0 < w) (hb : beta < 1)
    (he : w/8 ≤ epsilon) (hd : 0 ≤ d)
    (hQ : 2*(1-beta)/(3*w) ≤ Q) :
    max ((1-beta)/(12*epsilon))
      ((min C ((1-beta)*w)/96)*min d (1/epsilon^2)) ≤ Q := by
  have ha : 0 ≤ 1-beta := by linarith
  have he0 : 0 < epsilon := by linarith
  apply max_le
  · calc
      (1-beta)/(12*epsilon) ≤ (1-beta)/(12*(w/8)) :=
        div_le_div_of_nonneg_left ha (by positivity) (by linarith)
      _ = 2*(1-beta)/(3*w) := by ring
      _ ≤ Q := hQ
  · have hinv : 1/epsilon^2 ≤ 64/w^2 := by
      apply (div_le_div_iff₀ (pow_pos he0 2) (pow_pos hw 2)).2
      have hprod := mul_nonneg (by linarith : 0 ≤ 8*epsilon-w)
        (by positivity : 0 ≤ 8*epsilon+w)
      nlinarith
    calc
      (min C ((1-beta)*w)/96)*min d (1/epsilon^2) ≤
          (((1-beta)*w)/96)*(64/w^2) := by
        apply mul_le_mul
        · exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        · exact (min_le_right _ _).trans hinv
        · exact le_min hd (by positivity)
        · positivity
      _ = 2*(1-beta)/(3*w) := by field_simp; ring
      _ ≤ Q := hQ


/-- All nontrivial projector ranks and the full original strict error range
obey a combined lower bound in actual infinite seed-averaged query costs. -/
theorem workspace_machine_expected_full_range_lower {d r : ℕ} {C : ℕ → Type*}
    (Pi : Operator d) (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon < (beta-alpha)/4)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : Fin r → ℕ)
    (p : FinDist (Fin r)) (M : Fin r → WorkspaceMachine d C)
    (hM : ∀ j, workspaceMachineWellFormed (M j)) (c : (j : Fin r) → C (k j))
    (sigma : (j : Fin r) → Operator (d*k j)) (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → (l : ℕ) → C l → Bool → List (ℕ×ℕ) → ℝ) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      ENNReal.ofReal (2/3:ℝ) ≤ workspaceMachineSeedInfiniteHaltMass p M
        U k c sigma
        (fun j l e z rec => decide (|decode j l e z rec-poissonBlockAmplitude Pi v U| ≤ epsilon)))
    (hQ : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      workspaceMachineSeedInfiniteExpectedQueries p M U k c sigma ≤
        ENNReal.ofReal Q) :
    max ((1-beta)/(12*epsilon))
      ((min (poissonAllRankLowerConstant alpha beta) ((1-beta)*(beta-alpha))/96)*
        min (d:ℝ) (1/epsilon^2)) ≤ Q := by
  by_cases hsmall : epsilon ≤ (beta-alpha)/8
  · have hs := workspace_combined_lower_internal
      Pi hPi h0 h1 alpha beta epsilon ha hab hb he hsmall v hv k p M hM c sigma hsigma
      decode Q hQ0 hsuccess hQ
    apply (max_le_max le_rfl ?_).trans hs
    apply mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    exact le_min (Nat.cast_nonneg d) (by positivity)
  · have hpair := native_full_range_pair Pi hPi h0 h1 alpha beta epsilon ha hab hb he hew v hv k p M hM c sigma hsigma decode Q hQ0 hsuccess hQ
    exact native_large_error_arithmetic (beta-alpha) beta epsilon
      (poissonAllRankLowerConstant alpha beta) (d:ℝ) Q (by linarith) hb
      (lt_of_not_ge hsmall).le (Nat.cast_nonneg d) hpair


end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
