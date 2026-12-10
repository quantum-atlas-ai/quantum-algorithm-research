module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochLayerBinding
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Exact layer polynomial for the zero mode
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

/-- Update the primitive and accumulated work on one constant layer.
The formula integrates the square of an affine function exactly. -/
@[expose] public def zeroLayerStep {R : Type*} [Field R] (q x : R) (s : R × R) : R × R :=
  let right := s.1 + (q-3/2)*x
  (right,s.2 + x*(s.1^2+s.1*right+right^2)/(3*q))

/-- Apply the polynomial layer update in order. -/
@[expose] public def zeroLayerAccumulate {R : Type*} [Field R] :
    List (R × R) → (R × R) → R × R
  | [], s => s
  | (x,q) :: rest, s => zeroLayerAccumulate rest (zeroLayerStep q x s)

/-- The same layer geometry in exact rational arithmetic. -/
@[expose] public def normalRationalLayers {M : ℕ} (label : Option (Fin M)) : List (ℚ × ℚ) :=
  match label with
  | none => [(1/4,1),(1/4,2)]
  | some i =>
    let h : ℚ := 1/(16*(M : ℚ))
    let u : ℚ := 1/16+(i.val : ℚ)*h
    let v := u+3/8
    [(u,1),(h,2),(1/4-u-h,1),(v-1/4,2),(h,1),(1/2-v-h,2)]

/-- The rational geometry lifts to the actual material layer stack. -/
public theorem normalRationalLayers_cast {M : ℕ} (label : Option (Fin M)) :
    (normalRationalLayers label).map (fun p => (⟨p.1,p.2⟩ : NormalLayer)) = normalLayers label := by
  cases label <;> simp [normalRationalLayers, normalLayers, lowStart, exchangeWidth, div_eq_mul_inv, mul_inv_rev]

private noncomputable def normalStackZero (layers : List NormalLayer) (s : ℝ × ℝ) (x : ℝ) : ℝ × ℝ :=
  match layers with
  | [] => s
  | L :: rest =>
    if x ≤ L.length then zeroLayerStep L.conductivity x s
    else normalStackZero rest (zeroLayerStep L.conductivity L.length s) (x-L.length)

private noncomputable def normalStackZeroRate (layers : List NormalLayer) (s : ℝ × ℝ) (x : ℝ) : ℝ × ℝ :=
  let q := normalStackConductivity layers x
  (q-3/2,(normalStackZero layers s x).1^2/q)

private theorem zeroLayer_deriv (q x : ℝ) (s : ℝ × ℝ) (hq : q ≠ 0) :
    HasDerivAt (fun y => zeroLayerStep q y s)
      (q-3/2,(zeroLayerStep q x s).1^2/q) x := by
  let f := fun y => s.1 + (q-3/2)*y
  have hf : HasDerivAt f (q-3/2) x := by
    convert ((hasDerivAt_id x).const_mul (q-3/2)).const_add s.1 using 1 <;> simp [f]
  have hg := ((hasDerivAt_id x).mul
    (((hasDerivAt_const x (s.1^2)).add (hf.const_mul s.1)).add (hf.pow 2))).div_const (3*q)
  convert hf.prodMk (hg.const_add s.2) using 1
  · rfl
  · simp only [zeroLayerStep,f,Pi.add_apply,Pi.pow_apply,id_eq,Nat.reduceSub,pow_one,Nat.cast_ofNat]
    congr 1
    field_simp
    ring

private theorem normalStackZero_integrals (layers : List NormalLayer) (s : ℝ × ℝ)
    (hv : ∀ L ∈ layers, 0 ≤ L.length ∧ 0 < L.conductivity)
    {x : ℝ} (hx : 0 ≤ x) (hl : x ≤ (layers.map NormalLayer.length).sum) :
    IntervalIntegrable (normalStackZeroRate layers s) volume 0 x ∧
      (∫ y in (0 : ℝ)..x, normalStackZeroRate layers s y) = normalStackZero layers s x - s := by
  induction layers generalizing s x with
  | nil =>
    have h : x = 0 := le_antisymm hl hx
    subst x
    simp [normalStackZero]
  | cons L rest ih =>
    let d := L.length
    let q := L.conductivity
    let t := zeroLayerStep q d s
    let g := fun y : ℝ => (q-3/2,(zeroLayerStep q y s).1^2/q)
    have hvalid := hv L List.mem_cons_self
    have hg : Continuous g := by unfold g zeroLayerStep; fun_prop
    have first {y : ℝ} (hy : 0 ≤ y) (hb : y ≤ d) :
        IntervalIntegrable (normalStackZeroRate (L :: rest) s) volume 0 y ∧
          (∫ z in (0 : ℝ)..y, normalStackZeroRate (L :: rest) s z) = zeroLayerStep q y s - s := by
      have hi : IntervalIntegrable g volume 0 y := hg.intervalIntegrable _ _
      have he : EqOn g (normalStackZeroRate (L :: rest) s) (uIoc 0 y) := by
        intro z hz
        rw [uIoc_of_le hy] at hz
        have hz' : z ≤ L.length := hz.2.trans hb
        simp only [g, normalStackZeroRate, normalStackConductivity, normalStackZero, q, ite_eq_left hz']
      refine ⟨hi.congr he, ?_⟩
      rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall he.symm),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => zeroLayer_deriv q z s hvalid.2.ne') hi]
      simp [zeroLayerStep]
    by_cases hleft : x ≤ d
    · change x ≤ L.length at hleft
      obtain ⟨hi, he⟩ := first hx hleft
      exact ⟨hi, by simpa only [normalStackZero, ite_eq_left hleft] using he⟩
    · have hdx : d ≤ x := le_of_not_ge hleft
      have hlen : x-d ≤ (rest.map NormalLayer.length).sum := by
        simp only [List.map_cons, List.sum_cons] at hl
        exact sub_le_iff_le_add.mpr (by rw [add_comm]; exact hl)
      have hr : ∀ a ∈ rest, 0 ≤ a.length ∧ 0 < a.conductivity :=
        fun a ha => hv a (List.mem_cons_of_mem _ ha)
      obtain ⟨hi,he⟩ := ih t hr (sub_nonneg.mpr hdx) hlen
      have ht : IntervalIntegrable (fun y => normalStackZeroRate rest t (y-d)) volume d x := by
        simpa only [zero_add, sub_add_cancel] using hi.comp_sub_right d
      have htail : EqOn (fun y => normalStackZeroRate rest t (y-d))
          (normalStackZeroRate (L :: rest) s) (uIoc d x) := by
        intro y hy
        rw [uIoc_of_le hdx] at hy
        have hp : ¬y ≤ L.length := not_le_of_gt hy.1
        simp only [normalStackZeroRate, normalStackConductivity, normalStackZero, ite_eq_right hp, t, q, d]
      obtain ⟨hf,hf'⟩ := first hvalid.1 (le_refl _)
      refine ⟨hf.trans (ht.congr htail), ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hf (ht.congr htail),
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall htail.symm),
        intervalIntegral.integral_comp_sub_right, sub_self,he,hf',
        normalStackZero, ite_eq_right hleft]
      change (t-s)+(normalStackZero rest t (x-d)-t) = _
      abel

private theorem normalStackZero_end (layers : List NormalLayer) (s : ℝ × ℝ)
    (hv : ∀ L ∈ layers, 0 ≤ L.length) :
    normalStackZero layers s (layers.map NormalLayer.length).sum =
      zeroLayerAccumulate (layers.map fun L => (L.length,L.conductivity)) s := by
  induction layers generalizing s with
  | nil => rfl
  | cons L rest ih =>
    have hr : ∀ a ∈ rest, 0 ≤ a.length := fun a ha => hv a (List.mem_cons_of_mem _ ha)
    let len := (rest.map NormalLayer.length).sum
    have hn : 0 ≤ len := List.sum_nonneg fun x hx => by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      exact hr a ha
    by_cases hp : len = 0
    · have hz : ∀ a ∈ rest, a.length = 0 := by
        intro a ha
        have ht := List.single_le_sum (fun x hx => by
          obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
          exact hr b hb) a.length (List.mem_map_of_mem ha)
        exact le_antisymm (hp ▸ ht) (hr a ha)
      have accum_zero (ls : List NormalLayer) (h : ∀ a ∈ ls, a.length = 0) (u : ℝ × ℝ) :
          zeroLayerAccumulate (ls.map fun a => (a.length,a.conductivity)) u = u := by
        induction ls generalizing u with
        | nil => rfl
        | cons a tail ind =>
          simp only [List.map_cons, zeroLayerAccumulate]
          rw [h a List.mem_cons_self, show zeroLayerStep a.conductivity 0 u = u by simp [zeroLayerStep]]
          exact ind (fun b hb => h b (List.mem_cons_of_mem _ hb)) u
      change normalStackZero (L :: rest) s (L.length+len) = _
      rw [hp,add_zero,normalStackZero,ite_eq_left (le_refl _)]
      exact (accum_zero rest hz _).symm
    · have hs : ¬L.length+len ≤ L.length := by linarith only [lt_of_le_of_ne hn (Ne.symm hp)]
      change normalStackZero (L :: rest) s (L.length+len) = _
      rw [normalStackZero,ite_eq_right hs,add_sub_cancel_left]
      exact ih _ hr

private theorem zeroLayerAccumulate_cast (L : List (ℚ × ℚ)) (p : ℚ × ℚ) :
    zeroLayerAccumulate (L.map fun a => ((a.1 : ℝ),(a.2 : ℝ))) ((p.1 : ℝ),(p.2 : ℝ)) =
      (((zeroLayerAccumulate L p).1 : ℝ),((zeroLayerAccumulate L p).2 : ℝ)) := by
  induction L generalizing p with
  | nil => rfl
  | cons a rest ih =>
    have hc : zeroLayerStep (a.2 : ℝ) (a.1 : ℝ) ((p.1 : ℝ),(p.2 : ℝ)) =
        (((zeroLayerStep a.2 a.1 p).1 : ℝ),((zeroLayerStep a.2 a.1 p).2 : ℝ)) := by
      simp [zeroLayerStep]
    simp only [List.map_cons,zeroLayerAccumulate]
    rw [hc,ih]

/-- Exact rational zero-mode work on the public material geometry. -/
@[expose] public def rationalZeroMode {M : ℕ} (label : Option (Fin M)) : ℚ :=
  (2 * (8194 / 8193 : ℚ)^2 / (8193 / 8192)) *
    (zeroLayerAccumulate (normalRationalLayers label) (0,0)).2

/-- The exact rational generator evaluates the continuous physical zero mode. -/
public theorem rationalZeroMode_correct {M : ℕ} (label : Option (Fin M)) :
    (rationalZeroMode label : ℝ) = zeroModeEnergy label := by
  let L := normalLayers label
  let s : ℝ × ℝ := (0,0)
  let F := normalStackZero L s
  have hv := normalLayers_valid label
  have hlen : (L.map NormalLayer.length).sum = 1/2 := normalLayers_length label
  let P := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Q := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hF (y : ℝ) (hy : y ∈ uIoc (0 : ℝ) (1/2)) :
      (F y).1 = ∫ z in (0 : ℝ)..y, normalProfile label z - 3/2 := by
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1/2)] at hy
    obtain ⟨hi,he⟩ := normalStackZero_integrals L s hv hy.1.le (hy.2.trans_eq hlen.symm)
    have h := congrArg P he
    rw [← P.intervalIntegral_comp_comm hi] at h
    change (∫ z in (0 : ℝ)..y, normalStackConductivity L z - 3/2) = (F y).1 - 0 at h
    rw [sub_zero] at h
    rw [← h]
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun z hz => ?_
    rw [uIoc_of_le hy.1.le] at hz
    rw [normalStackConductivity_eq_profile label hz.1 (hz.2.trans hy.2)]
  obtain ⟨hi,he⟩ := normalStackZero_integrals L s hv (by norm_num : (0 : ℝ) ≤ 1/2) hlen.ge
  have h := congrArg Q he
  rw [← Q.intervalIntegral_comp_comm hi] at h
  change (∫ y in (0 : ℝ)..1/2, (F y).1^2/normalStackConductivity L y) = (F (1/2)).2-0 at h
  rw [sub_zero] at h
  have hEq : EqOn (fun y => (F y).1^2/normalStackConductivity L y)
      (fun y => (∫ z in (0 : ℝ)..y, normalProfile label z-3/2)^2/normalProfile label y)
      (uIoc (0 : ℝ) (1/2)) := by
    intro y hy
    dsimp only
    rw [hF y hy]
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1/2)] at hy
    rw [normalStackConductivity_eq_profile label hy.1 hy.2]
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hEq)] at h
  have hend := normalStackZero_end L s (fun a ha => (hv a ha).1)
  rw [hlen] at hend
  rw [zeroModeEnergy, h]
  unfold F rationalZeroMode
  rw [hend]
  simp only [Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
  congr 1
  unfold L s
  rw [← normalRationalLayers_cast label,List.map_map]
  simpa only [Function.comp_def, Rat.cast_zero] using (congrArg Prod.snd (zeroLayerAccumulate_cast (normalRationalLayers label) (0,0))).symm

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
