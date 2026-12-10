module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochLayerEnergy
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochZeroLayerEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# A rational enclosure of the public segment calculation
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

/-- Exact midpoint-radius arithmetic used for segment certificates. -/
public structure LayerInterval where
  midpoint : ℚ
  radius : ℚ

@[expose] public def LayerInterval.Encloses (a : LayerInterval) (x : ℝ) : Prop :=
  |x-a.midpoint| ≤ (a.radius : ℝ)

@[expose] public def LayerInterval.point (x : ℚ) : LayerInterval := ⟨x,0⟩

@[expose] public def LayerInterval.add (a b : LayerInterval) : LayerInterval :=
  ⟨a.midpoint+b.midpoint,a.radius+b.radius⟩

@[expose] public def LayerInterval.neg (a : LayerInterval) : LayerInterval :=
  ⟨-a.midpoint,a.radius⟩

@[expose] public def LayerInterval.mul (a b : LayerInterval) : LayerInterval :=
  ⟨a.midpoint*b.midpoint,a.radius*(|b.midpoint|+b.radius)+|a.midpoint| *b.radius⟩

/-- Inversion checks positivity of the entire denominator enclosure. -/
@[expose] public def LayerInterval.inv (a : LayerInterval) : Option LayerInterval :=
  if 0 < a.midpoint-a.radius then
    some ⟨a.midpoint⁻¹,a.radius/(a.midpoint*(a.midpoint-a.radius))⟩
  else none

@[expose] public def LayerInterval.sub (a b : LayerInterval) : LayerInterval := a.add b.neg

@[expose] public def LayerInterval.div (a b : LayerInterval) : Option LayerInterval :=
  b.inv.map a.mul

public theorem LayerInterval.point_ok (x : ℚ) : (point x).Encloses (x : ℝ) := by
  norm_num [Encloses,point]

public theorem LayerInterval.add_ok {a b : LayerInterval} {x y : ℝ}
    (hx : a.Encloses x) (hy : b.Encloses y) : (a.add b).Encloses (x+y) := by
  unfold Encloses add at *
  push_cast
  rw [show x+y-((a.midpoint : ℝ)+(b.midpoint : ℝ)) = (x-a.midpoint)+(y-b.midpoint) by ring]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

public theorem LayerInterval.neg_ok {a : LayerInterval} {x : ℝ} (hx : a.Encloses x) :
    a.neg.Encloses (-x) := by
  unfold Encloses neg at *
  push_cast
  rw [show -x - -(a.midpoint : ℝ) = -(x-a.midpoint) by ring, abs_neg]
  exact hx

public theorem LayerInterval.sub_ok {a b : LayerInterval} {x y : ℝ}
    (hx : a.Encloses x) (hy : b.Encloses y) : (a.sub b).Encloses (x-y) := by
  exact sub_eq_add_neg x y ▸ add_ok hx (neg_ok hy)

public theorem LayerInterval.mul_ok {a b : LayerInterval} {x y : ℝ}
    (hx : a.Encloses x) (hy : b.Encloses y) : (a.mul b).Encloses (x*y) := by
  unfold Encloses mul at *
  simp only [Rat.cast_mul,Rat.cast_add,Rat.cast_abs]
  have hy' : |y| ≤ |(b.midpoint : ℝ)| + (b.radius : ℝ) := by
    calc
      |y| = |(b.midpoint : ℝ)+(y-b.midpoint)| := congrArg abs (by ring)
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add_right hy _)
  rw [show x*y-(a.midpoint : ℝ)*(b.midpoint : ℝ) = (x-a.midpoint)*y+(a.midpoint : ℝ)*(y-b.midpoint)
    by ring]
  exact (abs_add_le _ _).trans (by
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul hx hy' (abs_nonneg _) ((abs_nonneg _).trans hx))
      (mul_le_mul_of_nonneg_left hy (abs_nonneg _)))

public theorem LayerInterval.inv_ok {a b : LayerInterval} {x : ℝ}
    (hx : a.Encloses x) (hb : a.inv = some b) : b.Encloses x⁻¹ := by
  unfold inv at hb
  split at hb
  · rename_i hcR
    injection hb with he
    subst b
    unfold Encloses at hx ⊢
    push_cast
    let c : ℝ := a.midpoint
    let r : ℝ := a.radius
    have h : 0 < c-r := by
      unfold c r
      exact_mod_cast hcR
    have hr : 0 ≤ r := (abs_nonneg _).trans hx
    have hc : 0 < c := by linarith only [h,hr]
    have hxc : c-r ≤ x := by linarith only [(abs_le.mp hx).1]
    have hxp : 0 < x := h.trans_le hxc
    change |x⁻¹-c⁻¹| ≤ r/(c*(c-r))
    have heq : x⁻¹-c⁻¹ = -(x-c)/(c*x) := by field_simp; ring
    rw [heq, abs_div, abs_neg, abs_of_pos (mul_pos hc hxp)]
    exact (div_le_div_of_nonneg_right hx (mul_nonneg hc.le hxp.le)).trans
      (div_le_div_of_nonneg_left hr (mul_pos hc h) (mul_le_mul_of_nonneg_left hxc hc.le))
  · cases hb

public theorem LayerInterval.div_ok {a b c : LayerInterval} {x y : ℝ}
    (hx : a.Encloses x) (hy : b.Encloses y) (hc : a.div b = some c) : c.Encloses (x/y) := by
  cases h : b.inv with
  | none => simp [div,h] at hc
  | some inv =>
    simp only [div,h,Option.map_some,Option.some.injEq] at hc
    subst c
    simpa only [div_eq_mul_inv] using mul_ok hx (inv_ok hy h)

/-- Transcendental enclosures for one layer. They are in the same order as
the public segment list, so a certificate is tied to the actual length. -/
public structure LayerHyperbolic where
  cosh : LayerInterval
  sinh : LayerInterval

/-- Replay one affine transfer and its work contribution in rational intervals. -/
@[expose] public def intervalStep (k a b : LayerInterval) (layer : ℚ × ℚ) (hs : LayerHyperbolic)
    (s : LayerInterval × LayerInterval) : Option (LayerInterval × LayerInterval × LayerInterval) := do
  let (len,q) := layer
  let qv := LayerInterval.point q
  let lv := LayerInterval.point len
  let f := (a.mul qv).sub b
  let t ← f.div ((k.mul k).mul qv)
  let d := s.1.sub t
  let v ← (hs.sinh.mul s.2).div qv
  let value := (t.add (hs.cosh.mul d)).add v
  let flux := ((qv.mul hs.sinh).mul d).add (hs.cosh.mul s.2)
  let work := t.mul ((k.mul (flux.sub s.2)).add (f.mul lv))
  pure (value,flux,work)

private theorem intervalStep_ok (k a b : LayerInterval) (layer : ℚ × ℚ) (hs : LayerHyperbolic)
    (s : LayerInterval × LayerInterval) (out : LayerInterval × LayerInterval × LayerInterval)
    (κ α β : ℝ) (p : ℝ × ℝ)
    (hk : k.Encloses κ) (ha : a.Encloses α) (hb : b.Encloses β)
    (hc : hs.cosh.Encloses (Real.cosh (κ*layer.1))) (hh : hs.sinh.Encloses (Real.sinh (κ*layer.1)))
    (hs₁ : s.1.Encloses p.1) (hs₂ : s.2.Encloses p.2)
    (he : intervalStep k a b layer hs s = some out) :
    out.1.Encloses (normalLayerFlow κ α β layer.2 layer.1 p).1 ∧
      out.2.1.Encloses (normalLayerFlow κ α β layer.2 layer.1 p).2 ∧
      out.2.2.Encloses (normalLayerWork κ α β layer.2 layer.1 p) := by
  let q := LayerInterval.point layer.2
  let len := LayerInterval.point layer.1
  let f := (a.mul q).sub b
  let den := (k.mul k).mul q
  have hq := LayerInterval.point_ok layer.2
  have hl := LayerInterval.point_ok layer.1
  have hf := LayerInterval.sub_ok (LayerInterval.mul_ok ha hq) hb
  have hden := LayerInterval.mul_ok (LayerInterval.mul_ok hk hk) hq
  change (do
    let t ← f.div den
    let v ← (hs.sinh.mul s.2).div q
    let d := s.1.sub t
    let value := (t.add (hs.cosh.mul d)).add v
    let flux := ((q.mul hs.sinh).mul d).add (hs.cosh.mul s.2)
    pure (value, flux, t.mul ((k.mul (flux.sub s.2)).add (f.mul len)))) = some out at he
  cases ht : f.div den with
  | none => simp [ht] at he
  | some t =>
    cases hv : (hs.sinh.mul s.2).div q with
    | none => simp [ht,hv] at he
    | some v =>
      simp [ht,hv] at he
      subst out
      have hT := LayerInterval.div_ok hf hden ht
      have hV := LayerInterval.div_ok (LayerInterval.mul_ok hh hs₂) hq hv
      have hd := LayerInterval.sub_ok hs₁ hT
      have hval := LayerInterval.add_ok (LayerInterval.add_ok hT (LayerInterval.mul_ok hc hd)) hV
      have hflux := LayerInterval.add_ok (LayerInterval.mul_ok (LayerInterval.mul_ok hq hh) hd) (LayerInterval.mul_ok hc hs₂)
      rw [← pow_two κ] at hval hflux hT
      exact ⟨hval,hflux,LayerInterval.mul_ok hT (LayerInterval.add_ok (LayerInterval.mul_ok hk (LayerInterval.sub_ok hflux hs₂)) (LayerInterval.mul_ok hf hl))⟩

/-- Replay the ordered half-cell stack, rejecting an unmatched layer box list. -/
@[expose] public def intervalStack (k a b : LayerInterval) :
    List (ℚ × ℚ) → List LayerHyperbolic →
      (LayerInterval × LayerInterval) → Option (LayerInterval × LayerInterval × LayerInterval)
  | [], [], s => some (s.1,s.2,LayerInterval.point 0)
  | layer :: rest, hs :: tail, s => do
    let (v,j,w) ← intervalStep k a b layer hs s
    let (v',j',w') ← intervalStack k a b rest tail (v,j)
    pure (v',j',w.add w')
  | _, _, _ => none

private def realLayer (l : ℚ × ℚ) : NormalLayer := ⟨l.1,l.2⟩

private theorem intervalStack_ok (k a b : LayerInterval) (layers : List (ℚ × ℚ))
    (boxes : List LayerHyperbolic) (s : LayerInterval × LayerInterval)
    (out : LayerInterval × LayerInterval × LayerInterval) (κ α β : ℝ) (p : ℝ × ℝ)
    (hk : k.Encloses κ) (ha : a.Encloses α) (hb : b.Encloses β)
    (hBoxes : List.Forall₂ (fun l : ℚ × ℚ => fun box : LayerHyperbolic =>
      box.cosh.Encloses (Real.cosh (κ*l.1)) ∧ box.sinh.Encloses (Real.sinh (κ*l.1))) layers boxes)
    (hs₁ : s.1.Encloses p.1) (hs₂ : s.2.Encloses p.2)
    (he : intervalStack k a b layers boxes s = some out) :
    out.1.Encloses (normalStackEnd κ α β (layers.map realLayer) p).1 ∧
      out.2.1.Encloses (normalStackEnd κ α β (layers.map realLayer) p).2 ∧
      out.2.2.Encloses (normalStackWork κ α β (layers.map realLayer) p) := by
  induction hBoxes generalizing p s out with
  | nil =>
    simp only [intervalStack,Option.some.injEq] at he
    subst out
    exact ⟨hs₁,hs₂,by simpa [normalStackWork] using LayerInterval.point_ok 0⟩
  | @cons l box rest tail h ht ih =>
    simp only [intervalStack] at he
    cases hFirst : intervalStep k a b l box s with
    | none => simp [hFirst] at he
    | some first =>
      cases hRest : intervalStack k a b rest tail (first.1,first.2.1) with
      | none => simp [hFirst,hRest] at he
      | some last =>
        simp [hFirst,hRest] at he
        subst out
        obtain ⟨hv,hj,hw⟩ := intervalStep_ok k a b l box s first κ α β p hk ha hb h.1 h.2 hs₁ hs₂ hFirst
        obtain ⟨hv',hj',hw'⟩ := ih _ _ _ hv hj hRest
        exact ⟨hv',hj',LayerInterval.add_ok hw hw'⟩

/-- Arithmetic enclosure of one positive normal mode on its public layers.
Only the frequency, source constants, and hyperbolic functions are supplied
as intervals. Both shooting passes and all work are evaluated here. -/
@[expose] public def publicLayerModeInterval {M : ℕ} (label : Option (Fin M))
    (κ α β : LayerInterval) (boxes : List LayerHyperbolic) : Option LayerInterval := do
  let layers := normalRationalLayers label
  let zero := LayerInterval.point 0
  let one := LayerInterval.point 1
  let (_,j₀,_) ← intervalStack κ α β layers boxes (zero,zero)
  let (_,j₁,_) ← intervalStack κ zero zero layers boxes (one,zero)
  let start ← j₀.neg.div j₁
  let (_,_,work) ← intervalStack κ α β layers boxes (start,zero)
  pure ((LayerInterval.point 2).mul work)

/-- A successful segment calculation encloses the actual variational
normal-mode energy, including its physical material index. -/
public theorem publicLayerModeInterval_sound {M : ℕ} (label : Option (Fin M)) (j : ℕ) (hj : 0 < j)
    (k a b : LayerInterval) (boxes : List LayerHyperbolic) (out : LayerInterval)
    (hk : k.Encloses (modeKappa j)) (ha : a.Encloses (modeAlpha j)) (hb : b.Encloses (modeBeta j))
    (hBoxes : List.Forall₂ (fun l : ℚ × ℚ => fun box : LayerHyperbolic =>
      box.cosh.Encloses (Real.cosh (modeKappa j*l.1)) ∧ box.sinh.Encloses (Real.sinh (modeKappa j*l.1)))
      (normalRationalLayers label) boxes)
    (he : publicLayerModeInterval label k a b boxes = some out) :
    out.Encloses (normalModeVariational label j) := by
  let layers := normalRationalLayers label
  let zero := LayerInterval.point 0
  let one := LayerInterval.point 1
  unfold publicLayerModeInterval at he
  cases h₀ : intervalStack k a b layers boxes (zero,zero) with
  | none => simp [layers,zero] at h₀; simp [h₀] at he
  | some atZero =>
    cases h₁ : intervalStack k zero zero layers boxes (one,zero) with
    | none =>
      change (do
        let (_,j₀,_) ← intervalStack k a b layers boxes (zero,zero)
        let (_,j₁,_) ← intervalStack k zero zero layers boxes (one,zero)
        let start ← j₀.neg.div j₁
        let (_,_,work) ← intervalStack k a b layers boxes (start,zero)
        pure ((LayerInterval.point 2).mul work)) = some out at he
      simp [h₀,h₁] at he
    | some atOne =>
      change (do
        let (_,j₀,_) ← intervalStack k a b layers boxes (zero,zero)
        let (_,j₁,_) ← intervalStack k zero zero layers boxes (one,zero)
        let start ← j₀.neg.div j₁
        let (_,_,work) ← intervalStack k a b layers boxes (start,zero)
        pure ((LayerInterval.point 2).mul work)) = some out at he
      simp only [h₀,h₁] at he
      have hz : zero.Encloses (0 : ℝ) := by simpa [zero] using LayerInterval.point_ok 0
      have ho : one.Encloses (1 : ℝ) := by simpa [one] using LayerInterval.point_ok 1
      have hZ := intervalStack_ok k a b layers boxes _ _ _ _ _ (0,0) hk ha hb hBoxes hz hz h₀
      have hO := intervalStack_ok k zero zero layers boxes _ _ _ 0 0 (1,0) hk hz hz hBoxes ho hz h₁
      cases hs : atZero.2.1.neg.div atOne.2.1 with
      | none => simp [hs] at he
      | some start =>
        cases hw : intervalStack k a b layers boxes (start,zero) with
        | none => simp [hs,hw] at he
        | some calculated =>
          simp [hs,hw] at he
          subst out
          have hs' := LayerInterval.div_ok (LayerInterval.neg_ok hZ.2.1) hO.2.1 hs
          change start.Encloses (normalShootingValue (modeKappa j) (modeAlpha j) (modeBeta j)
            (layers.map realLayer)) at hs'
          have hW := intervalStack_ok k a b layers boxes _ _ _ _ _ (_,0) hk ha hb hBoxes hs' hz hw
          have hResult := LayerInterval.mul_ok (LayerInterval.point_ok 2) hW.2.2
          rw [normalModeVariational_eq_layerWork label j hj]
          rwa [show layers.map realLayer = normalLayers label from normalRationalLayers_cast label] at hResult

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
