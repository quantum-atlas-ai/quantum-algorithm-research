import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! integration candidate. The two material constants are ordinary
rationals. Every conclusion below follows from the original material
certificates; no supplied rounded word or supplied ratio bound is an input.
No bound on q, no strict ell < sigma, and no dyadic-form assumption on H is
needed for these scalar rounding facts. Circuit construction and its cost are
separate obligations. -/

namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurMaterialRounding

set_option autoImplicit false

/-- The original positive material certificates and the lower contrast-rounding
bound imply the strict ratio bound needed by a q-bit material word. -/
theorem rational_parameters (ell a sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (hlea : ell ≤ a) (has : a ≤ sigma)
    (hH : 2*sigma/ell ≤ (H : ℚ)) :
    0 < sigma ∧ (2 : ℚ) ≤ H ∧
      0 < 1-1/(H : ℚ) ∧ 1-1/(H : ℚ) < 1 ∧
      1/(H : ℚ) < a/sigma ∧
      0 ≤ (1-a/sigma)/(1-1/(H : ℚ)) ∧
      (1-a/sigma)/(1-1/(H : ℚ)) < 1 := by
  have hls : ell ≤ sigma := hlea.trans has
  have hsigma : 0 < sigma := hell.trans_le hls
  have hHmul : 2*sigma ≤ (H : ℚ)*ell := (div_le_iff₀ hell).mp hH
  have htwo : (2 : ℚ)*ell ≤ (H : ℚ)*ell := by
    linarith only [hHmul,hls]
  have hHtwo : (2 : ℚ) ≤ H := (mul_le_mul_iff_left₀ hell).mp htwo
  have hHpos : (0 : ℚ) < H := by linarith only [hHtwo]
  have hHone : (1 : ℚ) < H := by linarith only [hHtwo]
  have hinvlt : 1/(H : ℚ) < 1 := (div_lt_one hHpos).mpr hHone
  have hinvpos : (0 : ℚ) < 1/(H : ℚ) := div_pos (by norm_num) hHpos
  have hrpos : 0 < 1-1/(H : ℚ) := sub_pos.mpr hinvlt
  have hrlt : 1-1/(H : ℚ) < 1 := by linarith only [hinvpos]
  have hHa : (H : ℚ)*ell ≤ (H : ℚ)*a :=
    mul_le_mul_of_nonneg_left hlea hHpos.le
  have hgap : 1/(H : ℚ) < a/sigma := by
    apply (div_lt_div_iff₀ hHpos hsigma).mpr
    nlinarith only [hHmul,hHa,hsigma]
  have hnum : 0 ≤ 1-a/sigma := sub_nonneg.mpr ((div_le_one hsigma).mpr has)
  have hratio : 0 ≤ (1-a/sigma)/(1-1/(H : ℚ)) := div_nonneg hnum hrpos.le
  have hratiolt : (1-a/sigma)/(1-1/(H : ℚ)) < 1 := by
    apply (div_lt_one hrpos).mpr
    linarith only [hgap]
  exact ⟨hsigma,hHtwo,hrpos,hrlt,hgap,hratio,hratiolt⟩

/-- Literal rational natural floor, with strict q-bit fit and the strict inward
residual. In particular this includes q = 0 and a = sigma. The H upper bound
used elsewhere for complexity is unnecessary for this conclusion. -/
theorem rational_floor_bounds (ell a sigma : ℚ) (H q : ℕ)
    (hell : 0 < ell) (hlea : ell ≤ a) (has : a ≤ sigma)
    (hH : 2*sigma/ell ≤ (H : ℚ)) :
    let r : ℚ := 1-1/(H : ℚ)
    let K : ℕ := Nat.floor ((2 : ℚ)^q*(1-a/sigma)/r)
    0 < r ∧
      0 ≤ (1-a/sigma)/r ∧ (1-a/sigma)/r < 1 ∧
      K < 2^q ∧
      0 ≤ (1-a/sigma)-r*(K : ℚ)/(2 : ℚ)^q ∧
      (1-a/sigma)-r*(K : ℚ)/(2 : ℚ)^q < r/(2 : ℚ)^q := by
  let r : ℚ := 1-1/(H : ℚ)
  let x : ℚ := (2 : ℚ)^q*(1-a/sigma)/r
  let K : ℕ := Nat.floor x
  have hp := rational_parameters ell a sigma H hell hlea has hH
  have hrpos : 0 < r := hp.2.2.1
  have hratio : 0 ≤ (1-a/sigma)/r := hp.2.2.2.2.2.1
  have hratiolt : (1-a/sigma)/r < 1 := hp.2.2.2.2.2.2
  have hD : (0 : ℚ) < (2 : ℚ)^q := by positivity
  have hx0 : 0 ≤ x := by
    dsimp only [x]
    rw [mul_div_assoc]
    exact mul_nonneg hD.le hratio
  have hxlt : x < (2 : ℚ)^q := by
    dsimp only [x]
    rw [mul_div_assoc]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hratiolt hD
  have hK : K < 2^q := (Nat.floor_lt hx0).mpr (by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hxlt)
  have hfloor : (K : ℚ) ≤ x := Nat.floor_le hx0
  have hfloor' : (K : ℚ)*r ≤ (2 : ℚ)^q*(1-a/sigma) :=
    (le_div_iff₀ hrpos).mp hfloor
  have hbelow : r*(K : ℚ)/(2 : ℚ)^q ≤ 1-a/sigma := by
    apply (div_le_iff₀ hD).mpr
    nlinarith only [hfloor']
  have hsucc : x < (K : ℚ)+1 := Nat.lt_floor_add_one x
  have hsucc' : (2 : ℚ)^q*(1-a/sigma) < ((K : ℚ)+1)*r :=
    (div_lt_iff₀ hrpos).mp hsucc
  have herr : (1-a/sigma)-r*(K : ℚ)/(2 : ℚ)^q < r/(2 : ℚ)^q := by
    apply (lt_div_iff₀ hD).mpr
    have hc : (r*(K : ℚ)/(2 : ℚ)^q)*(2 : ℚ)^q=r*(K : ℚ) :=
      div_mul_cancel₀ _ (ne_of_gt hD)
    nlinarith only [hsucc',hc]
  exact ⟨hrpos,hratio,hratiolt,hK,sub_nonneg.mpr hbelow,herr⟩

/-- Rational generation and real interpretation use exactly the same natural
floor, without an approximation or an additional correctness premise. -/
theorem nat_floor_ratCast (x : ℚ) : Nat.floor (x : ℝ)=Nat.floor x :=
  Nat.map_floor (Rat.castHom ℝ) Rat.cast_strictMono x

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurMaterialRounding
