module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochCell
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochSearch

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!

# Raw point reads from the continuous material
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

/-- The raw integer word, in units of 1/4096, at a point of the reference cell. -/
@[expose] public noncomputable def materialWord {M : ℕ} (label : Option (Fin M))
    (point : ℝ × ℝ) : ℕ :=
  ⌊4096 * (tangentialProfile point.1 * normalProfile label point.2)⌋₊

/-- Map the compact search-register address into the unit tangential arc and
the midpoint of its positive low exchange strip. -/
@[expose] public noncomputable def representativePoint {M : ℕ} (i : Fin M) : ℝ × ℝ :=
  (0, lowStart i + exchangeWidth M / 2)

/-- A cell with a candidate has positive exchange width. -/
public theorem width_pos {M : ℕ} (i : Fin M) : 0 < exchangeWidth M := by
  have : 0 < M := Nat.zero_lt_of_lt i.isLt
  unfold exchangeWidth
  positivity

/-- Every positive low exchange remains within its allocated arc. -/
public theorem low_bounds {M : ℕ} (i : Fin M) :
    (1 : ℝ) / 16 ≤ lowStart i ∧ lowStart i + exchangeWidth M ≤ 1 / 8 := by
  have hn : 0 < M := Nat.zero_lt_of_lt i.isLt
  have hi : (i : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast i.isLt
  unfold lowStart exchangeWidth
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  rw [add_assoc, ← add_div]
  have h := (div_le_iff₀ (show 0 < (16 : ℝ) * M by positivity)).2
    (show (i : ℝ) + 1 ≤ (1 / 16 : ℝ) * (16 * (M : ℝ)) by linarith only [hi])
  linarith only [h]

/-- The ordered low exchange strips have disjoint interiors and seams. -/
private theorem low_order {M : ℕ} {i j : Fin M} (hij : i < j) :
    lowStart i + exchangeWidth M ≤ lowStart j := by
  have hn : 0 < M := Nat.zero_lt_of_lt i.isLt
  have hi : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  unfold lowStart exchangeWidth
  rw [add_assoc, ← add_div]
  exact add_le_add_right (div_le_div_of_nonneg_right hi (show 0 ≤ (16 : ℝ) * M by positivity)) _

/-- The four half-open intervals changed by a single material exchange. -/
@[expose] public noncomputable def exchangeSupport {M : ℕ} (i : Fin M) : Set ℝ :=
  let u := lowStart i
  let h := exchangeWidth M
  let v := u + 3 / 8
  Set.Ioc u (u + h) ∪ Set.Ioc (-u - h) (-u) ∪
    Set.Ioc v (v + h) ∪ Set.Ioc (-v - h) (-v)

/-- At an arbitrary query point, even at a strip seam, at most one
candidate exchange can change the answer. -/
public theorem exchangeSupport_disjoint {M : ℕ} {i j : Fin M} (hij : i ≠ j)
    {y : ℝ} (hi : y ∈ exchangeSupport i) (hj : y ∈ exchangeSupport j) : False := by
  obtain ⟨hi₁, hi₂⟩ := low_bounds i
  obtain ⟨hj₁, hj₂⟩ := low_bounds j
  have hwi := width_pos i
  have hwj := width_pos j
  have hr := lt_or_gt_of_ne hij
  simp only [exchangeSupport, Set.mem_union, Set.mem_Ioc] at hi hj
  rcases hr with hij | hji
  · have ho := low_order hij
    rcases hi with ((hi | hi) | hi) | hi <;>
      rcases hj with ((hj | hj) | hj) | hj <;> linarith only [hi.1, hi.2, hj.1, hj.2,
        hi₁, hi₂, hj₁, hj₂, hwi, hwj, ho]
  · have ho := low_order hji
    rcases hi with ((hi | hi) | hi) | hi <;>
      rcases hj with ((hj | hj) | hj) | hj <;> linarith only [hi.1, hi.2, hj.1, hj.2,
        hi₁, hi₂, hj₁, hj₂, hwi, hwj, ho]

/-- The marked conductivity equals the empty conductivity outside the four
strips changed by that mark. -/
public theorem normalProfile_eq_empty_off_support {M : ℕ} (i : Fin M) (y : ℝ)
    (hy : y ∉ exchangeSupport i) :
    normalProfile (some i) y = normalProfile (none : Option (Fin M)) y := by
  simp only [exchangeSupport, Set.mem_union, not_or] at hy
  rcases hy with ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
  simp only [normalProfile, strip, Set.indicator_of_notMem h₁, Set.indicator_of_notMem h₂,
    Set.indicator_of_notMem h₃, Set.indicator_of_notMem h₄, add_zero, sub_zero]

/-- A raw point word differing from the empty word must touch its label. -/
public theorem materialWord_changes_only_on_support {M : ℕ} (i : Fin M) (point : ℝ × ℝ)
    (h : materialWord (some i) point ≠ materialWord (none : Option (Fin M)) point) :
    point.2 ∈ exchangeSupport i := by
  by_contra ho
  apply h
  unfold materialWord
  rw [normalProfile_eq_empty_off_support i point.2 ho]

/-- The word loaded by the compiled oracle is the physical material word
at the representative raw address, for every promise label. -/
public theorem materialWord_representative {M : ℕ} (label : Option (Fin M)) (i : Fin M) :
    materialWord label (representativePoint i) = representativeWord label i := by
  let y := lowStart i + exchangeWidth M / 2
  have hw := width_pos i
  obtain ⟨hl, hr⟩ := low_bounds i
  have hlow : y ∈ Set.Ioc (lowStart i) (lowStart i + exchangeWidth M) := by
    dsimp [y]
    exact ⟨by linarith, by linarith⟩
  have hbase : y ∈ Set.Ioc (-(1 / 4 : ℝ)) (1 / 4) := by
    dsimp only [y]
    exact ⟨by linarith, by linarith⟩
  have hx : tangentialProfile 0 = 1 := by
    norm_num [tangentialProfile, Set.mem_Ioc]
  have he : normalProfile (none : Option (Fin M)) y = 1 := by
    norm_num [normalProfile, strip, Set.indicator, hbase]
  have hSelf : y ∈ exchangeSupport i := by exact Or.inl (Or.inl (Or.inl hlow))
  have hm : normalProfile (some i) y = 2 := by
    have h₁ : y ∉ Set.Ioc (-lowStart i - exchangeWidth M) (-lowStart i) := by
      intro h
      dsimp [y] at h
      linarith only [h.2, hw, hl]
    have h₂ : y ∉ Set.Ioc (lowStart i + 3 / 8) (lowStart i + 3 / 8 + exchangeWidth M) := by
      intro h
      dsimp [y] at h
      linarith only [h.1, hw, hl, hr]
    have h₃ : y ∉ Set.Ioc (-(lowStart i + 3 / 8) - exchangeWidth M) (-(lowStart i + 3 / 8)) := by
      intro h
      dsimp [y] at h
      linarith only [h.2, hw, hl]
    simp only [normalProfile, strip, Set.indicator_of_mem hbase, Set.indicator_of_mem hlow,
      Set.indicator_of_notMem h₁, Set.indicator_of_notMem h₂, Set.indicator_of_notMem h₃]
    norm_num
  change ⌊4096 * (tangentialProfile 0 * normalProfile label y)⌋₊ =
    representativeWord label i
  rw [hx, one_mul]
  cases label with
  | none => norm_num [he, representativeWord]
  | some j =>
    by_cases h : j = i
    · subst j
      norm_num [hm, representativeWord]
    · have hoff : y ∉ exchangeSupport j := fun hj => exchangeSupport_disjoint h hj hSelf
      rw [normalProfile_eq_empty_off_support j y hoff, he]
      have h' : some j ≠ some i := fun h' => h (Option.some.inj h')
      norm_num [representativeWord, h']


/-- A strip evaluates to its membership indicator. -/
private theorem strip_cases (l r y : ℝ) :
    strip l r y = (if y ∈ Set.Ioc l r then 1 else 0) := by
  by_cases h : y ∈ Set.Ioc l r <;> simp [strip, h]

/-- All values of the actual normal material, including the half-open
seams, are exactly one of the two promised conductivities. -/
public theorem normalProfile_binary {M : ℕ} (label : Option (Fin M)) (y : ℝ) :
    normalProfile label y = 1 ∨ normalProfile label y = 2 := by
  cases label with
  | none =>
    simp only [normalProfile, strip_cases]
    split <;> norm_num
  | some i =>
    let u := lowStart i
    let v := u + 3/8
    let h := exchangeWidth M
    let base := Set.Ioc (-(1/4 : ℝ)) (1/4)
    let lo := Set.Ioc u (u+h)
    let loNeg := Set.Ioc (-u-h) (-u)
    let hi := Set.Ioc v (v+h)
    let hiNeg := Set.Ioc (-v-h) (-v)
    obtain ⟨hu,hu'⟩ := low_bounds i
    change 1/16 ≤ u at hu
    change u+h ≤ 1/8 at hu'
    have hl : y ∈ lo → y ∈ base := fun hy => ⟨by linarith only [hy.1,hu], by linarith only [hy.2,hu']⟩
    have hln : y ∈ loNeg → y ∈ base := fun hy => ⟨by linarith only [hy.1,hu'], by linarith only [hy.2,hu]⟩
    have hh : y ∈ hi → y ∉ base := fun hy hb => by
      have hv : u+3/8 < y := hy.1
      linarith only [hv,hb.2,hu]
    have hhn : y ∈ hiNeg → y ∉ base := fun hy hb => by
      have hv : y ≤ -(u+3/8) := hy.2
      linarith only [hv,hb.1,hu]
    have hld : y ∈ lo → y ∉ loNeg := fun hy hn => by linarith only [hy.1,hn.2,hu]
    have hhd : y ∈ hi → y ∉ hiNeg := fun hy hn => by
      have hv : u+3/8 < y := hy.1
      have hv' : y ≤ -(u+3/8) := hn.2
      linarith only [hv,hv',hu]
    simp only [normalProfile, strip_cases]
    change let q := (2 : ℝ) - (if y ∈ base then 1 else 0) +
        (if y ∈ lo then 1 else 0) + (if y ∈ loNeg then 1 else 0) -
        (if y ∈ hi then 1 else 0) - (if y ∈ hiNeg then 1 else 0); q = 1 ∨ q = 2
    split_ifs <;> norm_num <;> tauto

/-- The raw word encodes exactly the same real conductivity as the
variational form and fits in fourteen bits. -/
public theorem materialWord_exact {M : ℕ} (label : Option (Fin M)) (point : ℝ × ℝ) :
    ((materialWord label point : ℕ) : ℝ) / 4096 =
      tangentialProfile point.1 * normalProfile label point.2 ∧ materialWord label point < 2^14 := by
  rcases normalProfile_binary label point.2 with hq | hq <;>
    by_cases hp : point.1 ∈ Set.Ioc (-(1 / 4 : ℝ)) (1 / 4) <;>
    norm_num [materialWord, tangentialProfile, hp, hq]

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
