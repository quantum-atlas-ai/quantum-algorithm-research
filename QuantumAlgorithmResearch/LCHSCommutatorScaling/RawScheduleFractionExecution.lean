import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleArithmeticExecution
set_option backward.isDefEq.respectTransparency false
/-! Framed execution of the original unreduced fraction macros. Every result
uses the exact integer payload of the corresponding original writer operation. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
open BitStackMacro

def StoresPair (f : TapeFrame) (p : PairPorts) (x : RawScheduleFraction) : Prop :=
  f p.num = signedEncoding x.num ∧ f p.den = signedEncoding x.den

def PairEmpty (f : TapeFrame) (p : PairPorts) : Prop :=
  f p.num = [] ∧ f p.den = []

def PairSafe (p : PairPorts) : Prop :=
  SafeRegister p.num ∧ SafeRegister p.den ∧ p.num ≠ p.den

def PairDisjoint (p q : PairPorts) : Prop :=
  p.num ≠ q.num ∧ p.num ≠ q.den ∧ p.den ≠ q.num ∧ p.den ≠ q.den

def PairAway (p : PairPorts) (rs : List Register) : Prop :=
  p.num ∉ rs ∧ p.den ∉ rs

instance (p : PairPorts) : Decidable (PairSafe p) := by unfold PairSafe; infer_instance
instance (p q : PairPorts) : Decidable (PairDisjoint p q) := by unfold PairDisjoint; infer_instance
instance (p : PairPorts) (rs : List Register) : Decidable (PairAway p rs) := by
  unfold PairAway; infer_instance

@[simp] private theorem fraction_trace_pure_value {α : Type} (x : α) :
    (pure x : RawScheduleTrace α).value = x := rfl

@[simp] private theorem fraction_trace_bind_value {α β : Type} (x : RawScheduleTrace α)
    (f : α → RawScheduleTrace β) : (x >>= f).value = (f x.value).value := rfl

def writePair (f : TapeFrame) (p : PairPorts) (x : RawScheduleFraction) : TapeFrame :=
  Function.update (Function.update f p.num (signedEncoding x.num)) p.den (signedEncoding x.den)

theorem fraction_work_clean_update (f : TapeFrame) (r : Register) (xs : List Bool)
    (hf : WorkClean f) (hr : SafeRegister r) : WorkClean (Function.update f r xs) := by
  constructor
  · intro i
    rw [Function.update_of_ne (Ne.symm (outside_work_ne r hr.1 i))]
    exact hf.1 i
  · rw [Function.update_of_ne (Ne.symm hr.2)]
    exact hf.2

theorem work_clean_write_pair (f : TapeFrame) (p : PairPorts) (x : RawScheduleFraction)
    (hf : WorkClean f) (hp : PairSafe p) : WorkClean (writePair f p x) :=
  fraction_work_clean_update _ _ _
    (fraction_work_clean_update f p.num _ hf hp.1) hp.2.1

theorem stores_pair_update (f : TapeFrame) (p : PairPorts) (x : RawScheduleFraction)
    (r : Register) (xs : List Bool) (hf : StoresPair f p x)
    (hn : p.num ≠ r) (hd : p.den ≠ r) :
    StoresPair (Function.update f r xs) p x := by
  exact ⟨by rw [Function.update_of_ne hn]; exact hf.1,
    by rw [Function.update_of_ne hd]; exact hf.2⟩

theorem stores_pair_written (f : TapeFrame) (p : PairPorts) (x : RawScheduleFraction)
    (hp : p.num ≠ p.den) : StoresPair (writePair f p x) p x := by
  constructor
  · simp only [writePair, Function.update_of_ne hp, Function.update_self]
  · exact Function.update_self _ _ _

def fmulBudget (x y : RawScheduleFraction) : ℕ :=
  signedMacroBound .mul x.num y.num + signedMacroBound .mul x.den y.den + 1

/-- The source pairs may coincide, so the same result covers actual squaring.
Only the fresh destination is required to be disjoint from the two sources. -/
theorem fmul_executes (f : TapeFrame) (px py pz : PairPorts) (x y : RawScheduleFraction)
    (hclean : WorkClean f) (hpx : PairSafe px) (hpy : PairSafe py) (hpz : PairSafe pz)
    (hzx : PairDisjoint pz px) (hzy : PairDisjoint pz py)
    (hx : StoresPair f px x) (hy : StoresPair f py y) (hz : PairEmpty f pz) :
    ∃ n ≤ fmulBudget x y,
      Executes (fmul px py pz) f (writePair f pz (rawScheduleMul x y).value) n := by
  let f₁ := Function.update f pz.num (signedEncoding (x.num * y.num))
  let f₂ := Function.update f₁ pz.den (signedEncoding (x.den * y.den))
  obtain ⟨n₁, hn₁, he₁⟩ := signed_binary_executes f .mul px.num py.num pz.num
    x.num y.num hclean hpx.1 hpy.1 hpz.1 hx.1 hy.1 hz.1
  change Executes (signedBinary .mul px.num py.num pz.num) f f₁ n₁ at he₁
  have hc₁ : WorkClean f₁ := fraction_work_clean_update f pz.num _ hclean hpz.1
  have hx₁ : f₁ px.den = signedEncoding x.den := by
    rw [show f₁ px.den = f px.den from
      Function.update_of_ne (Ne.symm hzx.2.1) _ _]
    exact hx.2
  have hy₁ : f₁ py.den = signedEncoding y.den := by
    rw [show f₁ py.den = f py.den from
      Function.update_of_ne (Ne.symm hzy.2.1) _ _]
    exact hy.2
  have hz₁ : f₁ pz.den = [] := by
    rw [show f₁ pz.den = f pz.den from
      Function.update_of_ne (Ne.symm hpz.2.2) _ _]
    exact hz.2
  obtain ⟨n₂, hn₂, he₂⟩ := signed_binary_executes f₁ .mul px.den py.den pz.den
    x.den y.den hc₁ hpx.2.1 hpy.2.1 hpz.2.1 hx₁ hy₁ hz₁
  change Executes (signedBinary .mul px.den py.den pz.den) f₁ f₂ n₂ at he₂
  refine ⟨n₁ + (n₂ + 1), ?_, ?_⟩
  · dsimp only [fmulBudget]
    omega
  · exact Executes.seq he₁ (Executes.seq he₂ (Executes.skip f₂))

def fractionTemps : List Register := [reg 180, reg 181]

theorem pair_away_num (p : PairPorts) (rs : List Register) (h : PairAway p rs)
    (r : Register) (hr : r ∈ rs) : p.num ≠ r := by
  intro he
  exact h.1 (by simpa only [he] using hr)

theorem pair_away_den (p : PairPorts) (rs : List Register) (h : PairAway p rs)
    (r : Register) (hr : r ∈ rs) : p.den ≠ r := by
  intro he
  exact h.2 (by simpa only [he] using hr)

theorem pair_empty_update (f : TapeFrame) (p : PairPorts) (r : Register)
    (xs : List Bool) (hf : PairEmpty f p) (hn : p.num ≠ r) (hd : p.den ≠ r) :
    PairEmpty (Function.update f r xs) p := by
  exact ⟨by rw [Function.update_of_ne hn]; exact hf.1,
    by rw [Function.update_of_ne hd]; exact hf.2⟩

theorem cleared_fraction_temps (f : TapeFrame)
    (h₀ : f (reg 180) = []) (h₁ : f (reg 181) = []) :
    cleared f fractionTemps = f := by
  funext r
  rw [cleared_apply]
  by_cases h : r ∈ fractionTemps
  · have he : r = reg 180 ∨ r = reg 181 := by simpa [fractionTemps] using h
    rcases he with rfl | rfl <;> simp [h₀, h₁]
  · simp only [if_neg h]

def faddSubOp (sub : Bool) : SignedOp := if sub then .sub else .add

def faddSubBudget (sub : Bool) (x y : RawScheduleFraction) : ℕ :=
  signedMacroBound .mul x.num y.den + signedMacroBound .mul y.num x.den +
    signedMacroBound (faddSubOp sub) (x.num * y.den) (y.num * x.den) +
    signedMacroBound .mul x.den y.den +
    (signedEncoding (x.num * y.den)).length +
    (signedEncoding (y.num * x.den)).length + 5

/-- FADD and FSUB share their actual four arithmetic calls and paid temporary
cleanup. Their result remains the exact original cross-product payload. -/
theorem fadd_sub_executes (sub : Bool) (f : TapeFrame)
    (px py pz : PairPorts) (x y : RawScheduleFraction)
    (hclean : WorkClean f) (hpx : PairSafe px) (hpy : PairSafe py) (hpz : PairSafe pz)
    (hzx : PairDisjoint pz px) (hzy : PairDisjoint pz py)
    (hax : PairAway px fractionTemps) (hay : PairAway py fractionTemps)
    (haz : PairAway pz fractionTemps)
    (hx : StoresPair f px x) (hy : StoresPair f py y) (hz : PairEmpty f pz)
    (ht₀ : f (reg 180) = []) (ht₁ : f (reg 181) = []) :
    ∃ n ≤ faddSubBudget sub x y,
      Executes (if sub then fsub px py pz else fadd px py pz) f
        (writePair f pz (if sub then (rawScheduleSub x y).value
          else (rawScheduleAdd x y).value)) n := by
  let a := x.num * y.den
  let b := y.num * x.den
  let bits := signedOpBits (faddSubOp sub) a b
  let f₁ := Function.update f (reg 180) (signedEncoding a)
  let f₂ := Function.update f₁ (reg 181) (signedEncoding b)
  let f₃ := Function.update f₂ pz.num bits
  let f₄ := Function.update f₃ pz.den (signedEncoding (x.den * y.den))
  have hx₀ := pair_away_num px fractionTemps hax (reg 180) (by simp [fractionTemps])
  have hx₁ := pair_away_num px fractionTemps hax (reg 181) (by simp [fractionTemps])
  have hxd₀ := pair_away_den px fractionTemps hax (reg 180) (by simp [fractionTemps])
  have hxd₁ := pair_away_den px fractionTemps hax (reg 181) (by simp [fractionTemps])
  have hy₀ := pair_away_num py fractionTemps hay (reg 180) (by simp [fractionTemps])
  have hy₁ := pair_away_num py fractionTemps hay (reg 181) (by simp [fractionTemps])
  have hyd₀ := pair_away_den py fractionTemps hay (reg 180) (by simp [fractionTemps])
  have hyd₁ := pair_away_den py fractionTemps hay (reg 181) (by simp [fractionTemps])
  have hz₀ := pair_away_num pz fractionTemps haz (reg 180) (by simp [fractionTemps])
  have hz₁ := pair_away_num pz fractionTemps haz (reg 181) (by simp [fractionTemps])
  have hzd₀ := pair_away_den pz fractionTemps haz (reg 180) (by simp [fractionTemps])
  have hzd₁ := pair_away_den pz fractionTemps haz (reg 181) (by simp [fractionTemps])
  obtain ⟨n₁, hn₁, he₁⟩ := signed_binary_executes f .mul px.num py.den (reg 180)
    x.num y.den hclean hpx.1 hpy.2.1 (by decide) hx.1 hy.2 ht₀
  change Executes (signedBinary .mul px.num py.den (reg 180)) f f₁ n₁ at he₁
  have hc₁ : WorkClean f₁ := fraction_work_clean_update f (reg 180) _ hclean (by decide)
  have hx1 := stores_pair_update f px x (reg 180) (signedEncoding a) hx hx₀ hxd₀
  have hy1 := stores_pair_update f py y (reg 180) (signedEncoding a) hy hy₀ hyd₀
  have hz1 := pair_empty_update f pz (reg 180) (signedEncoding a) hz hz₀ hzd₀
  obtain ⟨n₂, hn₂, he₂⟩ := signed_binary_executes f₁ .mul py.num px.den (reg 181)
    y.num x.den hc₁ hpy.1 hpx.2.1 (by decide) hy1.1 hx1.2
    (by simpa only [f₁, Function.update_of_ne (by decide : reg 181 ≠ reg 180)] using ht₁)
  change Executes (signedBinary .mul py.num px.den (reg 181)) f₁ f₂ n₂ at he₂
  have hc₂ : WorkClean f₂ := fraction_work_clean_update f₁ (reg 181) _ hc₁ (by decide)
  have hx2 := stores_pair_update f₁ px x (reg 181) (signedEncoding b) hx1 hx₁ hxd₁
  have hy2 := stores_pair_update f₁ py y (reg 181) (signedEncoding b) hy1 hy₁ hyd₁
  have hz2 := pair_empty_update f₁ pz (reg 181) (signedEncoding b) hz1 hz₁ hzd₁
  have ha : f₂ (reg 180) = signedEncoding a := by
    simp only [f₂, Function.update_of_ne (by decide : reg 180 ≠ reg 181),
      f₁, Function.update_self]
  have hb : f₂ (reg 181) = signedEncoding b := Function.update_self _ _ _
  obtain ⟨n₃, hn₃, he₃⟩ := signed_binary_executes f₂ (faddSubOp sub)
    (reg 180) (reg 181) pz.num a b hc₂ (by decide) (by decide) hpz.1 ha hb hz2.1
  change Executes (signedBinary (faddSubOp sub) (reg 180) (reg 181) pz.num)
    f₂ f₃ n₃ at he₃
  have hc₃ : WorkClean f₃ := fraction_work_clean_update f₂ pz.num _ hc₂ hpz.1
  have hxd : f₃ px.den = signedEncoding x.den := by
    simpa only [f₃, Function.update_of_ne (Ne.symm hzx.2.1)] using hx2.2
  have hyd : f₃ py.den = signedEncoding y.den := by
    simpa only [f₃, Function.update_of_ne (Ne.symm hzy.2.1)] using hy2.2
  have hzd : f₃ pz.den = [] := by
    simpa only [f₃, Function.update_of_ne (Ne.symm hpz.2.2)] using hz2.2
  obtain ⟨n₄, hn₄, he₄⟩ := signed_binary_executes f₃ .mul px.den py.den pz.den
    x.den y.den hc₃ hpx.2.1 hpy.2.1 hpz.2.1 hxd hyd hzd
  change Executes (signedBinary .mul px.den py.den pz.den) f₃ f₄ n₄ at he₄
  have hfinal : cleared f₄ fractionTemps =
      writePair f pz (if sub then (rawScheduleSub x y).value
        else (rawScheduleAdd x y).value) := by
    dsimp only [f₄, f₃]
    rw [cleared_update_outside _ _ _ _ haz.2,
      cleared_update_outside _ _ _ _ haz.1]
    dsimp only [f₂, f₁]
    rw [cleared_update_inside _ _ _ _ (by simp [fractionTemps]),
      cleared_update_inside _ _ _ _ (by simp [fractionTemps]),
      cleared_fraction_temps f ht₀ ht₁]
    cases sub <;> rfl
  have hec := clear_many_executes f₄ fractionTemps
  have hfa : f₄ (reg 180) = signedEncoding a := by
    simp only [f₄, f₃, Function.update_of_ne (Ne.symm hzd₀),
      Function.update_of_ne (Ne.symm hz₀), ha]
  have hfb : f₄ (reg 181) = signedEncoding b := by
    simp only [f₄, f₃, Function.update_of_ne (Ne.symm hzd₁),
      Function.update_of_ne (Ne.symm hz₁), hb]
  have hcost : clearingCost f₄ fractionTemps =
      (signedEncoding a).length + (signedEncoding b).length + 5 := by
    simp only [fractionTemps, clearingCost, hfa,
      Function.update_of_ne (by decide : reg 181 ≠ reg 180), hfb]
    omega
  rw [hfinal] at hec
  have he := Executes.seq he₁ (Executes.seq he₂ (Executes.seq he₃ (Executes.seq he₄ hec)))
  refine ⟨n₁ + (n₂ + (n₃ + (n₄ + clearingCost f₄ fractionTemps))), ?_, ?_⟩
  · dsimp only [faddSubBudget]
    rw [hcost]
    dsimp only [a, b] at hn₃ ⊢
    omega
  · cases sub <;> exact he

theorem fadd_executes (f : TapeFrame) (px py pz : PairPorts) (x y : RawScheduleFraction)
    (hclean : WorkClean f) (hpx : PairSafe px) (hpy : PairSafe py) (hpz : PairSafe pz)
    (hzx : PairDisjoint pz px) (hzy : PairDisjoint pz py)
    (hax : PairAway px fractionTemps) (hay : PairAway py fractionTemps)
    (haz : PairAway pz fractionTemps)
    (hx : StoresPair f px x) (hy : StoresPair f py y) (hz : PairEmpty f pz)
    (ht₀ : f (reg 180) = []) (ht₁ : f (reg 181) = []) :
    ∃ n ≤ faddSubBudget false x y,
      Executes (fadd px py pz) f (writePair f pz (rawScheduleAdd x y).value) n :=
  fadd_sub_executes false f px py pz x y hclean hpx hpy hpz hzx hzy
    hax hay haz hx hy hz ht₀ ht₁

theorem fsub_executes (f : TapeFrame) (px py pz : PairPorts) (x y : RawScheduleFraction)
    (hclean : WorkClean f) (hpx : PairSafe px) (hpy : PairSafe py) (hpz : PairSafe pz)
    (hzx : PairDisjoint pz px) (hzy : PairDisjoint pz py)
    (hax : PairAway px fractionTemps) (hay : PairAway py fractionTemps)
    (haz : PairAway pz fractionTemps)
    (hx : StoresPair f px x) (hy : StoresPair f py y) (hz : PairEmpty f pz)
    (ht₀ : f (reg 180) = []) (ht₁ : f (reg 181) = []) :
    ∃ n ≤ faddSubBudget true x y,
      Executes (fsub px py pz) f (writePair f pz (rawScheduleSub x y).value) n :=
  fadd_sub_executes true f px py pz x y hclean hpx hpy hpz hzx hzy
    hax hay haz hx hy hz ht₀ ht₁

theorem cleared_eq_self_of_empty (f : TapeFrame) (rs : List Register)
    (hf : ∀ r ∈ rs, f r = []) : cleared f rs = f := by
  funext r
  rw [cleared_apply]
  by_cases hr : r ∈ rs
  · simp only [if_pos hr, hf r hr]
  · simp only [if_neg hr]

theorem copy_signed_executes (f : TapeFrame) (src dst : Register) (z : ℤ)
    (hs : SafeRegister src) (hd : SafeRegister dst)
    (hx : f src = signedEncoding z) (he : f dst = []) (hf : f (reg 188) = []) :
    Executes (copy src dst) f (Function.update f dst (signedEncoding z))
      (5 * (signedEncoding z).length + 3) := by
  have hsd : src ≠ dst := by
    intro h
    rw [h, he] at hx
    simp [signedEncoding, rawScheduleSignedEncoding] at hx
  simpa only [hx] using copy_executes f src dst hsd hs.2 hd.2 he hf

theorem branch_bit_executes (f : TapeFrame) (flag : Register) (b : Bool)
    (no yes : Command) (g : TapeFrame) (n : ℕ) (hf : f flag = [b])
    (he : Executes (if b then yes else no) (Function.update f flag []) g n) :
    Executes (branch flag no yes) f g (n + 1) := by
  cases b with
  | false => exact Executes.zero hf he
  | true => exact Executes.one hf he

private theorem abs_payload (x : RawScheduleFraction) :
    (rawScheduleAbs x).value =
      ⟨if x.num ≤ 0 then -x.num else x.num, x.den⟩ := by
  by_cases hn : x.num ≤ 0 <;>
    simp [rawScheduleAbs, rawScheduleCall, IntegerDyadicCall.value, hn]

def absTemps : List Register := [reg 180, reg 182]

def fabsBudget (x : RawScheduleFraction) : ℕ :=
  signedMacroBound .le x.num 0 + signedMacroBound .sub 0 x.num +
    5 * (signedEncoding (rawScheduleAbs x).value.num).length +
    5 * (signedEncoding x.den).length + (signedEncoding (-x.num)).length + 12

theorem fabs_executes (f : TapeFrame) (px pz : PairPorts) (x : RawScheduleFraction)
    (hclean : WorkClean f) (hpx : PairSafe px) (hpz : PairSafe pz)
    (hzx : PairDisjoint pz px) (hax : PairAway px absTemps) (haz : PairAway pz absTemps)
    (hx : StoresPair f px x) (hz : PairEmpty f pz)
    (hzero : f (reg 151) = signedEncoding 0)
    (ht : f (reg 180) = []) (hflag : f (reg 182) = []) :
    ∃ n ≤ fabsBudget x,
      Executes (fabs px pz) f (writePair f pz (rawScheduleAbs x).value) n := by
  let z := (rawScheduleAbs x).value
  let f₁ := Function.update f (reg 182) [decide (x.num ≤ 0)]
  let f₂ := Function.update f₁ (reg 180) (signedEncoding (-x.num))
  let fb := Function.update f₂ (reg 182) []
  let f₃ := Function.update fb pz.num (signedEncoding z.num)
  let f₄ := Function.update f₃ pz.den (signedEncoding x.den)
  have hxn0 := pair_away_num px absTemps hax (reg 180) (by simp [absTemps])
  have hxn2 := pair_away_num px absTemps hax (reg 182) (by simp [absTemps])
  have hxd0 := pair_away_den px absTemps hax (reg 180) (by simp [absTemps])
  have hxd2 := pair_away_den px absTemps hax (reg 182) (by simp [absTemps])
  have hzn0 := pair_away_num pz absTemps haz (reg 180) (by simp [absTemps])
  have hzn2 := pair_away_num pz absTemps haz (reg 182) (by simp [absTemps])
  have hzd0 := pair_away_den pz absTemps haz (reg 180) (by simp [absTemps])
  have hzd2 := pair_away_den pz absTemps haz (reg 182) (by simp [absTemps])
  obtain ⟨n₁, hn₁, he₁⟩ := signed_binary_executes f .le px.num (reg 151) (reg 182)
    x.num 0 hclean hpx.1 (by decide) (by decide) hx.1 hzero hflag
  change Executes (signedBinary .le px.num (reg 151) (reg 182)) f f₁ n₁ at he₁
  have hc₁ : WorkClean f₁ := fraction_work_clean_update f (reg 182) _ hclean (by decide)
  have hx1 := stores_pair_update f px x (reg 182) [decide (x.num ≤ 0)] hx hxn2 hxd2
  have hz1 := pair_empty_update f pz (reg 182) [decide (x.num ≤ 0)] hz hzn2 hzd2
  obtain ⟨n₂, hn₂, he₂⟩ := signed_binary_executes f₁ .sub (reg 151) px.num (reg 180)
    0 x.num hc₁ (by decide) hpx.1 (by decide)
    (by simpa only [f₁, Function.update_of_ne (by decide : reg 151 ≠ reg 182)] using hzero)
    hx1.1
    (by simpa only [f₁, Function.update_of_ne (by decide : reg 180 ≠ reg 182)] using ht)
  simp only [signedOpBits, signedOpValue, zero_sub] at he₂
  change Executes (signedBinary .sub (reg 151) px.num (reg 180)) f₁ f₂ n₂ at he₂
  have hc₂ : WorkClean f₂ := fraction_work_clean_update f₁ (reg 180) _ hc₁ (by decide)
  have hx2 := stores_pair_update f₁ px x (reg 180) (signedEncoding (-x.num)) hx1 hxn0 hxd0
  have hz2 := pair_empty_update f₁ pz (reg 180) (signedEncoding (-x.num)) hz1 hzn0 hzd0
  have hcb : WorkClean fb := fraction_work_clean_update f₂ (reg 182) [] hc₂ (by decide)
  have hxb := stores_pair_update f₂ px x (reg 182) [] hx2 hxn2 hxd2
  have hzb := pair_empty_update f₂ pz (reg 182) [] hz2 hzn2 hzd2
  have hflag₂ : f₂ (reg 182) = [decide (x.num ≤ 0)] := by
    simp only [f₂, Function.update_of_ne (by decide : reg 182 ≠ reg 180),
      f₁, Function.update_self]
  have hneg : fb (reg 180) = signedEncoding (-x.num) := by
    simp only [fb, Function.update_of_ne (by decide : reg 180 ≠ reg 182),
      f₂, Function.update_self]
  have hecopy : Executes
      (if decide (x.num ≤ 0) then copy (reg 180) pz.num else copy px.num pz.num)
      fb f₃ (5 * (signedEncoding z.num).length + 3) := by
    by_cases hn : x.num ≤ 0
    · have hznum : z.num = -x.num := by simp [z, abs_payload, hn]
      simpa only [hn, decide_true, if_true, f₃, hznum] using
        copy_signed_executes fb (reg 180) pz.num (-x.num)
          (by decide) hpz.1 hneg hzb.1 hcb.2
    · have hznum : z.num = x.num := by simp [z, abs_payload, hn]
      simpa only [hn, decide_false, Bool.false_eq_true, ite_false, f₃, hznum] using
        copy_signed_executes fb px.num pz.num x.num hpx.1 hpz.1 hxb.1 hzb.1 hcb.2
  have heb := branch_bit_executes f₂ (reg 182) (decide (x.num ≤ 0))
    (copy px.num pz.num) (copy (reg 180) pz.num) f₃
    (5 * (signedEncoding z.num).length + 3) hflag₂ hecopy
  have hc₃ : WorkClean f₃ := fraction_work_clean_update fb pz.num _ hcb hpz.1
  have hxd : f₃ px.den = signedEncoding x.den := by
    simpa only [f₃, Function.update_of_ne (Ne.symm hzx.2.1)] using hxb.2
  have hzd : f₃ pz.den = [] := by
    simpa only [f₃, Function.update_of_ne (Ne.symm hpz.2.2)] using hzb.2
  have hed := copy_signed_executes f₃ px.den pz.den x.den hpx.2.1 hpz.2.1 hxd hzd hc₃.2
  change Executes (copy px.den pz.den) f₃ f₄ (5 * (signedEncoding x.den).length + 3) at hed
  have hec := clear_many_executes f₄ absTemps
  have hfinal : cleared f₄ absTemps = writePair f pz z := by
    dsimp only [f₄, f₃]
    rw [cleared_update_outside _ _ _ _ haz.2, cleared_update_outside _ _ _ _ haz.1]
    dsimp only [fb, f₂, f₁]
    rw [cleared_update_inside _ _ _ _ (by simp [absTemps]),
      cleared_update_inside _ _ _ _ (by simp [absTemps]),
      cleared_update_inside _ _ _ _ (by simp [absTemps])]
    rw [cleared_eq_self_of_empty f absTemps (by
      intro r hr
      rcases (show r = reg 180 ∨ r = reg 182 by simpa [absTemps] using hr) with rfl | rfl
      · exact ht
      · exact hflag)]
    have hzdval : z.den = x.den := by dsimp only [z]; rw [abs_payload]
    simp only [writePair, hzdval]
  have hft : f₄ (reg 180) = signedEncoding (-x.num) := by
    simp only [f₄, f₃, Function.update_of_ne (Ne.symm hzd0),
      Function.update_of_ne (Ne.symm hzn0), hneg]
  have hff : f₄ (reg 182) = [] := by
    simp only [f₄, f₃, Function.update_of_ne (Ne.symm hzd2),
      Function.update_of_ne (Ne.symm hzn2), fb, Function.update_self]
  have hcost : clearingCost f₄ absTemps = (signedEncoding (-x.num)).length + 5 := by
    simp only [absTemps, clearingCost, hft,
      Function.update_of_ne (by decide : reg 182 ≠ reg 180), hff, List.length_nil]
  rw [hfinal] at hec
  have he := Executes.seq he₁ (Executes.seq he₂ (Executes.seq heb (Executes.seq hed hec)))
  refine ⟨n₁ + (n₂ + ((5 * (signedEncoding z.num).length + 3 + 1) +
    ((5 * (signedEncoding x.den).length + 3) + clearingCost f₄ absTemps))), ?_, ?_⟩
  · dsimp only [fabsBudget]
    rw [hcost]
    dsimp only [z]
    omega
  · exact he

theorem write_pair_update_outside (f : TapeFrame) (p : PairPorts)
    (x : RawScheduleFraction) (r : Register) (bits : List Bool)
    (hn : p.num ≠ r) (hd : p.den ≠ r) :
    Function.update (writePair f p x) r bits =
      writePair (Function.update f r bits) p x := by
  funext i
  by_cases hi : i = r
  · subst i; simp [writePair, Function.update_of_ne (Ne.symm hn),
      Function.update_of_ne (Ne.symm hd)]
  · simp only [Function.update_of_ne hi, writePair]
    by_cases hid : i = p.den
    · subst i; simp
    · simp only [Function.update_of_ne hid]
      by_cases hin : i = p.num
      · subst i; simp
      · simp only [Function.update_of_ne hin, Function.update_of_ne hi]

theorem copy_pair_then_executes (f : TapeFrame) (sn sd : Register) (pz : PairPorts)
    (z : RawScheduleFraction) (tail : Command) (g : TapeFrame) (n : ℕ)
    (hc : WorkClean f) (hsn : SafeRegister sn) (hsd : SafeRegister sd)
    (hpz : PairSafe pz) (hsdn : sd ≠ pz.num)
    (hn : f sn = signedEncoding z.num) (hd : f sd = signedEncoding z.den)
    (hz : PairEmpty f pz) (he : Executes tail (writePair f pz z) g n) :
    Executes (.seq (copy sn pz.num) (.seq (copy sd pz.den) tail)) f g
      ((5 * (signedEncoding z.num).length + 3) +
        ((5 * (signedEncoding z.den).length + 3) + n)) := by
  have hen := copy_signed_executes f sn pz.num z.num hsn hpz.1 hn hz.1 hc.2
  let f₁ := Function.update f pz.num (signedEncoding z.num)
  have hc₁ := fraction_work_clean_update f pz.num (signedEncoding z.num) hc hpz.1
  have hsd₁ : f₁ sd = signedEncoding z.den := by
    simpa only [f₁, Function.update_of_ne hsdn] using hd
  have hzd₁ : f₁ pz.den = [] := by
    simpa only [f₁, Function.update_of_ne (Ne.symm hpz.2.2)] using hz.2
  have hed := copy_signed_executes f₁ sd pz.den z.den hsd hpz.2.1 hsd₁ hzd₁ hc₁.2
  exact Executes.seq hen (Executes.seq hed he)

private theorem inv_payload (x : RawScheduleFraction) :
    (rawScheduleInv x).value =
      if x.num ≤ 0 then (if 0 ≤ x.num then ⟨0, 1⟩ else ⟨-x.den, -x.num⟩)
      else ⟨x.den, x.num⟩ := by
  by_cases hn : x.num ≤ 0 <;> by_cases hp : 0 ≤ x.num <;>
    simp [rawScheduleInv, rawScheduleCall, IntegerDyadicCall.value, rawScheduleInteger, hn, hp]

def inverseTemps : List Register := [reg 180, reg 181, reg 182, reg 183]

def finvBudget (x : RawScheduleFraction) : ℕ :=
  signedMacroBound .le x.num 0 + signedMacroBound .le 0 x.num +
  signedMacroBound .sub 0 x.num + signedMacroBound .sub 0 x.den +
  5 * (signedEncoding (rawScheduleInv x).value.num).length +
  5 * (signedEncoding (rawScheduleInv x).value.den).length +
  (signedEncoding (-x.num)).length + (signedEncoding (-x.den)).length + 20

theorem finv_executes (f : TapeFrame) (px pz : PairPorts) (x : RawScheduleFraction)
    (hclean : WorkClean f) (hpx : PairSafe px) (hpz : PairSafe pz)
    (hzx : PairDisjoint pz px)
    (hax : PairAway px inverseTemps) (haz : PairAway pz inverseTemps)
    (hx : StoresPair f px x) (hz : PairEmpty f pz)
    (hzero : f (reg 151) = signedEncoding 0)
    (ht : ∀ r ∈ inverseTemps, f r = []) :
    ∃ n ≤ finvBudget x,
      Executes (finv px pz) f (writePair f pz (rawScheduleInv x).value) n := by
  let z := (rawScheduleInv x).value
  let f₁ := Function.update f (reg 182) [decide (x.num ≤ 0)]
  let f₂ := Function.update f₁ (reg 183) [decide (0 ≤ x.num)]
  let f₃ := Function.update f₂ (reg 180) (signedEncoding (-x.num))
  let f₄ := Function.update f₃ (reg 181) (signedEncoding (-x.den))
  let fb := Function.update f₄ (reg 182) []
  let fc := Function.update fb (reg 183) []
  have hxn : ∀ r ∈ inverseTemps, px.num ≠ r := fun r hr => pair_away_num px _ hax r hr
  have hxd : ∀ r ∈ inverseTemps, px.den ≠ r := fun r hr => pair_away_den px _ hax r hr
  have hzn : ∀ r ∈ inverseTemps, pz.num ≠ r := fun r hr => pair_away_num pz _ haz r hr
  have hzd : ∀ r ∈ inverseTemps, pz.den ≠ r := fun r hr => pair_away_den pz _ haz r hr
  have hm₀ : reg 180 ∈ inverseTemps := by simp [inverseTemps]
  have hm₁ : reg 181 ∈ inverseTemps := by simp [inverseTemps]
  have hm₂ : reg 182 ∈ inverseTemps := by simp [inverseTemps]
  have hm₃ : reg 183 ∈ inverseTemps := by simp [inverseTemps]
  obtain ⟨n₁, hn₁, he₁⟩ := signed_binary_executes f .le px.num (reg 151) (reg 182)
    x.num 0 hclean hpx.1 (by decide) (by decide) hx.1 hzero (ht _ hm₂)
  change Executes (signedBinary .le px.num (reg 151) (reg 182)) f f₁ n₁ at he₁
  have hc₁ := fraction_work_clean_update f (reg 182) [decide (x.num ≤ 0)] hclean (by decide)
  have hx₁ := stores_pair_update f px x (reg 182) [decide (x.num ≤ 0)] hx (hxn _ hm₂) (hxd _ hm₂)
  have hz₁ := pair_empty_update f pz (reg 182) [decide (x.num ≤ 0)] hz (hzn _ hm₂) (hzd _ hm₂)
  obtain ⟨n₂, hn₂, he₂⟩ := signed_binary_executes f₁ .le (reg 151) px.num (reg 183)
    0 x.num hc₁ (by decide) hpx.1 (by decide)
    (by simpa only [f₁, Function.update_of_ne (by decide : reg 151 ≠ reg 182)] using hzero)
    hx₁.1
    (by simpa only [f₁, Function.update_of_ne (by decide : reg 183 ≠ reg 182)] using ht _ hm₃)
  change Executes (signedBinary .le (reg 151) px.num (reg 183)) f₁ f₂ n₂ at he₂
  have hc₂ := fraction_work_clean_update f₁ (reg 183) [decide (0 ≤ x.num)] hc₁ (by decide)
  have hx₂ := stores_pair_update f₁ px x (reg 183) [decide (0 ≤ x.num)] hx₁ (hxn _ hm₃) (hxd _ hm₃)
  have hz₂ := pair_empty_update f₁ pz (reg 183) [decide (0 ≤ x.num)] hz₁ (hzn _ hm₃) (hzd _ hm₃)
  have hzero₂ : f₂ (reg 151) = signedEncoding 0 := by
    simp only [f₂, f₁, Function.update_of_ne (by decide : reg 151 ≠ reg 183),
      Function.update_of_ne (by decide : reg 151 ≠ reg 182), hzero]
  obtain ⟨n₃, hn₃, he₃⟩ := signed_binary_executes f₂ .sub (reg 151) px.num (reg 180)
    0 x.num hc₂ (by decide) hpx.1 (by decide) hzero₂ hx₂.1
    (by simpa only [f₂, f₁, Function.update_of_ne (by decide : reg 180 ≠ reg 183),
      Function.update_of_ne (by decide : reg 180 ≠ reg 182)] using ht _ hm₀)
  simp only [signedOpBits, signedOpValue, zero_sub] at he₃
  change Executes (signedBinary .sub (reg 151) px.num (reg 180)) f₂ f₃ n₃ at he₃
  have hc₃ := fraction_work_clean_update f₂ (reg 180) (signedEncoding (-x.num)) hc₂ (by decide)
  have hx₃ := stores_pair_update f₂ px x (reg 180) (signedEncoding (-x.num)) hx₂ (hxn _ hm₀) (hxd _ hm₀)
  have hz₃ := pair_empty_update f₂ pz (reg 180) (signedEncoding (-x.num)) hz₂ (hzn _ hm₀) (hzd _ hm₀)
  obtain ⟨n₄, hn₄, he₄⟩ := signed_binary_executes f₃ .sub (reg 151) px.den (reg 181)
    0 x.den hc₃ (by decide) hpx.2.1 (by decide)
    (by simpa only [f₃, Function.update_of_ne (by decide : reg 151 ≠ reg 180)] using hzero₂)
    hx₃.2
    (by simpa only [f₃, f₂, f₁,
      Function.update_of_ne (by decide : reg 181 ≠ reg 180),
      Function.update_of_ne (by decide : reg 181 ≠ reg 183),
      Function.update_of_ne (by decide : reg 181 ≠ reg 182)] using ht _ hm₁)
  simp only [signedOpBits, signedOpValue, zero_sub] at he₄
  change Executes (signedBinary .sub (reg 151) px.den (reg 181)) f₃ f₄ n₄ at he₄
  have hc₄ := fraction_work_clean_update f₃ (reg 181) (signedEncoding (-x.den)) hc₃ (by decide)
  have hx₄ := stores_pair_update f₃ px x (reg 181) (signedEncoding (-x.den)) hx₃ (hxn _ hm₁) (hxd _ hm₁)
  have hz₄ := pair_empty_update f₃ pz (reg 181) (signedEncoding (-x.den)) hz₃ (hzn _ hm₁) (hzd _ hm₁)
  have hcb := fraction_work_clean_update f₄ (reg 182) [] hc₄ (by decide)
  have hxb := stores_pair_update f₄ px x (reg 182) [] hx₄ (hxn _ hm₂) (hxd _ hm₂)
  have hzb := pair_empty_update f₄ pz (reg 182) [] hz₄ (hzn _ hm₂) (hzd _ hm₂)
  have hcc := fraction_work_clean_update fb (reg 183) [] hcb (by decide)
  have hzc := pair_empty_update fb pz (reg 183) [] hzb (hzn _ hm₃) (hzd _ hm₃)
  have hflag₂ : f₄ (reg 182) = [decide (x.num ≤ 0)] := by
    simp only [f₄, f₃, f₂, f₁, Function.update_of_ne (by decide : reg 182 ≠ reg 181),
      Function.update_of_ne (by decide : reg 182 ≠ reg 180),
      Function.update_of_ne (by decide : reg 182 ≠ reg 183), Function.update_self]
  have hflag₃ : fb (reg 183) = [decide (0 ≤ x.num)] := by
    simp only [fb, f₄, f₃, f₂, Function.update_of_ne (by decide : reg 183 ≠ reg 182),
      Function.update_of_ne (by decide : reg 183 ≠ reg 181),
      Function.update_of_ne (by decide : reg 183 ≠ reg 180), Function.update_self]
  have hnegnum : fc (reg 180) = signedEncoding (-x.num) := by
    simp only [fc, fb, f₄, f₃,
      Function.update_of_ne (by decide : reg 180 ≠ reg 183),
      Function.update_of_ne (by decide : reg 180 ≠ reg 182),
      Function.update_of_ne (by decide : reg 180 ≠ reg 181), Function.update_self]
  have hnegden : fc (reg 181) = signedEncoding (-x.den) := by
    simp only [fc, fb, f₄,
      Function.update_of_ne (by decide : reg 181 ≠ reg 183),
      Function.update_of_ne (by decide : reg 181 ≠ reg 182), Function.update_self]
  let positive := seqs [copy px.den pz.num, copy px.num pz.den, clear (reg 183)]
  let negative := seqs [copy (reg 181) pz.num, copy (reg 180) pz.den]
  let zero := seqs [constSigned pz.num 0, constSigned pz.den 1]
  have hbranch : ∃ nb ≤ 5 * (signedEncoding z.num).length +
      5 * (signedEncoding z.den).length + 11,
      Executes (branch (reg 182) positive (branch (reg 183) negative zero))
        f₄ (writePair fc pz z) nb := by
    by_cases hn : x.num ≤ 0
    · by_cases hp : 0 ≤ x.num
      · have hzval : z = ⟨0, 1⟩ := by simp [z, inv_payload, hn, hp]
        have hen := const_signed_executes fc pz.num 0 hzc.1
        have hden : (Function.update fc pz.num (signedEncoding 0)) pz.den = [] := by
          simpa only [Function.update_of_ne (Ne.symm hpz.2.2)] using hzc.2
        have hed := const_signed_executes (Function.update fc pz.num (signedEncoding 0))
          pz.den 1 hden
        have hez := Executes.seq hen (Executes.seq hed
          (Executes.skip (writePair fc pz ⟨0, 1⟩)))
        have hei := branch_bit_executes fb (reg 183) true negative zero
          (writePair fc pz z) (2 * (signedEncoding 0).length + 1 +
            (2 * (signedEncoding 1).length + 1 + 1))
          (by simpa only [hp, decide_true] using hflag₃)
          (by simpa only [if_true, hzval, zero, seqs, List.foldr_cons,
            List.foldr_nil, fc] using hez)
        have heo := branch_bit_executes f₄ (reg 182) true positive
          (branch (reg 183) negative zero) (writePair fc pz z) _
          (by simpa only [hn, decide_true] using hflag₂) (by simpa only [if_true] using hei)
        refine ⟨_, ?_, heo⟩
        simp only [hzval]
        omega
      · have hzval : z = ⟨-x.den, -x.num⟩ := by simp [z, inv_payload, hn, hp]
        have hen := copy_pair_then_executes fc (reg 181) (reg 180) pz
          ⟨-x.den, -x.num⟩ .skip (writePair fc pz ⟨-x.den, -x.num⟩) 1
          hcc (by decide) (by decide) hpz (Ne.symm (hzn _ hm₀)) hnegden hnegnum hzc
          (Executes.skip _)
        have hei := branch_bit_executes fb (reg 183) false negative zero
          (writePair fc pz z) _ (by simpa only [hp, decide_false] using hflag₃)
          (by simpa only [Bool.false_eq_true, ite_false, hzval, negative, seqs,
            List.foldr_cons, List.foldr_nil, fc] using hen)
        have heo := branch_bit_executes f₄ (reg 182) true positive
          (branch (reg 183) negative zero) (writePair fc pz z) _
          (by simpa only [hn, decide_true] using hflag₂) (by simpa only [if_true] using hei)
        refine ⟨_, ?_, heo⟩
        simp only [hzval]
        omega
    · have hzval : z = ⟨x.den, x.num⟩ := by simp [z, inv_payload, hn]
      let zp : RawScheduleFraction := ⟨x.den, x.num⟩
      have hf3 : (writePair fb pz zp) (reg 183) = [decide (0 ≤ x.num)] := by
        simpa only [writePair, Function.update_of_ne (Ne.symm (hzd _ hm₃)),
          Function.update_of_ne (Ne.symm (hzn _ hm₃))] using hflag₃
      have heclear := clear_executes (writePair fb pz zp) (reg 183)
      rw [hf3] at heclear
      have hcomm := write_pair_update_outside fb pz zp (reg 183) [] (hzn _ hm₃) (hzd _ hm₃)
      rw [hcomm] at heclear
      have htail := Executes.seq heclear (Executes.skip (writePair fc pz zp))
      have hep := copy_pair_then_executes fb px.den px.num pz zp
        (.seq (clear (reg 183)) .skip) (writePair fc pz zp) (3 + 1)
        hcb hpx.2.1 hpx.1 hpz (Ne.symm hzx.1) hxb.2 hxb.1 hzb htail
      have heo := branch_bit_executes f₄ (reg 182) false positive
        (branch (reg 183) negative zero) (writePair fc pz z) _
        (by simpa only [hn, decide_false] using hflag₂)
        (by simpa only [Bool.false_eq_true, ite_false, hzval, zp, positive, seqs,
          List.foldr_cons, List.foldr_nil, fb] using hep)
      refine ⟨_, ?_, heo⟩
      simp only [hzval]
      omega
  obtain ⟨nb, hnb, heb⟩ := hbranch
  let fo := writePair fc pz z
  have hec := clear_many_executes fo inverseTemps
  have hfinal : cleared fo inverseTemps = writePair f pz z := by
    dsimp only [fo, writePair]
    rw [cleared_update_outside _ _ _ _ haz.2, cleared_update_outside _ _ _ _ haz.1]
    dsimp only [fc, fb, f₄, f₃, f₂, f₁]
    repeat rw [cleared_update_inside _ _ _ _ (by simp [inverseTemps])]
    rw [cleared_eq_self_of_empty f inverseTemps ht]
  have htmp₀ : fo (reg 180) = signedEncoding (-x.num) := by
    simp only [fo, writePair, Function.update_of_ne (Ne.symm (hzd _ hm₀)),
      Function.update_of_ne (Ne.symm (hzn _ hm₀)), hnegnum]
  have htmp₁ : fo (reg 181) = signedEncoding (-x.den) := by
    simp only [fo, writePair, Function.update_of_ne (Ne.symm (hzd _ hm₁)),
      Function.update_of_ne (Ne.symm (hzn _ hm₁)), hnegden]
  have htmp₂ : fo (reg 182) = [] := by
    simp only [fo, writePair, Function.update_of_ne (Ne.symm (hzd _ hm₂)),
      Function.update_of_ne (Ne.symm (hzn _ hm₂)), fc, fb,
      Function.update_of_ne (by decide : reg 182 ≠ reg 183), Function.update_self]
  have htmp₃ : fo (reg 183) = [] := by
    simp only [fo, writePair, Function.update_of_ne (Ne.symm (hzd _ hm₃)),
      Function.update_of_ne (Ne.symm (hzn _ hm₃)), fc, Function.update_self]
  have hcost : clearingCost fo inverseTemps =
      (signedEncoding (-x.num)).length + (signedEncoding (-x.den)).length + 9 := by
    simp only [inverseTemps, clearingCost, htmp₀, htmp₁, htmp₂, htmp₃,
      Function.update_of_ne (by decide : reg 181 ≠ reg 180),
      Function.update_of_ne (by decide : reg 182 ≠ reg 180),
      Function.update_of_ne (by decide : reg 182 ≠ reg 181),
      Function.update_of_ne (by decide : reg 183 ≠ reg 180),
      Function.update_of_ne (by decide : reg 183 ≠ reg 181),
      Function.update_of_ne (by decide : reg 183 ≠ reg 182), List.length_nil]
    omega
  rw [hfinal] at hec
  refine ⟨n₁ + (n₂ + (n₃ + (n₄ + (nb + clearingCost fo inverseTemps)))), ?_, ?_⟩
  · dsimp only [finvBudget]
    rw [hcost]
    dsimp only [z] at hnb
    omega
  · exact Executes.seq he₁ (Executes.seq he₂ (Executes.seq he₃
      (Executes.seq he₄ (Executes.seq heb hec))))

def divisionTemps : List Register := [reg 186, reg 187]

def inversePair : PairPorts := ⟨reg 186, reg 187⟩

def fdivBudget (x y : RawScheduleFraction) : ℕ :=
  finvBudget y + fmulBudget x (rawScheduleInv y).value +
    (signedEncoding (rawScheduleInv y).value.num).length +
    (signedEncoding (rawScheduleInv y).value.den).length + 5

theorem fdiv_executes (f : TapeFrame) (px py pz : PairPorts) (x y : RawScheduleFraction)
    (hclean : WorkClean f) (hpx : PairSafe px) (hpy : PairSafe py) (hpz : PairSafe pz)
    (hzx : PairDisjoint pz px)
    (hax : PairAway px divisionTemps) (hay : PairAway py divisionTemps)
    (haz : PairAway pz divisionTemps) (hayt : PairAway py inverseTemps)
    (hx : StoresPair f px x) (hy : StoresPair f py y) (hz : PairEmpty f pz)
    (hzero : f (reg 151) = signedEncoding 0)
    (ht : ∀ r ∈ inverseTemps, f r = [])
    (hi : PairEmpty f inversePair) :
    ∃ n ≤ fdivBudget x y,
      Executes (fdiv px py pz) f (writePair f pz (rawScheduleDiv x y).value) n := by
  let iy := (rawScheduleInv y).value
  let z := (rawScheduleMul x iy).value
  let f₁ := writePair f inversePair iy
  let f₂ := writePair f₁ pz z
  have hxn₆ := pair_away_num px divisionTemps hax (reg 186) (by simp [divisionTemps])
  have hxn₇ := pair_away_num px divisionTemps hax (reg 187) (by simp [divisionTemps])
  have hxd₆ := pair_away_den px divisionTemps hax (reg 186) (by simp [divisionTemps])
  have hxd₇ := pair_away_den px divisionTemps hax (reg 187) (by simp [divisionTemps])
  have hyn₆ := pair_away_num py divisionTemps hay (reg 186) (by simp [divisionTemps])
  have hyn₇ := pair_away_num py divisionTemps hay (reg 187) (by simp [divisionTemps])
  have hyd₆ := pair_away_den py divisionTemps hay (reg 186) (by simp [divisionTemps])
  have hyd₇ := pair_away_den py divisionTemps hay (reg 187) (by simp [divisionTemps])
  have hzn₆ := pair_away_num pz divisionTemps haz (reg 186) (by simp [divisionTemps])
  have hzn₇ := pair_away_num pz divisionTemps haz (reg 187) (by simp [divisionTemps])
  have hzd₆ := pair_away_den pz divisionTemps haz (reg 186) (by simp [divisionTemps])
  have hzd₇ := pair_away_den pz divisionTemps haz (reg 187) (by simp [divisionTemps])
  have hpi : PairSafe inversePair := by decide
  have hpiy : PairDisjoint inversePair py := by
    exact ⟨Ne.symm hyn₆, Ne.symm hyd₆, Ne.symm hyn₇, Ne.symm hyd₇⟩
  obtain ⟨n₁, hn₁, he₁⟩ := finv_executes f py inversePair y hclean hpy hpi hpiy
    hayt (by decide) hy hi hzero ht
  change Executes (finv py inversePair) f f₁ n₁ at he₁
  have hc₁ := work_clean_write_pair f inversePair iy hclean hpi
  have hx₁ : StoresPair f₁ px x :=
    stores_pair_update _ px x (reg 187) _
      (stores_pair_update f px x (reg 186) _ hx hxn₆ hxd₆) hxn₇ hxd₇
  have hz₁ : PairEmpty f₁ pz :=
    pair_empty_update _ pz (reg 187) _
      (pair_empty_update f pz (reg 186) _ hz hzn₆ hzd₆) hzn₇ hzd₇
  have hiy : StoresPair f₁ inversePair iy := stores_pair_written f inversePair iy (by decide)
  have hzpi : PairDisjoint pz inversePair := ⟨hzn₆, hzn₇, hzd₆, hzd₇⟩
  obtain ⟨n₂, hn₂, he₂⟩ := fmul_executes f₁ px inversePair pz x iy hc₁ hpx hpi hpz
    hzx hzpi hx₁ hiy hz₁
  change Executes (fmul px inversePair pz) f₁ f₂ n₂ at he₂
  have hec := clear_many_executes f₂ divisionTemps
  have hfinal : cleared f₂ divisionTemps = writePair f pz z := by
    dsimp only [f₂, writePair]
    rw [cleared_update_outside _ _ _ _ haz.2, cleared_update_outside _ _ _ _ haz.1]
    dsimp only [f₁, writePair, inversePair]
    rw [cleared_update_inside _ _ _ _ (by simp [divisionTemps]),
      cleared_update_inside _ _ _ _ (by simp [divisionTemps])]
    rw [cleared_eq_self_of_empty f divisionTemps (by
      intro r hr
      rcases (show r = reg 186 ∨ r = reg 187 by simpa [divisionTemps] using hr) with rfl | rfl
      · exact hi.1
      · exact hi.2)]
  have hnum : f₂ (reg 186) = signedEncoding iy.num := by
    simp only [f₂, writePair, Function.update_of_ne (Ne.symm hzd₆),
      Function.update_of_ne (Ne.symm hzn₆), f₁, inversePair,
      Function.update_of_ne (by decide : reg 186 ≠ reg 187), Function.update_self]
  have hden : f₂ (reg 187) = signedEncoding iy.den := by
    simp only [f₂, writePair, Function.update_of_ne (Ne.symm hzd₇),
      Function.update_of_ne (Ne.symm hzn₇), f₁, inversePair, Function.update_self]
  have hcost : clearingCost f₂ divisionTemps =
      (signedEncoding iy.num).length + (signedEncoding iy.den).length + 5 := by
    simp only [divisionTemps, clearingCost, hnum,
      Function.update_of_ne (by decide : reg 187 ≠ reg 186), hden]
    omega
  rw [hfinal] at hec
  refine ⟨n₁ + (n₂ + clearingCost f₂ divisionTemps), ?_, ?_⟩
  · dsimp only [fdivBudget]
    rw [hcost]
    dsimp only [iy] at hn₂ ⊢
    omega
  · exact Executes.seq he₁ (Executes.seq he₂ hec)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
