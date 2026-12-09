module

public import QuantumAlgorithmResearch.QlsParallelDepth.BellBank
public import QuantumAlgorithmResearch.QlsParallelDepth.BellWord
public import QuantumAlgorithmResearch.QlsParallelDepth.RegisterTape

/-!

The amplitude of an entire guarded Bell register from its actual
fixed-gate tape. The gate word touches each named pair once.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped Classical

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.BellRegister

open PhysicalTape RegisterTape FixedGates

/-- The output is diagonal on each paired position and agrees with
the input on every wire not mentioned by a pair. -/
def Matches {n : ℕ} (pairs : List (Fin n × Fin n)) (x y : Reg n) : Prop :=
  (∀ p ∈ pairs, y p.1 = y p.2) ∧
    ∀ i, (∀ p ∈ pairs, i ≠ p.1 ∧ i ≠ p.2) → y i = x i

private def setPair {n : ℕ} (p : Fin n × Fin n) (x : Reg n) (b : Bool) : Reg n :=
  Function.update (Function.update x p.1 b) p.2 b

private theorem match_tail {n : ℕ} (p : Fin n × Fin n) (ps : List (Fin n × Fin n))
    (hp : p.1 ≠ p.2) (hd : ∀ q ∈ ps, BellBank.disjoint p q) (x y : Reg n) (b : Bool) :
    Matches ps (setPair p x b) y ↔ Matches (p :: ps) x y ∧ y p.1 = b := by
  have hleft (q : Fin n × Fin n) (h : q ∈ ps) : p.1 ≠ q.1 ∧ p.1 ≠ q.2 :=
    ⟨(hd q h).1, (hd q h).2.1⟩
  have hright (q : Fin n × Fin n) (h : q ∈ ps) : p.2 ≠ q.1 ∧ p.2 ≠ q.2 :=
    ⟨(hd q h).2.2.1, (hd q h).2.2.2⟩
  have hl : setPair p x b p.1 = b := by simp [setPair, Function.update_of_ne hp]
  have hr : setPair p x b p.2 = b := by simp [setPair]
  constructor
  · intro h
    have h₁ := (h.2 p.1 hleft).trans hl
    have h₂ := (h.2 p.2 hright).trans hr
    refine ⟨⟨?_, ?_⟩, h₁⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | ht
      · exact h₁.trans h₂.symm
      · exact h.1 q ht
    · intro i hi
      have hn := hi p List.mem_cons_self
      simpa only [setPair, Function.update_of_ne hn.2, Function.update_of_ne hn.1] using
        h.2 i (fun q hq => hi q (List.mem_cons_of_mem _ hq))
  · rintro ⟨h, hb⟩
    refine ⟨fun q hq => h.1 q (List.mem_cons_of_mem _ hq), ?_⟩
    intro i hi
    by_cases h₁ : i = p.1
    · subst i
      exact hb.trans hl.symm
    · by_cases h₂ : i = p.2
      · subst i
        exact ((h.1 p List.mem_cons_self).symm.trans hb).trans hr.symm
      · rw [setPair, Function.update_of_ne h₂, Function.update_of_ne h₁]
        apply h.2
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨h₁, h₂⟩
        · exact hi q hq

/-- An enabled bank has a single normalized amplitude on every
matching bit string, and vanishes on every other output. -/
theorem active_amplitude {n : ℕ} (pairs : List (Fin n × Fin n)) (x y : Reg n)
    (hv : ∀ p ∈ pairs, p.1 ≠ p.2) (hd : pairs.Pairwise BellBank.disjoint)
    (hz : ∀ p ∈ pairs, x p.1 = false ∧ x p.2 = false) :
    BellBank.activeState pairs x y =
      if Matches pairs x y then ((Real.sqrt 2 : ℂ)⁻¹) ^ pairs.length else 0 := by
  induction pairs generalizing x with
  | nil =>
    have h : Matches [] x y ↔ y = x := by
      simp [Matches, funext_iff]
    simp [h, BellBank.activeState, Qatlib.Foundations.PureStateMath.Ket]
  | cons p ps ih =>
    have hvp := hv p List.mem_cons_self
    have hzt : ∀ q ∈ ps, x q.1 = false ∧ x q.2 = false :=
      fun q hq => hz q (List.mem_cons_of_mem _ hq)
    obtain ⟨hdp, hds⟩ := List.pairwise_cons.mp hd
    have hz' (q : Fin n × Fin n) (hq : q ∈ ps) :
        setPair p x true q.1 = false ∧ setPair p x true q.2 = false := by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hdp q hq
      simpa only [setPair, Function.update_of_ne h₃.symm, Function.update_of_ne h₁.symm,
        Function.update_of_ne h₄.symm, Function.update_of_ne h₂.symm] using hzt q hq
    have hf : setPair p x false = x := by
      obtain ⟨hx₁, hx₂⟩ := hz p List.mem_cons_self
      have hg₁ : Function.update x p.1 false = x := by rw [← hx₁, Function.update_eq_self]
      have hg₂ : Function.update x p.2 false = x := by rw [← hx₂, Function.update_eq_self]
      rw [setPair, hg₁, hg₂]
    have hm₀ := match_tail p ps hvp hdp x y false
    rw [hf] at hm₀
    change (Real.sqrt 2 : ℂ)⁻¹ * (BellBank.activeState ps x y +
      BellBank.activeState ps (setPair p x true) y) = _
    have hv' : ∀ q ∈ ps, q.1 ≠ q.2 := fun q hq => hv q (List.mem_cons_of_mem _ hq)
    rw [ih x hv' hds hzt, ih (setPair p x true) hv' hds hz', hm₀, match_tail p ps hvp hdp]
    cases y p.1 <;> by_cases hm : Matches (p :: ps) x y <;>
      simp [hm, pow_succ, mul_comm]

/-- One bridge spans two complete equal-sized registers. -/
def pairs {n w : ℕ} (l r : Register n w) : List (Fin n × Fin n) :=
  List.ofFn (fun i => (l i, r i))

def Outside {n w : ℕ} (l r : Register n w) (x y : Reg n) : Prop :=
  ∀ i, i ∉ Set.range l → i ∉ Set.range r → x i = y i

private theorem pair_matches {n w : ℕ} (l r : Register n w) (x y : Reg n) :
    Matches (pairs l r) x y ↔ restrict l y = restrict r y ∧ Outside l r y x := by
  constructor
  · intro h
    refine ⟨funext (fun i => h.1 (l i, r i) (List.mem_ofFn.mpr ⟨i, rfl⟩)), ?_⟩
    intro i hl hr
    exact h.2 i (fun p hp => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
      exact ⟨fun h => hl ⟨j, h.symm⟩, fun h => hr ⟨j, h.symm⟩⟩)
  · rintro ⟨hl, hr⟩
    constructor
    · intro p hp
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
      exact congrFun hl j
    · intro i hi
      exact hr i
        (fun ⟨j, he⟩ => (hi (l j, r j) (List.mem_ofFn.mpr ⟨j, rfl⟩)).1 he.symm)
        (fun ⟨j, he⟩ => (hi (l j, r j) (List.mem_ofFn.mpr ⟨j, rfl⟩)).2 he.symm)

/-- The actual bank word agrees with a normalized Bell ket on two
whole registers. Spectator wires, including the flag, are retained. -/
theorem bank_amplitude {n w : ℕ} (l r : Register n w) (c : Fin n)
    (hd : Disjoint (Set.range l) (Set.range r))
    (hcl : c ∉ Set.range l) (hcr : c ∉ Set.range r)
    (x y : Reg n) (hc : x c = true)
    (hzl : ∀ i, x (l i) = false) (hzr : ∀ i, x (r i) = false) :
    FixedGates.run (BellBank.word c (pairs l r)) (Ket x) y =
      if Outside l r y x then bellEntry (normalizedBellAmp (Reg w)) (restrict l y) (restrict r y)
      else 0 := by
  have hlr (i j : Fin w) : l i ≠ r j := fun he =>
    Set.disjoint_left.mp hd ⟨i, rfl⟩ ⟨j, he.symm⟩
  have hv : ∀ p ∈ pairs l r, BellBank.valid c p := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨fun h => hcl ⟨i, h.symm⟩, fun h => hcr ⟨i, h.symm⟩, hlr i i⟩
  have hpair : (pairs l r).Pairwise BellBank.disjoint := by
    unfold pairs
    rw [List.ofFn_eq_map, List.pairwise_map]
    exact (List.nodup_finRange w).imp
      fun {i j} h => ⟨l.injective.ne h, hlr i j, (hlr j i).symm, r.injective.ne h⟩
  have hz : ∀ p ∈ pairs l r, x p.1 = false ∧ x p.2 = false := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨hzl i, hzr i⟩
  rw [BellBank.run_word c _ x hv hpair hz, ite_eq_left hc, active_amplitude _ x y
    (fun p hp => (hv p hp).2.2) hpair hz, pair_matches, pairs, List.length_ofFn]
  have hAmp : ((Real.sqrt 2 : ℂ)⁻¹) ^ w = normalizedBellAmp (Reg w) := by
    rw [normalizedBellAmp, inv_pow, ← Complex.ofReal_pow,
      Qatlib.Concepts.QftPreparation.LocalQFTImplementation.sqrt_two_pow]
    simp [Reg]
  by_cases ho : Outside l r y x <;> by_cases he : restrict l y = restrict r y <;>
    simp [ho, he, bellEntry, eq_comm, hAmp]

end QuantumAlgorithmResearch.QlsParallelDepth.BellRegister
