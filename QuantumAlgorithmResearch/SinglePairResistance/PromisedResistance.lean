module

public import QuantumAlgorithmResearch.SinglePairResistance.NetworkResistance
public import QuantumAlgorithmResearch.SinglePairResistance.ExplicitExpander
import Mathlib.Tactic.Positivity

/-!

The full graph and port promise, independent of the hard family, and a uniform full scan.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical Matrix
open Relation

noncomputable section

namespace QuantumAlgorithmResearch.SinglePairResistance

/-- A degree address or one of the twelve port addresses, for any public vertex labeling. -/
abbrev PortAddress (V : Type*) := V × Option (Fin 12)

/-- A legal graph and an arbitrary ordering of each adjacency row. The spectral condition
is the normalized Rayleigh inequality after pulling back by the square root of the degree. -/
structure PromisedNetwork {V : Type*} [Fintype V] (s t : V) where
  weight : V → V → ℝ
  neighbors : V → List V
  distinct : s ≠ t
  symmetric : ∀ u v, weight u v = weight v u
  loopless : ∀ u, weight u u = 0
  values : ∀ u v, weight u v ∈ ({0, 1, 2} : Finset ℝ)
  connected : ∀ u v, ReflTransGen (fun i j => 0 < weight i j) u v
  covers : ∀ u v, v ∈ neighbors u ↔ 0 < weight u v
  nodup : ∀ u, (neighbors u).Nodup
  cap : ∀ u, (neighbors u).length ≤ 12
  sourceDegree : (neighbors s).length = 2
  sinkDegree : (neighbors t).length = 2
  sourceWeightedDegree : Network.degree weight s = 2
  sinkWeightedDegree : Network.degree weight t = 2
  gap : ∀ f : V → ℝ, (∑ v, Network.degree weight v * f v) = 0 →
    (1 / 10000000 : ℝ) * (∑ v, Network.degree weight v * f v ^ 2) ≤
      ∑ v, f v * (Network.matrix weight *ᵥ f) v

namespace PromisedNetwork

variable {V : Type*} [Fintype V] {s t : V}

/-- The literal degree, neighbor and conductance reply, including empty out-of-range slots. -/
def answer (G : PromisedNetwork s t) (a : PortAddress V) : Direct.Reply V :=
  match a.2 with
  | none => .degree (G.neighbors a.1).length
  | some k =>
    match (G.neighbors a.1)[k.val]? with
    | none => .empty
    | some v => .edge v (decide (G.weight a.1 v = 2))

/-- A conductance is always nonnegative. -/
theorem nonneg (G : PromisedNetwork s t) (u v : V) : 0 ≤ G.weight u v := by
  have h := G.values u v
  simp at h
  rcases h with h | h | h <;> rw [h] <;> norm_num

/-- The target readout is the Moore–Penrose quadratic form on the same graph. -/
def resistance (G : PromisedNetwork s t) : ℝ :=
  Network.resistance G.weight G.symmetric s t

/-- The target is nonnegative, since unit-demand work equals the Dirichlet energy. -/
theorem resistance_nonneg (G : PromisedNetwork s t) : 0 ≤ G.resistance := by
  let f := Network.solve G.weight s t
  have hf : Network.matrix G.weight *ᵥ f = Direct.demand s t :=
    (Network.solve_spec G.weight G.symmetric G.nonneg G.connected s t).2
  change 0 ≤ Network.resistance G.weight G.symmetric s t
  rw [← Network.voltage_eq_resistance G.weight G.symmetric G.nonneg G.connected s t f hf,
    ← Direct.sum_demand s t f, ← hf, Network.matrix_energy G.weight G.symmetric f]
  exact div_nonneg (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
    mul_nonneg (G.nonneg u v) (sq_nonneg _)) (by norm_num)

/-- Exact readout satisfies every nonnegative relative-error budget. -/
theorem exact_acceptable (G : PromisedNetwork s t) {ε : ℝ} (hε : 0 ≤ ε) :
    Acceptable ε G.resistance G.resistance := by
  simpa [Acceptable] using mul_nonneg hε G.resistance_nonneg

/-- The cardinality of the public address space is thirteen words per vertex. -/
theorem card_address (V : Type*) [Fintype V] :
    Fintype.card (PortAddress V) = 13 * Fintype.card V := by
  simp [PortAddress, Fintype.card_prod, mul_comm]

/-- The nonadaptive scan visits every address exactly once, in a public order. -/
def scanAddress (V : Type*) [Fintype V] :
    Fin (13 * Fintype.card V) ≃ PortAddress V :=
  (Fintype.equivFinOfCardEq (card_address V)).symm

/-- Execute the public scan against any reply function. -/
def scan (reply : PortAddress V → Direct.Reply V) (i : Fin (13 * Fintype.card V)) :
    Direct.Reply V := reply (scanAddress V i)

/-- Reconstruct a weight from the replies to the twelve neighbor slots. -/
def recover (read : PortAddress V → Direct.Reply V) (u v : V) : ℝ :=
  if ∃ k : Fin 12, read (u, some k) = .edge v true then 2
  else if ∃ k : Fin 12, read (u, some k) = .edge v false then 1 else 0

/-- A returned edge has the weight specified by its conductance bit. -/
theorem weight_of_answer (G : PromisedNetwork s t) (u v : V) (k : Fin 12) (b : Bool)
    (h : G.answer (u, some k) = .edge v b) :
    G.weight u v = Direct.conductance b := by
  cases he : (G.neighbors u)[k.val]? with
  | none => simp [answer, he] at h
  | some j =>
    simp only [answer, he, Direct.Reply.edge.injEq] at h
    obtain ⟨hj, hb⟩ := h
    subst j
    have hp := (G.covers u v).mp (List.mem_of_getElem? he)
    have w := G.values u v
    simp at w
    rcases w with w | w | w
    · rw [w] at hp
      exact (lt_irrefl 0 hp).elim
    · have hb : b = false := by simpa [w] using hb.symm
      simp [hb, w, Direct.conductance]
    · have hb : b = true := by simpa [w] using hb.symm
      simp [hb, w, Direct.conductance]

/-- Any positive weight is read at one of the scanned ports. -/
theorem exists_port (G : PromisedNetwork s t) (u v : V) (h : 0 < G.weight u v) :
    ∃ k : Fin 12, G.answer (u, some k) = .edge v (decide (G.weight u v = 2)) := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem ((G.covers u v).mpr h)
  have hlen := (List.getElem?_eq_some_iff.mp hi).choose
  exact ⟨⟨i, hlen.trans_le (G.cap u)⟩, by simp [answer, hi]⟩

/-- Recovery is exact for every legal graph and each legal ordering of its ports. -/
theorem recover_answer (G : PromisedNetwork s t) : recover G.answer = G.weight := by
  funext u v
  by_cases h₂ : ∃ k : Fin 12, G.answer (u, some k) = .edge v true
  · have h := h₂
    obtain ⟨k, hk⟩ := h
    simp [recover, h₂, G.weight_of_answer u v k true hk, Direct.conductance]
  by_cases h₁ : ∃ k : Fin 12, G.answer (u, some k) = .edge v false
  · have h := h₁
    obtain ⟨k, hk⟩ := h
    simp [recover, h₂, h₁, G.weight_of_answer u v k false hk, Direct.conductance]
  simp only [recover, h₂, h₁, ↓reduceIte]
  symm
  apply le_antisymm _ (G.nonneg u v)
  by_contra! hp
  have h := G.exists_port u v hp
  by_cases hw : G.weight u v = 2
  · exact h₂ (by simpa [hw] using h)
  · exact h₁ (by simpa [hw] using h)

/-- Decode only the transcript and the public endpoints. The reconstructed Laplacian is solved
by a nonsingular shifted system, then grounded at the sink. -/
def decode (s t : V) (read : Fin (13 * Fintype.card V) → Direct.Reply V) : ℝ :=
  Network.solve (recover (fun a => read ((scanAddress V).symm a))) s t s

/-- One shared decoder returns the exact target value after a scan of any legal input. -/
theorem decode_scan (G : PromisedNetwork s t) :
    decode s t (scan G.answer) = G.resistance := by
  unfold decode
  simp only [scan, Equiv.apply_symm_apply, G.recover_answer]
  obtain ⟨ground, eq⟩ := Network.solve_spec G.weight G.symmetric G.nonneg G.connected s t
  simpa [ground, resistance] using
    Network.voltage_eq_resistance G.weight G.symmetric G.nonneg G.connected s t _ eq

end PromisedNetwork

namespace Direct

/-- The explicit MGG family, including its literal neighbor order, is a member of the full class. -/
def completeMggNetwork {a : ℕ} (ha : 0 < a) (x : Fin (completeSize a + 1) → Bool) :
    PromisedNetwork (false, root (completeSize a)) (true, root (completeSize a)) where
  weight := weight (completeMgg a) x
  neighbors := neighbors (completeMgg a)
  distinct h := Bool.noConfusion (congrArg Prod.fst h)
  symmetric := weight_symm (completeMgg a) x
  loopless := by
    intro u
    simp [weight, matchingBit_self, fixedEdge_irrefl]
  values := weight_values (completeMgg a) x
  connected u v := ReflTransGen.mono (fun i j =>
    (weight_pos_iff (completeMgg a) x i j).mpr) u v (connected (completeMgg a) u v)
  covers u v := (mem_neighbors (completeMgg a) u v).trans
    (weight_pos_iff (completeMgg a) x u v).symm
  nodup := neighbors_nodup (completeMgg a)
  cap u := (ports_bound (completeMgg a) (mggLeaves_degree (completeSize_grid a)) u).trans
    (by decide)
  sourceDegree := root_ports (completeMgg a) (by
    have : 1 < 4 ^ a := one_lt_pow₀ (by decide) ha.ne'
    unfold completeSize
    omega) false
  sinkDegree := root_ports (completeMgg a) (by
    have : 1 < 4 ^ a := one_lt_pow₀ (by decide) ha.ne'
    unfold completeSize
    omega) true
  sourceWeightedDegree := root_weightedDegree (completeMgg a) x (by
    have : 1 < 4 ^ a := one_lt_pow₀ (by decide) ha.ne'
    unfold completeSize
    omega) false
  sinkWeightedDegree := root_weightedDegree (completeMgg a) x (by
    have : 1 < 4 ^ a := one_lt_pow₀ (by decide) ha.ne'
    unfold completeSize
    omega) true
  gap f orth := by
    simp only [Network.matrix_mulVec]
    change _ ≤ ∑ v, f v * laplacian (completeMgg a) x f v
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1 / 10000000 : ℝ) ≤ 1 / 1440)
      (Finset.sum_nonneg fun v _ => mul_nonneg
        (Finset.sum_nonneg fun u _ => weight_nonneg _ _ v u) (sq_nonneg _))).trans
      (completeMgg_gap ha x f orth)

/-- Instantiation keeps the exact word, including empty ports and degree replies. -/
theorem completeMggNetwork_answer {a : ℕ} (ha : 0 < a) (x : Fin (completeSize a + 1) → Bool)
    (p : Address (completeSize a)) :
    (completeMggNetwork ha x).answer p = answer (completeMgg a) x p := by
  obtain ⟨u, slot⟩ := p
  cases slot with
  | none => rfl
  | some k =>
    cases h : (neighbors (completeMgg a) u)[k.val]? with
    | none => simp [PromisedNetwork.answer, completeMggNetwork, answer, h]
    | some v =>
      simp only [PromisedNetwork.answer, completeMggNetwork, answer, h, Reply.edge.injEq, true_and]
      cases bit : matchingBit u v with
      | none =>
        by_cases edge : fixedEdge (completeMgg a) u v <;> simp [weight, bit, edge]
      | some i => cases hx : x i <;> simp [weight, bit, hx, conductance]

/-- The hard family's grounded voltage is the full-class spectral resistance. -/
theorem completeMggNetwork_resistance {a : ℕ} (ha : 0 < a)
    (x : Fin (completeSize a + 1) → Bool) :
    (completeMggNetwork ha x).resistance = resistance (completeMgg a) x := by
  let G := completeMggNetwork ha x
  let s : Vertex (completeSize a) := (false, root (completeSize a))
  let t : Vertex (completeSize a) := (true, root (completeSize a))
  let f := unitPotential (completeMgg a) x s t
  change G.resistance = f s - f t
  symm
  exact Network.voltage_eq_resistance G.weight G.symmetric G.nonneg G.connected s t f
    (funext fun u => (Network.matrix_mulVec _ _ _).trans
      ((unitPotential_spec (completeMgg a) x s t).2 u))

end Direct

end QuantumAlgorithmResearch.SinglePairResistance
