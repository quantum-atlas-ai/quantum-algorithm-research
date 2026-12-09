module

public import QuantumAlgorithmResearch.InverseFreeAmplitudeAmplification.G31
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Choose

/-!

# Deferred measurements for finite forward-query programs

The frontier holds each live branch immediately before its next query and each halted branch at
its terminal leaf. A free segment applies the branch's known Kraus map and keeps its index in
the frontier. Routing activates the oracle only at live branches and only on their original
open-control coordinates. The final readout retains the full refined Kraus history.
-/

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeAmplification

open scoped BigOperators

public section

noncomputable section

variable {A B X W E : Type} [Fintype A] [Fintype B]
  [Fintype X] [Fintype W] [Fintype E]

/-- A permutation of coordinates preserves the total mass. -/
def Gate.relabel (e : A ≃ B) : Gate A B where
  map :=
    { toFun := fun v b => v (e.symm b)
      map_add' := by intro u v; rfl
      map_smul' := by intro c v; rfl }
  preserves v :=
    Fintype.sum_equiv e.symm _ _ fun _ => rfl

/-- Apply the corresponding gate in each orthogonal sector of a dependent direct sum. -/
def Gate.fibers {I : Type} [Fintype I] {A B : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] (G : ∀ i, Gate (A i) (B i)) :
    Gate (Σ i, A i) (Σ i, B i) where
  map :=
    { toFun := fun v i => (G i.1).map (fun a => v ⟨i.1, a⟩) i.2
      map_add' := by intro u v; funext ⟨i, b⟩; exact congrFun ((G i).map.map_add _ _) b
      map_smul' := by intro c v; funext ⟨i, b⟩; exact congrFun ((G i).map.map_smul _ _) b }
  preserves v := by
    simp only [mass, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => (G i).preserves (fun a => v ⟨i, a⟩)

/-- Embed coordinates by zero-filling the unused part of the receiving space. -/
def Gate.embed (e : A ↪ B) : Gate A B where
  map :=
    { toFun := fun v => Function.extend e v 0
      map_add' := by
        intro u v
        funext b
        by_cases hb : ∃ a, e a = b
        · obtain ⟨a, rfl⟩ := hb
          simp only [e.injective.extend_apply, Pi.add_apply]
        · simp only [Function.extend_apply' _ _ _ hb, Pi.zero_apply, Pi.add_apply, add_zero]
      map_smul' := by
        intro c v
        funext b
        by_cases hb : ∃ a, e a = b
        · obtain ⟨a, rfl⟩ := hb
          simp only [e.injective.extend_apply, Pi.smul_apply, RingHom.id_apply]
        · simp only [Function.extend_apply' _ _ _ hb, Pi.zero_apply, Pi.smul_apply, smul_zero] }
  preserves v := by
    classical
    unfold mass
    change ∑ b, Complex.normSq (Function.extend e v 0 b) = _
    rw [← Finset.sum_extend_zero_of_injective (fun a => Complex.normSq (v a))
      e.injective (fun a => Finset.mem_univ (e a))]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : ∃ a, e a = b
    · obtain ⟨a, rfl⟩ := hb
      simp only [e.injective.extend_apply]
    · simp only [Function.extend_apply' _ _ _ hb, Pi.zero_apply, map_zero]

/-- Values on the image of an embedding are the original coordinates. -/
@[simp] private theorem embed_image (e : A ↪ B) (v : A → ℂ) (a : A) :
    (Gate.embed e).map v (e a) = v a :=
  e.injective.extend_apply v 0 a

/-- An embedded vector is zero away from the image. -/
private theorem embed_outside (e : A ↪ B) (v : A → ℂ) (b : B) (hb : ¬ ∃ a, e a = b) :
    (Gate.embed e).map v b = 0 :=
  Function.extend_apply' v (fun _ : B => 0) b hb

private def Gate.euclidean (G : Gate A B) : EuclideanSpace ℂ A →ₗᵢ[ℂ] EuclideanSpace ℂ B where
  toLinearMap := (WithLp.linearEquiv 2 ℂ (B → ℂ)).symm.toLinearMap.comp
    (G.map.comp (WithLp.linearEquiv 2 ℂ (A → ℂ)).toLinearMap)
  norm_map' v := by
    change ‖(WithLp.toLp 2 (G.map (WithLp.ofLp v)) : EuclideanSpace ℂ B)‖ = ‖v‖
    have h := G.preserves (WithLp.ofLp v)
    rw [show mass (G.map (WithLp.ofLp v)) = _ from mass_eq_norm_sq (WithLp.toLp 2 _),
      mass_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private def asGate (I : EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B) : Gate B B where
  map := (WithLp.linearEquiv 2 ℂ (B → ℂ)).toLinearMap.comp
    (I.toLinearMap.comp (WithLp.linearEquiv 2 ℂ (B → ℂ)).symm.toLinearMap)
  preserves v := by
    change mass (WithLp.ofLp (I (WithLp.toLp 2 v))) = mass (WithLp.ofLp (WithLp.toLp 2 v))
    rw [mass_eq_norm_sq, mass_eq_norm_sq, I.norm_map]

/-- Two isometric encodings of a subspace can be connected by a known ambient gate. -/
theorem Gate.exists_transport (source target : Gate A B) :
    ∃ G : Gate B B, ∀ v, G.map (source.map v) = target.map v := by
  let I := source.euclidean
  let J := target.euclidean
  let e := LinearEquiv.ofInjective I.toLinearMap I.injective
  let L : I.toLinearMap.range →ₗᵢ[ℂ] EuclideanSpace ℂ B :=
    { toLinearMap := J.toLinearMap.comp e.symm.toLinearMap
      norm_map' := by
        intro z
        change ‖J (e.symm z)‖ = ‖z‖
        rw [J.norm_map, ← I.norm_map (e.symm z)]
        change ‖((e (e.symm z) : I.toLinearMap.range) : EuclideanSpace ℂ B)‖ = ‖z‖
        rw [e.apply_symm_apply]
        rfl }
  refine ⟨asGate L.extend, fun v => ?_⟩
  let vv : EuclideanSpace ℂ A := WithLp.toLp 2 v
  change WithLp.ofLp (L.extend (I vv)) = WithLp.ofLp (J vv)
  apply congrArg WithLp.ofLp
  change L.extend (e vv) = _
  rw [LinearIsometry.extend_apply]
  change J (e.symm (e vv)) = _
  rw [e.symm_apply_apply]

/-- A finite feedback tree. Each instrument can refine its classical outcomes by a private
Kraus index, with identical continuations for indices giving the same observed outcome.
A one-outcome instrument represents a known isometric gate. -/
inductive Feedback (X W E : Type) [Fintype X] [Fintype W] [Fintype E] where
  | halt (finish : Gate (Work X W) (Output X E))
  | query (next : Feedback X W E)
  | measure (k : ℕ)
      (K : Fin k → (Work X W → ℂ) →ₗ[ℂ] (Work X W → ℂ))
      (complete : ∀ v, ∑ i, mass (K i v) = mass v)
      (next : Fin k → Feedback X W E)

namespace Feedback

/-- Worst-case charged calls on a syntactic path, including paths of zero probability. -/
@[expose] def queryDepth : Feedback X W E → ℕ
  | .halt _ => 0
  | .query P => P.queryDepth + 1
  | .measure _ _ _ next => Finset.univ.sup fun i => (next i).queryDepth

/-- The measured program adds unnormalized success density blocks of its classical branches. -/
@[expose] def block (U : Gate (X × Bool) (X × Bool)) :
    Feedback X W E → (Work X W → ℂ) → Matrix X X ℂ
  | .halt G, v => successBlock (G.map v)
  | .query P, v => P.block U ((controlled U).map v)
  | .measure _ K _ next, v => ∑ i, (next i).block U (K i v)

/-- The query frontier labels waiting queries and halted paths after a given number of calls. -/
@[expose] def History : Feedback X W E → ℕ → Type
  | .halt _, _ => Unit
  | .query _, 0 => Unit
  | .query P, n + 1 => P.History n
  | .measure k _ _ next, n => Σ i : Fin k, (next i).History n

instance historyFintype (P : Feedback X W E) (n : ℕ) : Fintype (P.History n) :=
  match P, n with
  | .halt _, _ => inferInstanceAs (Fintype Unit)
  | .query _, 0 => inferInstanceAs (Fintype Unit)
  | .query P, n + 1 => P.historyFintype n
  | .measure k _ _ next, n =>
    letI : ∀ i : Fin k, Fintype ((next i).History n) := fun i => (next i).historyFintype n
    inferInstanceAs (Fintype (Σ i : Fin k, (next i).History n))

/-- Whether the next query slot applies the program's original controlled call at this history. -/
private def active : (P : Feedback X W E) → (n : ℕ) → P.History n → Bool
  | .halt _, _, _ => false
  | .query _, 0, _ => true
  | .query P, n + 1, h => P.active n h
  | .measure _ _ _ next, n, ⟨i, h⟩ => (next i).active n h

private abbrev State (P : Feedback X W E) (n : ℕ) := P.History n × Work X W

private def sigmaProd {I : Type} (H : I → Type) (A : Type) :
    (Σ i, H i × A) ≃ (Σ i, H i) × A where
  toFun x := (⟨x.1, x.2.1⟩, x.2.2)
  invFun x := ⟨x.1.1, (x.1.2, x.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def measureStart {k : ℕ} (K : Fin k → (A → ℂ) →ₗ[ℂ] (B → ℂ))
    (complete : ∀ v, ∑ i, mass (K i v) = mass v) {H : Fin k → Type}
    [∀ i, Fintype (H i)] (start : ∀ i, Gate B (H i × B)) :
    Gate A ((Σ i, H i) × B) :=
  ((Gate.retainKraus K complete).thenGate (Gate.relabel (Equiv.sigmaEquivProd _ _).symm))
    |>.thenGate (Gate.fibers start) |>.thenGate (Gate.relabel (sigmaProd H B))

private def measureAdvance {k : ℕ} {H J : Fin k → Type}
    [∀ i, Fintype (H i)] [∀ i, Fintype (J i)]
    (advance : ∀ i, Gate (H i × A) (J i × A)) :
    Gate ((Σ i, H i) × A) ((Σ i, J i) × A) :=
  ((Gate.relabel (sigmaProd H A).symm).thenGate (Gate.fibers advance))
    |>.thenGate (Gate.relabel (sigmaProd J A))

/-- The oracle-independent operations up to the first query of each branch. -/
private def start : (P : Feedback X W E) → Gate (Work X W) (P.State 0)
  | .halt _ => Gate.relabel (Equiv.uniqueProd _ Unit).symm
  | .query _ => Gate.relabel (Equiv.uniqueProd _ Unit).symm
  | .measure _ K complete next => measureStart K complete fun i => (next i).start

/-- The oracle-independent operations between consecutive query frontiers. -/
private def advance : (P : Feedback X W E) → (n : ℕ) → Gate (P.State n) (P.State (n + 1))
  | .halt _, _ => Gate.relabel (Equiv.refl _)
  | .query P, 0 => (Gate.relabel (Equiv.uniqueProd _ Unit)).thenGate P.start
  | .query P, n + 1 => P.advance n
  | .measure _ _ _ next, n => measureAdvance fun i => (next i).advance n

private def slotAt {H : Type} (active : H → Bool)
    (U : Gate (X × Bool) (X × Bool)) (v : H × Work X W → ℂ) : H × Work X W → ℂ :=
  fun x => if active x.1 then (controlled U).map (fun a => v (x.1, a)) x.2 else v x

/-- The frontier amplitudes obtained by independent branch evolution. -/
private def frontier (U : Gate (X × Bool) (X × Bool)) :
    (P : Feedback X W E) → (n : ℕ) → (Work X W → ℂ) → P.State n → ℂ
  | .halt _, _, v, x => v x.2
  | .query _, 0, v, x => v x.2
  | .query P, n + 1, v, x => P.frontier U n ((controlled U).map v) x
  | .measure _ K _ next, n, v, x => (next x.1.1).frontier U n (K x.1.1 v) (x.1.2, x.2)

/-- The first frontier is prepared without an oracle. -/
private theorem frontier_zero (U : Gate (X × Bool) (X × Bool))
    (P : Feedback X W E) (v : Work X W → ℂ) :
    P.frontier U 0 v = P.start.map v := by
  induction P generalizing v with
  | halt => rfl
  | query => rfl
  | measure k K complete next ih =>
    funext ⟨⟨i, h⟩, a⟩
    exact congrFun (ih i (K i v)) (h, a)

/-- One controlled oracle slot and the subsequent free operations advance the frontier. -/
private theorem frontier_succ (U : Gate (X × Bool) (X × Bool))
    (P : Feedback X W E) (n : ℕ) (v : Work X W → ℂ) :
    P.frontier U (n + 1) v =
      (P.advance n).map (slotAt (P.active n) U (P.frontier U n v)) := by
  induction P generalizing n v with
  | halt => rfl
  | query P ih =>
    cases n with
    | zero => exact P.frontier_zero U ((controlled U).map v)
    | succ n => exact ih n ((controlled U).map v)
  | measure k K complete next ih =>
    funext ⟨⟨i, h⟩, a⟩
    exact congrFun (ih i n (K i v)) (h, a)

/-- The depth bound for a measurement also bounds each continuation. -/
private theorem depth_child {k : ℕ} {K : Fin k → (Work X W → ℂ) →ₗ[ℂ] (Work X W → ℂ)}
    {complete : ∀ v, ∑ i, mass (K i v) = mass v} {next : Fin k → Feedback X W E}
    {n : ℕ} (bound : (Feedback.measure k K complete next).queryDepth ≤ n) (i : Fin k) :
    (next i).queryDepth ≤ n :=
  (Finset.le_sup (f := fun i : Fin k => (next i).queryDepth) (Finset.mem_univ i)).trans bound

/-- At or beyond the worst path depth every frontier history has a terminal readout. -/
private def finish : (P : Feedback X W E) → (n : ℕ) → P.queryDepth ≤ n →
    P.History n → Gate (Work X W) (Output X E)
  | .halt G, _, _, _ => G
  | .query _, 0, bound, _ => False.elim (Nat.not_succ_le_zero _ bound)
  | .query P, n + 1, bound, h => P.finish n (Nat.le_of_succ_le_succ bound) h
  | .measure _ _ _ next, n, bound, ⟨i, h⟩ => (next i).finish n (depth_child bound i) h

private def outputEquiv (H : Type) :
    H × Output X E ≃ Output X (H × E) where
  toFun x := (x.2.1, (x.2.2.1, (x.1, x.2.2.2)))
  invFun x := (x.2.2.1, (x.1, (x.2.1, x.2.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Apply each leaf's terminal operation while keeping the complete history as environment. -/
private def readout (P : Feedback X W E) (n : ℕ) (bound : P.queryDepth ≤ n) :
    Gate (P.State n) (Output X (P.History n × E)) :=
  (Gate.relabel (Equiv.sigmaEquivProd _ _).symm).thenGate (Gate.fibers (P.finish n bound))
    |>.thenGate (Gate.relabel ((Equiv.sigmaEquivProd _ _).trans (outputEquiv _)))

/-- Each history coordinate reads its own terminal gate on its own branch vector. -/
private theorem readout_apply (P : Feedback X W E) (n : ℕ) (bound : P.queryDepth ≤ n)
    (v : P.State n → ℂ) (x : X) (b : Bool) (h : P.History n) (e : E) :
    (P.readout n bound).map v (x, (b, (h, e))) =
      (P.finish n bound h).map (fun a => v (h, a)) (x, (b, e)) := rfl

/-- Tracing the retained terminal history yields the original success density block. -/
private theorem readout_frontier (U : Gate (X × Bool) (X × Bool)) (P : Feedback X W E)
    (n : ℕ) (bound : P.queryDepth ≤ n) (v : Work X W → ℂ) :
    successBlock ((P.readout n bound).map (P.frontier U n v)) = P.block U v := by
  induction P generalizing n v with
  | halt G =>
    ext x y
    change (∑ t : Unit × E, G.map v (x, (true, t.2)) *
      star (G.map v (y, (true, t.2)))) = successBlock (G.map v) x y
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, successBlock]
  | query P ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ bound)
    | succ n => exact ih n (Nat.le_of_succ_le_succ bound) ((controlled U).map v)
  | measure k K complete next ih =>
    ext x y
    simp only [successBlock, block, Matrix.sum_apply, Fintype.sum_prod_type]
    let r := ((Feedback.measure k K complete next).readout n bound).map
      ((Feedback.measure k K complete next).frontier U n v)
    change (∑ h : (Σ i : Fin k, (next i).History n), ∑ e : E,
      r (x, (true, (h, e))) * star (r (y, (true, (h, e))))) = _
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    have hr (z : X) (h : (next i).History n) (e : E) :
        r (z, (true, (⟨i, h⟩, e))) =
          ((next i).readout n (depth_child bound i)).map
            ((next i).frontier U n (K i v)) (z, (true, (h, e))) := by
      calc
        _ = ((Feedback.measure k K complete next).finish n bound ⟨i, h⟩).map
            (fun a => (Feedback.measure k K complete next).frontier U n v (⟨i, h⟩, a))
            (z, (true, e)) :=
          readout_apply (Feedback.measure k K complete next) n bound _ z true ⟨i, h⟩ e
        _ = ((next i).finish n (depth_child bound i) h).map
            (fun a => (next i).frontier U n (K i v) (h, a)) (z, (true, e)) := rfl
        _ = _ := (readout_apply (next i) n (depth_child bound i)
          ((next i).frontier U n (K i v)) z true h e).symm
    have h := congrFun (congrFun (ih i n (depth_child bound i) (K i v)) x) y
    rw [← h]
    simp only [hr, successBlock, Fintype.sum_prod_type]

private abbrev Memory (Z W : Type) := Z × W × Bool

private def routeHead {H Z : Type} (tag : H ↪ Z) (active : H → Bool) :
    H × (Bool × W) ↪ Bool × Memory Z W where
  toFun u :=
    (if active u.1 then u.2.1 else false,
      (tag u.1, u.2.2, if active u.1 then false else u.2.1))
  inj' := by
    rintro ⟨h, b, w⟩ ⟨h', b', w'⟩ eq
    have hh : h = h' := tag.injective (congrArg (fun u => u.2.1) eq)
    subst h'
    have hw : w = w' := congrArg (fun u => u.2.2.1) eq
    subst w'
    have hb : b = b' := by
      cases ha : active h
      · simpa [ha] using congrArg (fun u => u.2.2.2) eq
      · simpa [ha] using congrArg Prod.fst eq
    rw [hb]

private def routing {H Z : Type} (tag : H ↪ Z) (active : H → Bool) :
    (H × Work X W) ↪ Work X (Memory Z W) :=
  ((Equiv.prodAssoc H (Bool × W) (X × Bool)).symm.toEmbedding).trans
    ((routeHead tag active).prodMap (Function.Embedding.refl _))

/-- One ambient query implements all waiting branches and acts as identity on halted ones. -/
private theorem routed_query {H Z : Type} [Fintype H] [Fintype Z]
    (tag : H ↪ Z) (active : H → Bool) (U : Gate (X × Bool) (X × Bool))
    (v : H × Work X W → ℂ) :
    (controlled U).map ((Gate.embed (routing tag active)).map v) =
      (Gate.embed (routing tag active)).map (slotAt active U v) := by
  let e : (H × Work X W) ↪ Work X (Memory Z W) := routing tag active
  change (controlled U).map ((Gate.embed e).map v) =
    (Gate.embed e).map (slotAt active U v)
  funext ⟨s, q⟩
  by_cases hs : ∃ u, routeHead (W := W) tag active u = s
  · obtain ⟨⟨h, b, w⟩, rfl⟩ := hs
    have at_image (z : X × Bool) : e (h, ((b, w), z)) =
        (routeHead tag active (h, (b, w)), z) := rfl
    rw [← at_image, embed_image]
    change (if (if active h then b else false) then
      U.map (fun z => (Gate.embed e).map v (routeHead tag active (h, (b, w)), z)) q
      else (Gate.embed e).map v (routeHead tag active (h, (b, w)), q)) = _
    simp only [← at_image, embed_image]
    cases ha : active h <;> cases b <;> simp [slotAt, controlled, ha]
  · have hq (z : X × Bool) : ¬∃ u, e u = (s, z) := by
      rintro ⟨⟨h, ⟨bw, y⟩⟩, hu⟩
      exact hs ⟨(h, bw), congrArg Prod.fst hu⟩
    rw [embed_outside _ _ _ (hq q)]
    change (if s.1 then U.map (fun z => (Gate.embed e).map v (s, z)) q
      else (Gate.embed e).map v (s, q)) = 0
    simp only [fun z => embed_outside e v (s, z) (hq z)]
    split
    · exact congrFun U.map.map_zero q
    · rfl

private def historyTag (P : Feedback X W E) {n j : ℕ} (h : j ≤ n) :
    P.History j ↪ (Σ k : Fin (n + 1), P.History k.val) where
  toFun x := ⟨⟨j, Nat.lt_succ_of_le h⟩, x⟩
  inj' := fun _ _ he => eq_of_heq (Sigma.mk.inj he).2

private def spareOutput {H J : Type} :
    Output X H ↪ Output X (H ⊕ J) :=
  (Function.Embedding.refl X).prodMap
    ((Function.Embedding.refl Bool).prodMap Function.Embedding.inl)

/-- Appending unused environment coordinates leaves the success block invariant. -/
private theorem spareOutput_block {H J : Type} [Fintype H] [Fintype J]
    (v : Output X H → ℂ) :
    successBlock ((Gate.embed (spareOutput (J := J))).map v) = successBlock v := by
  have hout (x : X) (j : J) :
      ¬∃ u : Output X H, spareOutput u = (x, (true, Sum.inr j)) := by
    rintro ⟨⟨y, b, h⟩, he⟩
    have impossible : (Sum.inl h : H ⊕ J) = Sum.inr j :=
      congrArg (fun u : Output X (H ⊕ J) => u.2.2) he
    cases impossible
  ext x y
  simp only [successBlock, Fintype.sum_sum_type]
  have hin (x : X) (h : H) :
      (Gate.embed (spareOutput (J := J))).map v (x, (true, Sum.inl h)) = v (x, (true, h)) :=
    embed_image spareOutput v (x, (true, h))
  simp [hin, fun x j => embed_outside spareOutput v (x, (true, Sum.inr j)) (hout x j)]

private def garbageOutput (x : X) {H J : Type} : J ↪ Output X (H ⊕ J) where
  toFun j := (x, (false, .inr j))
  inj' := fun _ _ h => Sum.inr.inj (congrArg (fun u => u.2.2) h)

/-- Evaluation of a list of slots factors through any prefix. -/
private theorem run_append {A : Type} [Fintype A] (Q : Gate A A)
    (L M : List (Gate A A)) (v : A → ℂ) :
    run Q (L ++ M) v = run Q M (run Q L v) := by
  induction L generalizing v with
  | nil => rfl
  | cons G L ih => exact ih (G.map (Q.map v))

private def prefixSlots {A : Type} [Fintype A] {n : ℕ}
    (step : ∀ j, j + 1 ≤ n → Gate A A) : (j : ℕ) → j ≤ n → List (Gate A A)
  | 0, _ => []
  | j + 1, h => prefixSlots step j (Nat.le_of_succ_le h) ++ [step j h]

/-- Each scheduled round contributes exactly one controlled call. -/
private theorem prefixSlots_length {A : Type} [Fintype A] {n : ℕ}
    (step : ∀ j, j + 1 ≤ n → Gate A A) (j : ℕ) (bound : j ≤ n) :
    (prefixSlots step j bound).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [prefixSlots, ih]

/-- Deferred measurement uses one forward slot per worst-case path query. The circuit is
fixed before choosing the oracle and its unnormalized success block agrees for every oracle. -/
theorem exists_circuit (P : Feedback X W E) (x : X)
    (v : Work X W → ℂ) (hv : mass v = 1) :
    ∃ (M R : Type) (_ : Fintype M) (_ : Fintype R) (D : Circuit X M R),
      D.slots.length = P.queryDepth ∧
        ∀ U, successBlock (D.eval U) = P.block U v := by
  let n := P.queryDepth
  let Z := Σ k : Fin (n + 1), P.History k.val
  let M := Memory Z W
  let R := (P.History n × E) ⊕ Work X M
  let encode (j : ℕ) (h : j ≤ n) : Gate (P.State j) (Work X M) :=
    Gate.embed (routing (P.historyTag h) (P.active j))
  have hstep (j : ℕ) (hj : j + 1 ≤ n) :=
    Gate.exists_transport (encode j (Nat.le_of_succ_le hj))
      ((P.advance j).thenGate (encode (j + 1) hj))
  choose step step_spec using hstep
  let initial := (encode 0 (Nat.zero_le n)).map (P.start.map v)
  have hrun (U : Gate (X × Bool) (X × Bool)) (j : ℕ) (hj : j ≤ n) :
      run (controlled U) (prefixSlots step j hj) initial =
        (encode j hj).map (P.frontier U j v) := by
    induction j with
    | zero => rw [P.frontier_zero]; rfl
    | succ j ih =>
      rw [prefixSlots, run_append, ih, run]
      change (step j hj).map
        ((controlled U).map ((encode j (Nat.le_of_succ_le hj)).map (P.frontier U j v))) = _
      rw [show (controlled U).map ((encode j (Nat.le_of_succ_le hj)).map (P.frontier U j v)) =
          (encode j (Nat.le_of_succ_le hj)).map (slotAt (P.active j) U (P.frontier U j v))
        from routed_query _ _ _ _, step_spec, P.frontier_succ]
      rfl
  let spare : Gate (Work X M) (Output X R) := Gate.embed (garbageOutput x)
  let keep : Gate (Output X (P.History n × E)) (Output X R) := Gate.embed spareOutput
  obtain ⟨finish, hfinish⟩ := Gate.exists_transport
    ((encode n le_rfl).thenGate spare) ((P.readout n le_rfl).thenGate keep)
  let D : Circuit X M R :=
    ⟨initial, ((encode 0 (Nat.zero_le n)).preserves _).trans ((P.start.preserves _).trans hv),
      prefixSlots step n le_rfl, spare.thenGate finish⟩
  refine ⟨M, R, inferInstance, inferInstance, D, prefixSlots_length _ _ _, fun U => ?_⟩
  change successBlock (finish.map (spare.map
    (run (controlled U) (prefixSlots step n le_rfl) initial))) = _
  rw [hrun]
  change successBlock (finish.map (((encode n le_rfl).thenGate spare).map _)) = _
  rw [hfinish]
  exact (spareOutput_block _).trans (P.readout_frontier U n le_rfl v)

/-- The trace of the successful block is the probability of the public success event. -/
theorem successBlock_trace (v : Output X E → ℂ) :
    (successBlock v).trace.re = success v := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, successBlock_diag, ← Complex.ofReal_sum, Complex.ofReal_re,
    success]

/-- G31's lower bound applies directly to finite measured programs with classical feedback. -/
theorem g31_feedback {d : ℕ} (P : Feedback (Fin d) W E) (x0 : Fin d)
    (v : Work (Fin d) W → ℂ) (hv : mass v = 1)
    (a : ℝ) (ha : 0 < a) (hsmall : a ^ 2 ≤ 1 / 8) (hd : dimensionThreshold a ≤ d)
    (hP : ∀ (U : Gate (Fin d × Bool) (Fin d × Bool)) (g b : Fin d → ℂ),
      Promised U x0 a g b →
        (2 / 3 : ℝ) ≤ (P.block U v).trace.re ∧
        Matrix.traceNorm (((P.block U v).trace.re)⁻¹ • P.block U v - projector g) / 2 ≤
          (1 / 100 : ℝ)) :
    (33 / 100 : ℝ) / a ^ 2 ≤ (P.queryDepth : ℝ) := by
  obtain ⟨M, R, _, _, D, hD, heq⟩ := P.exists_circuit x0 v hv
  rw [← hD]
  apply g31 x0 a ha hsmall hd D
  intro U g b h
  simpa only [← heq U, successBlock_trace, conditional] using hP U g b h

end Feedback

end
end
end QuantumAlgorithmResearch.InverseFreeAmplitudeAmplification
