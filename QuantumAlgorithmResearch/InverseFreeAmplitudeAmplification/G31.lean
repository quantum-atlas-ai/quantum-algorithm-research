module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm

/-!

# Exact-amplitude lower bound for forward-only amplification

Companion to `questions/inverse-free-amplitude-amplification.md` and G31.
-/

open scoped BigOperators

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeAmplification

@[expose] public section

noncomputable section

variable {A B C X W E : Type} [Fintype A] [Fintype B] [Fintype C]
  [Fintype X] [Fintype W] [Fintype E]

/-- Squared Hilbert-space norm of a finite coordinate vector. -/
def mass (v : A → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

/-- A known operation with its environment retained, or a unitary for equal spaces. -/
structure Gate (A B : Type) [Fintype A] [Fintype B] where
  map : (A → ℂ) →ₗ[ℂ] (B → ℂ)
  preserves : ∀ v, mass (map v) = mass v

/-- The composite of two known operations. -/
def Gate.thenGate (f : Gate A B) (g : Gate B C) : Gate A C where
  map := g.map.comp f.map
  preserves v := (g.preserves (f.map v)).trans (f.preserves v)

/-- A finite isometry on a retained register, applied independently to each other coordinate. -/
def Gate.lift {I : Type} [Fintype I] (f : Gate A B) : Gate (I × A) (I × B) where
  map :=
    { toFun := fun v i => f.map (fun j => v (i.1, j)) i.2
      map_add' := by intro u v; ext i; exact congrFun (f.map.map_add _ _) i.2
      map_smul' := by intro c v; ext i; exact congrFun (f.map.map_smul c _) i.2 }
  preserves v := by
    simp only [mass, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => f.preserves (fun j => v (i, j))

/-- Retaining the Kraus index turns a finite trace-preserving instrument into a gate. -/
def Gate.retainKraus {I : Type} [Fintype I]
    (K : I → (A → ℂ) →ₗ[ℂ] (B → ℂ)) (h : ∀ v, ∑ i, mass (K i v) = mass v) :
    Gate A (I × B) where
  map :=
    { toFun := fun v i => K i.1 v i.2
      map_add' := by intro u v; funext i; exact congrFun ((K i.1).map_add u v) i.2
      map_smul' := by intro c v; funext i; exact congrFun ((K i.1).map_smul c v) i.2 }
  preserves v := by
    calc
      _ = ∑ i, mass (K i v) := by
        simp only [mass, Fintype.sum_prod_type]
        rfl
      _ = mass v := h v

/-- The square norm is nonnegative. -/
theorem mass_nonneg (v : A → ℂ) : 0 ≤ mass v :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- A single coordinate vector. -/
def ket [DecidableEq A] (a : A) : A → ℂ := fun i => if i = a then 1 else 0

/-- A basis vector is normalized. -/
theorem mass_ket [DecidableEq A] (a : A) : mass (ket a) = 1 := by
  simp [mass, ket, apply_ite Complex.normSq]

/-- Real coordinate scaling in a complex amplitude. -/
theorem normSq_real_scale (r : ℝ) (z : ℂ) :
    Complex.normSq ((r : ℂ) * z) = r ^ 2 * Complex.normSq z := by
  simp [map_mul, Complex.normSq_ofReal, pow_two]

/-- A real rotation preserves the sum of the two complex coordinate masses. -/
theorem rotate_mass (r t : ℝ) (h : r ^ 2 + t ^ 2 = 1) (u v : ℂ) :
    Complex.normSq ((r : ℂ) * u - (t : ℂ) * v) +
      Complex.normSq ((t : ℂ) * u + (r : ℂ) * v) =
      Complex.normSq u + Complex.normSq v := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (u.re ^ 2 + u.im ^ 2 + v.re ^ 2 + v.im ^ 2) * h

/-- A flag flip at each unmarked address and a rotation at the marked address. -/
def block [DecidableEq X] (mark : Option X) (r t : ℝ) (h : r ^ 2 + t ^ 2 = 1) :
    Gate (X × Bool) (X × Bool) where
  map :=
    { toFun := fun v i =>
        if mark = some i.1 then
          if i.2 then (t : ℂ) * v (i.1, false) + (r : ℂ) * v (i.1, true)
          else (r : ℂ) * v (i.1, false) - (t : ℂ) * v (i.1, true)
        else v (i.1, !i.2)
      map_add' := by
        intro u v
        funext ⟨x, b⟩
        by_cases hm : mark = some x <;> cases b <;> simp [hm] <;> ring
      map_smul' := by
        intro c v
        funext ⟨x, b⟩
        by_cases hm : mark = some x <;> cases b <;> simp [hm] <;> ring }
  preserves v := by
    simp only [mass, Fintype.sum_prod_type, Fintype.sum_bool]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hm : mark = some x
    · simpa [hm, add_comm] using rotate_mass r t h (v (x, false)) (v (x, true))
    · simp [hm, add_comm]

/-- A diagonal gate with a phase for each address. -/
def phaseGate (z : X → ℂ) (hz : ∀ x, Complex.normSq (z x) = 1) :
    Gate (X × Bool) (X × Bool) where
  map :=
    { toFun := fun v i => z i.1 * v i
      map_add' := by intro u v; funext i; simp [mul_add]
      map_smul' := by intro c v; funext i; simp; ring }
  preserves v := by simp [mass, map_mul, hz]

abbrev Work (X W : Type) := (Bool × W) × (X × Bool)
abbrev Output (X E : Type) := X × (Bool × E)

/-- Put an oracle in the open-control block and the identity in the closed-control block. -/
def controlled (U : Gate (X × Bool) (X × Bool)) : Gate (Work X W) (Work X W) where
  map :=
    { toFun := fun v i => if i.1.1 then U.map (fun j => v (i.1, j)) i.2 else v i
      map_add' := by
        intro u v
        funext ⟨⟨b, w⟩, i⟩
        cases b
        · rfl
        · exact congrFun (U.map.map_add (fun j => u ((true, w), j))
            (fun j => v ((true, w), j))) i
      map_smul' := by
        intro c v
        funext ⟨⟨b, w⟩, i⟩
        cases b
        · rfl
        · exact congrFun (U.map.map_smul c (fun j => v ((true, w), j))) i }
  preserves v := by
    simp only [mass, Fintype.sum_prod_type, Fintype.sum_bool]
    congr 1
    apply Finset.sum_congr rfl
    intro w _
    convert U.preserves (fun j => v ((true, w), j)) using 1
    all_goals simp only [mass, Fintype.sum_prod_type, Fintype.sum_bool]
    rfl

/-- Controlled gates compose on each of the two control blocks. -/
theorem controlled_comp (U V : Gate (X × Bool) (X × Bool)) (v : Work X W → ℂ) :
    (controlled (U.thenGate V)).map v = (controlled V).map ((controlled U).map v) := by
  funext ⟨⟨b, w⟩, i⟩
  cases b <;> rfl

/-- An entire circuit with T forward calls, arbitrary finite memory, and a retained environment.
The closed control pads short branches. A fixed known gate before the first call is absorbed
into the initial vector. -/
structure Circuit (X W E : Type) [Fintype X] [Fintype W] [Fintype E] where
  initial : Work X W → ℂ
  normalized : mass initial = 1
  slots : List (Gate (Work X W) (Work X W))
  output : Gate (Work X W) (Output X E)

/-- Evaluate the slots in order; each slot applies a forward query then a known gate. -/
def run (Q : Gate A A) : List (Gate A A) → (A → ℂ) → A → ℂ
  | [], v => v
  | G :: L, v => run Q L (G.map (Q.map v))

/-- Norm preservation holds throughout an actual circuit execution. -/
theorem mass_run (Q : Gate A A) (L : List (Gate A A)) (v : A → ℂ) :
    mass (run Q L v) = mass v := by
  induction L generalizing v with
  | nil => rfl
  | cons G L ih => rw [run, ih, G.preserves, Q.preserves]

/-- Final purification including public success bit and discarded environment. -/
def Circuit.eval (D : Circuit X W E) (U : Gate (X × Bool) (X × Bool)) :
    Output X E → ℂ := D.output.map (run (controlled U) D.slots D.initial)

/-- Joint probability of success and a specified output basis label. -/
def joint (v : Output X E → ℂ) (x : X) : ℝ :=
  ∑ e, Complex.normSq (v (x, (true, e)))

/-- Public success probability. -/
def success (v : Output X E → ℂ) : ℝ := ∑ x, joint v x

/-- Joint success is a nonnegative subdistribution of the total mass. -/
theorem success_le_mass (v : Output X E → ℂ) : success v ≤ mass v := by
  simp only [success, joint, mass, Fintype.sum_prod_type, Fintype.sum_bool]
  exact Finset.sum_le_sum fun _ _ => le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

section Fourier

variable {L : ℕ} [NeZero L] [DecidableEq X]

abbrev Record (X : Type) (L : ℕ) := X → ZMod L

/-- The dot product of a phase assignment with a query record. -/
def dot (c : Record X L) : Record X L →+ ZMod L where
  toFun z := ∑ x, z x * c x
  map_zero' := by simp
  map_add' z w := by simp [add_mul, Finset.sum_add_distrib]

/-- The Fourier character associated with one record. -/
def character (c : Record X L) : AddChar (Record X L) ℂ :=
  ZMod.stdAddChar.compAddMonoidHom (dot c)

/-- A phase from the finite cyclic group has unit squared modulus. -/
theorem phase_normSq (k : ZMod L) : Complex.normSq (ZMod.stdAddChar k) = 1 := by
  rw [ZMod.stdAddChar_apply, ← Complex.sq_norm, Circle.norm_coe, one_pow]

omit [DecidableEq X] in
/-- Adding a count multiplies the two phase factors. -/
theorem character_add (c b z : Record X L) :
    character (c + b) z = character c z * character b z := by
  change ZMod.stdAddChar (∑ x, z x * (c x + b x)) = _
  rw [show (∑ x, z x * (c x + b x)) = dot c z + dot b z by
    simp [dot, mul_add, Finset.sum_add_distrib], AddChar.map_add_eq_mul]
  rfl

/-- A record supported at a single address contributes exactly that address's phase. -/
theorem character_single (z : Record X L) (x : X) :
    character (Pi.single x 1) z = ZMod.stdAddChar (z x) := by
  change ZMod.stdAddChar (∑ i, z i * Pi.single x 1 i) = _
  congr 1
  simp [Pi.single_apply, mul_ite]

omit [DecidableEq X] in
/-- Complex conjugation negates the record index of the character. -/
theorem character_conj (c z : Record X L) :
    star (character c z) = character (-c) z := by
  have hn : Complex.normSq (character c z) = 1 := phase_normSq (dot c z)
  have h := character_add c (-c) z
  have hz : character (0 : Record X L) z = 1 := by
    simp [character, dot]
  rw [add_neg_cancel, hz] at h
  have hne : character c z ≠ 0 := by
    intro he
    have hh : (0 : ℝ) = 1 :=
      (map_zero Complex.normSq).symm.trans ((congrArg Complex.normSq he).symm.trans hn)
    exact zero_ne_one hh
  apply mul_left_cancel₀ (a := character c z) hne
  calc
    character c z * star (character c z) = 1 := by
      change character c z * (starRingEnd ℂ) (character c z) = 1
      rw [Complex.mul_conj, hn, Complex.ofReal_one]
    _ = character c z * character (-c) z := h

/-- Distinct records are orthogonal on the finite phase grid. -/
theorem character_sum (c : Record X L) :
    ∑ z : Record X L, character c z = if c = 0 then (Fintype.card (Record X L) : ℂ) else 0 := by
  classical
  split_ifs with h
  · subst c
    simp [character, dot]
  · apply AddChar.sum_eq_zero_of_ne_one
    intro he
    apply h
    funext x
    have hx := DFunLike.congr_fun he (Pi.single x (1 : ZMod L))
    have hp : dot c (Pi.single x (1 : ZMod L)) = c x := by
      simp [dot, Pi.single_apply, ite_mul]
    have hh : ZMod.stdAddChar (dot c (Pi.single x (1 : ZMod L))) = 1 := hx
    rw [hp] at hh
    exact ZMod.injective_stdAddChar (hh.trans ZMod.stdAddChar.map_zero_eq_one.symm)

/-- Evaluate a coefficient table at the chosen phases. -/
def fourier (R : Record X L → A → ℂ) (z : Record X L) : A → ℂ :=
  ∑ c, character c z • R c

omit [Fintype A] [Fintype B] in
/-- A known linear gate acts on every coefficient by the same map. -/
theorem fourier_map (G : (A → ℂ) →ₗ[ℂ] (B → ℂ)) (R : Record X L → A → ℂ)
    (z : Record X L) :
    fourier (fun c => G (R c)) z = G (fourier R z) := by
  simp [fourier, map_sum]

/-- The scalar finite Parseval identity before division by the grid size. -/
theorem parseval (u : Record X L → ℂ) :
    ∑ z : Record X L, Complex.normSq (∑ c, character c z * u c) =
      (Fintype.card (Record X L) : ℝ) * ∑ c, Complex.normSq (u c) := by
  classical
  have hmul (c b : Record X L) :
      ∑ z : Record X L, character c z * star (character b z) =
        if c = b then (Fintype.card (Record X L) : ℂ) else 0 := by
    simp only [character_conj, ← character_add, character_sum, add_neg_eq_zero]
  have hx : (∑ z : Record X L, (∑ c, character c z * u c) *
      star (∑ c, character c z * u c)) =
      (Fintype.card (Record X L) : ℂ) * ∑ c, u c * star (u c) := by
    simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_comm]
    calc
      _ = ∑ b : Record X L,
          (if b = c then (Fintype.card (Record X L) : ℂ) * (u c * star (u c)) else 0) := by
        apply Finset.sum_congr rfl
        intro b _
        calc
          _ = (∑ z : Record X L, character b z * star (character c z)) * (u b * star (u c)) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun z _ => by ring
          _ = _ := by rw [hmul]; split_ifs with h <;> simp [h]
      _ = _ := by simp
  simp only [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_natCast,
    ← Complex.ofReal_sum, ← Complex.ofReal_mul] at hx
  exact Complex.ofReal_injective hx

end Fourier

section Records

variable {L : ℕ} [NeZero L] [DecidableEq X]

/-- Only an open query increases the count, at its own address. -/
def increment (i : Work X W) : Record X L :=
  if i.1.1 then Pi.single i.2.1 1 else 0

/-- Record update based directly on the block-diagonal query, with no inverse slot. -/
def recordStep (V Q : Gate (X × Bool) (X × Bool)) (G : Gate (Work X W) (Work X W))
    (R : Record X L → Work X W → ℂ) (c : Record X L) : Work X W → ℂ :=
  G.map fun i => (controlled Q).map ((controlled V).map (R (c - increment i))) i

/-- The exact table obtained by iterating the forward coefficient update. -/
def recordRun (V Q : Gate (X × Bool) (X × Bool)) :
    List (Gate (Work X W) (Work X W)) →
      (Record X L → Work X W → ℂ) → Record X L → Work X W → ℂ
  | [], R => R
  | G :: S, R => recordRun V Q S (recordStep V Q G R)

/-- Evaluation of one coefficient shift becomes multiplication by an address phase. -/
theorem fourier_shift (u : Record X L → ℂ) (b z : Record X L) :
    ∑ c, character c z * u (c - b) = character b z * ∑ c, character c z * u c := by
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (-b)) _ _ ?_
  intro c
  change character c z * u (c - b) = character b z * (character (c + -b) z * u (c + -b))
  rw [← mul_assoc, ← character_add]
  simp [sub_eq_add_neg]

/-- The coefficient step evaluates to the actual query followed by the known gate. -/
theorem fourier_recordStep (V Q : Gate (X × Bool) (X × Bool))
    (G : Gate (Work X W) (Work X W)) (R : Record X L → Work X W → ℂ) (z : Record X L) :
    fourier (recordStep V Q G R) z =
      G.map ((controlled ((V.thenGate Q).thenGate
        (phaseGate (fun x => ZMod.stdAddChar (z x)) (fun x => phase_normSq (z x))))).map
        (fourier R z)) := by
  unfold recordStep
  rw [fourier_map]
  congr 1
  rw [controlled_comp, controlled_comp]
  have hmap := (fourier_map (controlled Q).map (fun c => (controlled V).map (R c)) z).trans
    (congrArg (controlled Q).map (fourier_map (controlled V).map R z))
  funext ⟨⟨b, w⟩, x, f⟩
  have h := congrFun hmap ((b, w), (x, f))
  simp only [fourier, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  rw [fourier_shift (fun c => (controlled Q).map ((controlled V).map (R c)) ((b, w), (x, f))), h]
  cases b
  · simp [increment, character, dot, controlled]
  · simp [increment, character_single, controlled, phaseGate, Finset.mul_sum, mul_left_comm]

/-- Actual execution is recovered from the final record table for every phase assignment. -/
theorem fourier_recordRun (V Q : Gate (X × Bool) (X × Bool))
    (S : List (Gate (Work X W) (Work X W)))
    (R : Record X L → Work X W → ℂ) (z : Record X L) :
    fourier (recordRun V Q S R) z =
      run (controlled ((V.thenGate Q).thenGate
        (phaseGate (fun x => ZMod.stdAddChar (z x)) (fun x => phase_normSq (z x)))))
        S (fourier R z) := by
  induction S generalizing R with
  | nil => rfl
  | cons G S ih => rw [recordRun, ih, fourier_recordStep, run]

/-- Total nonnegative counts in the least-residue representatives. -/
def degree (c : Record X L) : ℕ := ∑ x, (c x).val

omit [NeZero L] [DecidableEq X] in
/-- Each individual count is bounded by the total degree. -/
theorem val_le_degree (c : Record X L) (x : X) : (c x).val ≤ degree c :=
  Finset.single_le_sum (f := fun y => (c y).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)

omit [Fintype W] [NeZero L] in
/-- Putting a query back into a predecessor adds at most one to the degree. -/
theorem degree_add_increment (c : Record X L) (i : Work X W) :
    degree (c + increment i) ≤ degree c + 1 := by
  unfold degree
  calc
    (∑ x, ((c + (increment i : Record X L)) x).val) ≤ ∑ x, ((c x).val + ((increment i : Record X L) x).val) :=
      Finset.sum_le_sum fun x _ => ZMod.val_add_le _ _
    _ ≤ (∑ x, (c x).val) + 1 := by
      rw [Finset.sum_add_distrib]
      apply Nat.add_le_add_left
      unfold increment
      split
      · have h1 : (1 : ZMod L).val ≤ 1 := by
          rw [ZMod.val_one_eq_one_mod]
          exact Nat.mod_le _ _
        simpa [Pi.single_apply, apply_ite ZMod.val] using h1
      · simp

omit [NeZero L] in
/-- A degree bound propagates by one across each forward slot. -/
theorem recordStep_degree (V Q : Gate (X × Bool) (X × Bool))
    (G : Gate (Work X W) (Work X W)) (R : Record X L → Work X W → ℂ)
    (k : ℕ) (hR : ∀ c, k < degree c → R c = 0) (c : Record X L) (hc : k + 1 < degree c) :
    recordStep V Q G R c = 0 := by
  unfold recordStep
  rw [show (fun i => (controlled Q).map ((controlled V).map (R (c - increment i))) i) = 0 by
    funext i
    have hi := degree_add_increment (c - increment i) i
    rw [sub_add_cancel] at hi
    rw [hR _ (by omega), map_zero, map_zero]
    , map_zero]

omit [NeZero L] in
/-- A nonzero coefficient after the given slots has total degree at most the budget. -/
theorem recordRun_degree (V Q : Gate (X × Bool) (X × Bool))
    (S : List (Gate (Work X W) (Work X W)))
    (R : Record X L → Work X W → ℂ) (k : ℕ) (hR : ∀ c, k < degree c → R c = 0)
    (c : Record X L) (hc : k + S.length < degree c) : recordRun V Q S R c = 0 := by
  induction S generalizing R k with
  | nil => exact hR c hc
  | cons G S ih =>
    exact ih _ (k + 1) (recordStep_degree V Q G R k hR) (by simp at hc; omega)

/-- A zero count at the marked address preserves the reference coefficient.
The strict bound rules out a predecessor with a wraparound count of L-1. -/
theorem recordRun_noHit (V : Gate (X × Bool) (X × Bool)) (m : X) (r t : ℝ)
    (hr : r ^ 2 + t ^ 2 = 1) (S : List (Gate (Work X W) (Work X W)))
    (R P : Record X L → Work X W → ℂ) (k : ℕ)
    (hR : ∀ c, k < degree c → R c = 0) (hP : ∀ c, k < degree c → P c = 0)
    (heq : ∀ c, c m = 0 → R c = P c) (hL : k + S.length < L)
    (c : Record X L) (hc : c m = 0) :
    recordRun V (block (some m) r t hr) S R c =
      recordRun V (block none r t hr) S P c := by
  induction S generalizing R P k with
  | nil => exact heq c hc
  | cons G S ih =>
    rw [recordRun, recordRun]
    refine ih _ _ (k + 1) (recordStep_degree _ _ _ _ _ hR) (recordStep_degree _ _ _ _ _ hP)
      ?_ (by simp at hL; omega)
    intro b hb
    unfold recordStep
    congr 1
    funext ⟨⟨ctrl, w⟩, x, f⟩
    cases ctrl
    · rw [show increment ((false, w), (x, f)) = (0 : Record X L) by rfl, sub_zero, heq _ hb]
      rfl
    · by_cases hx : x = m
      · subst x
        let pre : Record X L := b - increment ((true, w), (m, f))
        change (controlled (block (some m) r t hr)).map ((controlled V).map (R pre)) _ =
          (controlled (block none r t hr)).map ((controlled V).map (P pre)) _
        have hpre : (pre m).val = L - 1 := by
          have hne : L ≠ 1 := by simp at hL; omega
          have h1 : (1 : ZMod L).val = 1 := ZMod.val_one'' hne
          have h10 : (1 : ZMod L) ≠ 0 := by
            intro hz
            rw [hz, ZMod.val_zero] at h1
            omega
          rw [show pre m = -1 by simp [pre, increment, hb, Pi.sub_apply]]
          let : NeZero (1 : ZMod L) := ⟨h10⟩
          rw [ZMod.val_neg_of_ne_zero (1 : ZMod L), h1]
        have hk : k < degree pre := by
          have := val_le_degree pre m
          simp at hL
          omega
        rw [hR _ hk, hP _ hk]
        simp
      · have hb' : (b - (increment ((true, w), (x, f)) : Record X L)) m = 0 := by
          simp [increment, Pi.sub_apply, hb, Ne.symm hx]
        rw [heq _ hb']
        simp [controlled, block, Ne.symm hx]

/-- The initial table has its only coefficient at count zero. -/
def initialTable (v : A → ℂ) (c : Record X L) : A → ℂ :=
  if c = 0 then v else 0

omit [Fintype A] in
/-- Initial evaluation is independent of the phases. -/
theorem fourier_initial (v : A → ℂ) (z : Record X L) : fourier (initialTable v) z = v := by
  classical
  simp [fourier, initialTable, smul_ite, character, dot]

omit [Fintype A] [NeZero L] [DecidableEq X] in
/-- The initial table has degree zero. -/
theorem initial_degree (v : A → ℂ) (c : Record X L) (h : 0 < degree c) : initialTable v c = 0 := by
  have hn : c ≠ 0 := by
    intro hc
    simp [hc, degree] at h
  simp [initialTable, hn]

end Records

section Bound

variable [DecidableEq X] {L : ℕ} [NeZero L]

/-- The exact oracle built by the known preparation, one flag block, and address phases. -/
def instanceOracle (V : Gate (X × Bool) (X × Bool)) (m : Option X) (r t : ℝ)
    (h : r ^ 2 + t ^ 2 = 1) (z : Record X L) : Gate (X × Bool) (X × Bool) :=
  (V.thenGate (block m r t h)).thenGate
    (phaseGate (fun x => ZMod.stdAddChar (z x)) (fun x => phase_normSq (z x)))

/-- The output and success registers are obtained by applying the same known map to all records. -/
def Circuit.table (D : Circuit X W E) (V Q : Gate (X × Bool) (X × Bool))
    (c : Record X L) : Output X E → ℂ :=
  D.output.map (recordRun V Q D.slots (initialTable D.initial) c)

/-- Fourier evaluation of the final table is the actual output. -/
theorem Circuit.eval_eq_fourier (D : Circuit X W E) (V : Gate (X × Bool) (X × Bool))
    (m : Option X) (r t : ℝ) (h : r ^ 2 + t ^ 2 = 1) (z : Record X L) :
    fourier (D.table V (block m r t h)) z = D.eval (instanceOracle V m r t h z) := by
  unfold Circuit.table Circuit.eval instanceOracle
  rw [fourier_map, fourier_recordRun, fourier_initial]

omit [Fintype A] in
/-- A finite sum of coordinate masses obeys the same Parseval identity. -/
theorem parseval_coordinates (R : Record X L → A → ℂ) (f : B → A) :
    ∑ z : Record X L, ∑ b, Complex.normSq (fourier R z (f b)) =
      (Fintype.card (Record X L) : ℝ) * ∑ c, ∑ b, Complex.normSq (R c (f b)) := by
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Record X L))), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simpa only [fourier, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    parseval (fun c => R c (f b))

/-- The final coefficient vectors have unit total mass. -/
theorem Circuit.table_mass (D : Circuit X W E) (V : Gate (X × Bool) (X × Bool))
    (m : Option X) (r t : ℝ) (h : r ^ 2 + t ^ 2 = 1) :
    ∑ c : Record X L, mass (D.table V (block m r t h) c) = 1 := by
  have hp := parseval_coordinates (D.table V (block m r t h) : Record X L → Output X E → ℂ) id
  change (∑ z : Record X L, mass (fourier (D.table V (block m r t h)) z)) = _ at hp
  simp only [Circuit.eval_eq_fourier, Circuit.eval, D.output.preserves, mass_run,
    D.normalized, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hp
  have hn : (Fintype.card (Record X L) : ℝ) ≠ 0 := by positivity
  exact mul_left_cancel₀ hn (hp.symm.trans (mul_one _).symm)

/-- The marked and unmarked tables agree on all records that never query the mark. -/
theorem Circuit.table_noHit (D : Circuit X W E) (V : Gate (X × Bool) (X × Bool))
    (m : X) (r t : ℝ) (h : r ^ 2 + t ^ 2 = 1) (hL : D.slots.length < L)
    (c : Record X L) (hc : c m = 0) :
    D.table V (block (some m) r t h) c = D.table V (block none r t h) c := by
  unfold Circuit.table
  rw [recordRun_noHit V m r t h D.slots _ _ 0 (initial_degree D.initial)
    (initial_degree D.initial) (fun _ _ => rfl) (by simpa using hL) c hc]

omit [NeZero L] in
/-- The table kills any count whose degree exceeds the number of slots. -/
theorem Circuit.table_degree (D : Circuit X W E) (V Q : Gate (X × Bool) (X × Bool))
    (c : Record X L) (hc : D.slots.length < degree c) : D.table V Q c = 0 := by
  unfold Circuit.table
  rw [recordRun_degree V Q D.slots _ 0 (initial_degree D.initial) c (by simpa using hc), map_zero]

omit [DecidableEq X] in
/-- The number of nonzero addresses in a record cannot exceed its degree. -/
theorem card_hit_le_degree (S : Finset X) (c : Record X L) :
    (S.filter fun m => c m ≠ 0).card ≤ degree c := by
  unfold degree
  calc
    (S.filter fun m => c m ≠ 0).card =
        ∑ m ∈ S.filter (fun m => c m ≠ 0), (1 : ℕ) := by simp
    _ ≤ ∑ m ∈ S.filter (fun m => c m ≠ 0), (c m).val := by
      apply Finset.sum_le_sum
      intro m hm
      have hn := (Finset.mem_filter.mp hm).2
      exact Nat.one_le_iff_ne_zero.mpr (fun h => hn (ZMod.val_injective L (h.trans ZMod.val_zero.symm)))
    _ ≤ ∑ m, (c m).val :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-- If every oracle in the single-marked family has joint success at least b,
the number of possible marks times b is at most the forward budget plus one. -/
theorem finiteFamilyOverlapBound (D : Circuit X W E)
    (V : Gate (X × Bool) (X × Bool)) (S : Finset X) (r t b : ℝ)
    (h : r ^ 2 + t ^ 2 = 1) (hL : D.slots.length < L)
    (hb : ∀ m ∈ S, ∀ z : Record X L, b ≤ joint (D.eval (instanceOracle V (some m) r t h z)) m) :
    (S.card : ℝ) * b ≤ D.slots.length + 1 := by
  classical
  let ref : Record X L → Output X E → ℂ := D.table V (block none r t h)
  let a (m : X) : Record X L → Output X E → ℂ := D.table V (block (some m) r t h)
  have href : ∑ c, mass (ref c) = 1 := D.table_mass V none r t h
  have hm (m : X) (hmem : m ∈ S) : b ≤ ∑ c, joint (a m c) m := by
    have hp := parseval_coordinates (a m) (fun e : E => (m, (true, e)))
    change (∑ z : Record X L, joint (fourier (a m) z) m) =
      (Fintype.card (Record X L) : ℝ) * ∑ c, joint (a m c) m at hp
    have hh : (Fintype.card (Record X L) : ℝ) * b ≤
        ∑ z : Record X L, joint (fourier (a m) z) m := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        (Finset.sum_le_sum (s := Finset.univ) (fun z _ => by
          simpa only [a, D.eval_eq_fourier] using hb m hmem z) :
          (∑ _z : Record X L, b) ≤ ∑ z, joint (fourier (a m) z) m)
    rw [hp] at hh
    exact le_of_mul_le_mul_left hh (by positivity)
  have hsucc (v : Output X E → ℂ) : 0 ≤ joint v := by
    intro x
    exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hsplit (m : X) : (∑ c, joint (a m c) m) ≤
      ∑ c, ((if c m ≠ 0 then mass (ref c) else 0) + joint (ref c) m) := by
    have hsame (c : Record X L) (hc : c m = 0) : a m c = ref c :=
      D.table_noHit V m r t h hL c hc
    have heq : (∑ c with c m = 0, mass (a m c)) = ∑ c with c m = 0, mass (ref c) :=
      Finset.sum_congr rfl fun c hc => by rw [hsame c (Finset.mem_filter.mp hc).2]
    have hmass := D.table_mass (L := L) V (some m) r t h
    change ∑ c, mass (a m c) = 1 at hmass
    have hhit : (∑ c with c m ≠ 0, mass (a m c)) = ∑ c with c m ≠ 0, mass (ref c) := by
      have ha := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (fun c : Record X L => c m = 0) (fun c => mass (a m c))
      have hr := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (fun c : Record X L => c m = 0) (fun c => mass (ref c))
      linarith
    calc
      (∑ c, joint (a m c) m) =
          (∑ c with c m ≠ 0, joint (a m c) m) +
            ∑ c with ¬ c m ≠ 0, joint (a m c) m :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      _ ≤ (∑ c with c m ≠ 0, mass (a m c)) + ∑ c, joint (ref c) m := by
        apply add_le_add
        · exact Finset.sum_le_sum fun c _ =>
            (Finset.single_le_sum (fun x _ => hsucc (a m c) x) (Finset.mem_univ m)).trans
              (success_le_mass (a m c))
        · calc
            _ = ∑ c with ¬ c m ≠ 0, joint (ref c) m :=
              Finset.sum_congr rfl fun c hc =>
                congrArg (fun v => joint v m) (hsame c (not_not.mp (Finset.mem_filter.mp hc).2))
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun c _ _ => hsucc (ref c) m)
      _ = _ := by rw [hhit, Finset.sum_add_distrib, Finset.sum_filter]
  calc
    (S.card : ℝ) * b = ∑ m ∈ S, b := by simp
    _ ≤ ∑ m ∈ S, ∑ c, ((if c m ≠ 0 then mass (ref c) else 0) + joint (ref c) m) :=
      Finset.sum_le_sum fun m hm' => (hm m hm').trans (hsplit m)
    _ = ∑ c, ((S.filter fun m => c m ≠ 0).card * mass (ref c) + ∑ m ∈ S, joint (ref c) m) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp
    _ ≤ ∑ c, ((D.slots.length : ℝ) * mass (ref c) + mass (ref c)) := by
      apply Finset.sum_le_sum
      intro c _
      apply add_le_add
      · by_cases hc : degree c ≤ D.slots.length
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_hit_le_degree S c).trans hc)
            (mass_nonneg _)
        · have hz : ref c = 0 := D.table_degree V _ c (by omega)
          simp [hz, mass]
      · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun m _ _ => hsucc (ref c) m)).trans (success_le_mass (ref c))
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, href, mul_one]

end Bound

section Promise

variable [DecidableEq X]

/-- Squared Hilbert norms agree with the coordinate definition used in the circuit. -/
theorem mass_eq_norm_sq (v : EuclideanSpace ℂ A) : mass (WithLp.ofLp v) = ‖v‖ ^ 2 := by
  simp only [mass, EuclideanSpace.norm_sq_eq, Complex.sq_norm]

/-- In the equal-dimensional oracle interface a norm-preserving gate is a unitary. -/
theorem Gate.bijective (U : Gate A A) : Function.Bijective U.map := by
  have hi : Function.Injective U.map := by
    intro u v huv
    apply sub_eq_zero.mp
    have hv : U.map (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hm := U.preserves (u - v)
    rw [hv, show mass (0 : A → ℂ) = 0 by simp [mass]] at hm
    have hs : ‖(WithLp.toLp 2 (u - v) : EuclideanSpace ℂ A)‖ ^ 2 = 0 :=
      (mass_eq_norm_sq (WithLp.toLp 2 (u - v))).symm.trans hm.symm
    have hn : ‖(WithLp.toLp 2 (u - v) : EuclideanSpace ℂ A)‖ = 0 := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (u - v) : EuclideanSpace ℂ A)]
    exact congrArg WithLp.ofLp (norm_eq_zero.mp hn)
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

/-- A known unitary can map the input basis vector to any normalized vector. -/
theorem exists_preparation [DecidableEq A] (i : A) (v : A → ℂ) (hv : mass v = 1) :
    ∃ V : Gate A A, V.map (ket i) = v := by
  let u : EuclideanSpace ℂ A := WithLp.toLp 2 v
  have hu : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := (mass_eq_norm_sq u).symm.trans hv
    nlinarith [norm_nonneg u]
  let s : Set A := {i}
  let f : A → EuclideanSpace ℂ A := fun _ => u
  have hf : Orthonormal ℂ (s.domRestrict f) := by
    rw [orthonormal_iff_ite]
    intro x y
    have hxy : x = y := Subtype.ext (by
      have hx : x.val = i := x.property
      have hy : y.val = i := y.property
      exact hx.trans hy.symm)
    subst y
    simp [s, f, inner_self_eq_norm_sq_to_K, hu]
  obtain ⟨b, hb⟩ := hf.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let F := (EuclideanSpace.basisFun A ℂ).equiv b (Equiv.refl A)
  let P : EuclideanSpace ℂ A ≃ₗ[ℂ] (A → ℂ) := WithLp.linearEquiv 2 ℂ _
  refine ⟨⟨P.toLinearMap.comp (F.toLinearEquiv.toLinearMap.comp P.symm.toLinearMap), ?_⟩, ?_⟩
  · intro w
    change mass (WithLp.ofLp (F (WithLp.toLp 2 w))) = mass (WithLp.ofLp (WithLp.toLp 2 w))
    rw [mass_eq_norm_sq, mass_eq_norm_sq, F.norm_map]
  · have he : P.symm (ket i) = EuclideanSpace.basisFun A ℂ i := by
      ext j
      simp [P, ket, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]
    change P (F (P.symm (ket i))) = v
    rw [he, OrthonormalBasis.equiv_apply_basis]
    change P (b i) = v
    rw [hb i (by simp [s])]
    rfl

/-- A legal oracle has exactly the promised first column, with normalized good and bad vectors. -/
def Promised (U : Gate (X × Bool) (X × Bool)) (x0 : X) (a : ℝ) (g b : X → ℂ) : Prop :=
  mass g = 1 ∧ mass b = 1 ∧
  ∀ x f, U.map (ket (x0, false)) (x, f) =
    if f then (Real.sqrt (1 - a ^ 2) : ℂ) * b x else (a : ℂ) * g x

/-- The uniform state over potential marks, with the input flag set to false. -/
def uniformFlag (S : Finset X) (x : X × Bool) : ℂ :=
  if x.1 ∈ S ∧ x.2 = false then ((Real.sqrt (S.card : ℝ))⁻¹ : ℝ) else 0

/-- The uniform flag state on a nonempty set has norm one. -/
theorem uniformFlag_mass (S : Finset X) (hS : 0 < S.card) : mass (uniformFlag S) = 1 := by
  have hpos : 0 < (S.card : ℝ) := by exact_mod_cast hS
  have hs : (Real.sqrt (S.card : ℝ)) ^ 2 = S.card := Real.sq_sqrt hpos.le
  unfold mass
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, uniformFlag, Bool.true_eq_false,
    and_false, and_true, ite_false, apply_ite Complex.normSq, map_zero, zero_add,
    Complex.normSq_ofReal]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, ← pow_two, inv_pow, hs]
  exact mul_inv_cancel₀ hpos.ne'

variable {L : ℕ} [NeZero L]

/-- The good basis ray is fixed by the mark, even though its representative has a phase. -/
def goodKet (m : X) (z : Record X L) : X → ℂ :=
  fun x => ZMod.stdAddChar (z m) * ket m x

/-- Every marked oracle has the very same exact amplitude a, for all choices of phase. -/
theorem singleMark_promised (S : Finset X) (hS : 0 < S.card) (m : X) (hm : m ∈ S)
    (x0 : X) (a : ℝ) (ha : 0 < a) (ha1 : a < 1) (hp : a ^ 2 * (S.card : ℝ) ≤ 1)
    (V : Gate (X × Bool) (X × Bool)) (hV : V.map (ket (x0, false)) = uniformFlag S)
    (z : Record X L) :
    let r := a * Real.sqrt (S.card : ℝ)
    let t := Real.sqrt (1 - r ^ 2)
    ∃ h : r ^ 2 + t ^ 2 = 1, ∃ b : X → ℂ,
      Promised (instanceOracle V (some m) r t h z) x0 a (goodKet m z) b := by
  dsimp only
  have hpos : 0 < (S.card : ℝ) := by exact_mod_cast hS
  have hs : 0 < Real.sqrt (S.card : ℝ) := Real.sqrt_pos.2 hpos
  let r := a * Real.sqrt (S.card : ℝ)
  let t := Real.sqrt (1 - r ^ 2)
  have hr : r ^ 2 ≤ 1 := by
    dsimp [r]
    rwa [mul_pow, Real.sq_sqrt hpos.le]
  have hrt : r ^ 2 + t ^ 2 = 1 := by
    dsimp only [t]
    rw [Real.sq_sqrt (sub_nonneg.mpr hr)]
    ring
  let U := instanceOracle V (some m) r t hrt z
  let v := U.map (ket (x0, false))
  let q := Real.sqrt (1 - a ^ 2)
  have hq2 : q ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have hq : 0 < q := Real.sqrt_pos.2 (by nlinarith)
  have hra : r * (Real.sqrt (S.card : ℝ))⁻¹ = a := by
    dsimp [r]
    rw [mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]
  let b : X → ℂ := fun x => (q⁻¹ : ℝ) * v (x, true)
  have hgood (x : X) : v (x, false) = (a : ℂ) * goodKet m z x := by
    change ZMod.stdAddChar (z x) * (block (some m) r t hrt).map
      (V.map (ket (x0, false))) (x, false) = _
    rw [hV]
    by_cases hx : x = m
    · subst x
      simp [block, uniformFlag, hm, goodKet, ket]
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hra, mul_comm]
    · simp [block, uniformFlag, hx, Ne.symm hx, goodKet, ket]
  have hgoodnorm : mass (goodKet m z) = 1 := by
    simp [mass, goodKet, phase_normSq, ket, apply_ite Complex.normSq]
  have hnorm : mass v = 1 := (U.preserves _).trans (mass_ket _)
  have hbadmass : (∑ x, Complex.normSq (v (x, true))) = 1 - a ^ 2 := by
    simp only [mass, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib, hgood,
      normSq_real_scale, ← Finset.mul_sum] at hnorm
    change (∑ x, Complex.normSq (v (x, true))) + a ^ 2 * mass (goodKet m z) = 1 at hnorm
    rw [hgoodnorm, mul_one] at hnorm
    linarith
  refine ⟨hrt, b, hgoodnorm, ?_, ?_⟩
  · simp only [mass, b, normSq_real_scale, ← Finset.mul_sum, hbadmass, inv_pow, ← hq2]
    exact inv_mul_cancel₀ (pow_ne_zero _ hq.ne')
  · intro x f
    cases f
    · exact hgood x
    · change v (x, true) = (q : ℂ) * ((q⁻¹ : ℝ) * v (x, true))
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hq.ne', Complex.ofReal_one, one_mul]

end Promise

section TraceDistance

variable [DecidableEq X]

/-- The reduced density on the publicly successful branch, before normalization. -/
def successBlock (v : Output X E → ℂ) : Matrix X X ℂ :=
  fun i j => ∑ e, v (i, (true, e)) * star (v (j, (true, e)))

omit [Fintype X] [DecidableEq X] in
/-- The diagonal of the successful block is the joint output probability. -/
theorem successBlock_diag (v : Output X E → ℂ) (x : X) :
    successBlock v x x = (joint v x : ℂ) := by
  simp only [successBlock, joint, Complex.star_def, Complex.mul_conj, Complex.ofReal_sum]

/-- The normalized conditional state obtained by discarding the retained environment. -/
def conditional (v : Output X E → ℂ) : Matrix X X ℂ :=
  ((success v)⁻¹ : ℝ) • successBlock v

/-- The rank-one outer product of a pure vector. -/
def projector (g : X → ℂ) : Matrix X X ℂ := fun i j => g i * star (g j)

omit [DecidableEq X] in
/-- The trace of a pure outer product is its input mass. -/
theorem trace_projector (g : X → ℂ) : (projector g).trace = (mass g : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, projector, mass, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_sum]

omit [DecidableEq X] in
/-- The conditional state's trace is one on a nonzero success branch. -/
theorem trace_conditional (v : Output X E → ℂ) (hv : 0 < success v) :
    (conditional v).trace = 1 := by
  have h : (successBlock v).trace = (success v : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, successBlock_diag, success, Complex.ofReal_sum]
  rw [conditional, Matrix.trace_smul, h]
  change ((success v)⁻¹ : ℝ) * (success v : ℂ) = 1
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ hv.ne', Complex.ofReal_one]

omit [Fintype X] in
/-- A unit phase does not affect the target density. -/
theorem projector_good {L : ℕ} [NeZero L] (m : X) (z : Record X L) :
    projector (goodKet m z) = projector (ket m) := by
  have h : ZMod.stdAddChar (z m) * star (ZMod.stdAddChar (z m)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, phase_normSq, Complex.ofReal_one]
  ext i j
  simp only [projector, goodKet, star_mul]
  linear_combination (ket m i * star (ket m j)) * h

/-- A singleton measurement distinguishes two equal-trace states by at most their trace
distance. The sign reflection proof follows Qatlib's DiagonalTraceDistance lemma. -/
theorem diag_le_traceDistance (H : Matrix X X ℂ) (htr : H.trace = 0) (x : X) :
    |(H x x).re| ≤ Matrix.traceNorm H / 2 := by
  let U : Matrix X X ℂ := Matrix.diagonal (fun j => if j = x then 1 else -1)
  have hu : U.Isometry := by
    change U.conjTranspose * U = 1
    simp only [U, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext j k
    by_cases h : j = k
    · subst k
      by_cases hx : j = x <;> simp [hx]
    · simp [Matrix.diagonal, h]
  have ht : (U * H).trace = 2 * H x x := by
    have he (j : X) : (if j = x then (1 : ℂ) else -1) * H j j =
        2 * (if j = x then H j j else 0) - H j j := by
      by_cases h : j = x
      · simp [h]; ring
      · simp [h]
    change (∑ j, (U * H) j j) = _
    simp only [U, Matrix.diagonal_mul, he, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ x)]
    change 2 * H x x - H.trace = _
    rw [htr, sub_zero]
  have hb := Matrix.abs_trace_le_traceNorm (U * H)
  rw [Matrix.traceNorm_isometry_left (by convert hu using 1), ht, norm_mul] at hb
  have hr := Complex.abs_re_le_norm (H x x)
  norm_num at hb
  linarith

/-- A trace-distance guarantee on the success branch implies the required joint mass. -/
theorem joint_of_close (v : Output X E → ℂ) (m : X) (s ε : ℝ)
    (hs : 0 < s) (hε : ε ≤ 1) (hv : s ≤ success v)
    (hclose : Matrix.traceNorm (conditional v - projector (ket m)) / 2 ≤ ε) :
    s * (1 - ε) ≤ joint v m := by
  have hvpos := hs.trans_le hv
  have ht : (conditional v - projector (ket m)).trace = 0 := by
    rw [Matrix.trace_sub, trace_conditional v hvpos, trace_projector, mass_ket, Complex.ofReal_one, sub_self]
  have hh := (diag_le_traceDistance _ ht m).trans hclose
  have hd : ((conditional v - projector (ket m)) m m).re = joint v m / success v - 1 := by
    change (((success v)⁻¹ : ℝ) • successBlock v m m - projector (ket m) m m).re = _
    rw [successBlock_diag]
    have he : projector (ket m) m m = 1 := by simp [projector, ket]
    rw [he, Complex.sub_re, Complex.one_re]
    change (((success v)⁻¹ : ℝ) * (joint v m : ℂ)).re - 1 = _
    rw [← Complex.ofReal_mul, Complex.ofReal_re, div_eq_mul_inv, mul_comm]
  rw [hd] at hh
  have htest : 1 - ε ≤ joint v m / success v := by linarith [neg_abs_le (joint v m / success v - 1)]
  have hj := (le_div_iff₀ hvpos).mp htest
  calc
    s * (1 - ε) ≤ success v * (1 - ε) := mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr hε)
    _ ≤ joint v m := by rwa [mul_comm]

/-- The contract is success at least s and conditional trace distance at most epsilon for
every legal oracle at the same exact known amplitude. The circuit is fixed before U varies. -/
def Guarantees (D : Circuit X W E) (x0 : X) (a s ε : ℝ) : Prop :=
  ∀ (U : Gate (X × Bool) (X × Bool)) (g b : X → ℂ), Promised U x0 a g b →
    s ≤ success (D.eval U) ∧ Matrix.traceNorm (conditional (D.eval U) - projector g) / 2 ≤ ε

/-- The finite-dimensional, single-mark lower bound in the actual trace-distance contract. -/
theorem exactAmplitudeLower (D : Circuit X W E) (x0 : X) (a s ε : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hs : 0 < s) (hε : ε ≤ 1)
    (S : Finset X) (hS : 0 < S.card) (hp : a ^ 2 * (S.card : ℝ) ≤ 1)
    (hD : Guarantees D x0 a s ε) : (S.card : ℝ) * (s * (1 - ε)) ≤ D.slots.length + 1 := by
  obtain ⟨V, hV⟩ := exists_preparation (x0, false) (uniformFlag S) (uniformFlag_mass S hS)
  let L := D.slots.length + 1
  let : NeZero L := ⟨by dsimp [L]; omega⟩
  let r := a * Real.sqrt (S.card : ℝ)
  let t := Real.sqrt (1 - r ^ 2)
  have hr : r ^ 2 ≤ 1 := by
    dsimp [r]
    rwa [mul_pow, Real.sq_sqrt (by positivity)]
  have hrt : r ^ 2 + t ^ 2 = 1 := by
    dsimp only [t]
    rw [Real.sq_sqrt (sub_nonneg.mpr hr)]
    ring
  refine finiteFamilyOverlapBound D V S r t (s * (1 - ε)) hrt (L := L) (by dsimp [L]; omega) ?_
  intro m hm z
  obtain ⟨hp', b, hb⟩ := singleMark_promised S hS m hm x0 a ha ha1 hp V hV z
  obtain ⟨hs', hclose⟩ := hD _ _ _ hb
  rw [projector_good] at hclose
  exact joint_of_close _ m s ε hs hε hs' hclose

end TraceDistance

section G31

variable {d : ℕ}

/-- G31's finite-dimension threshold for each exact amplitude in the promise interval. -/
def dimensionThreshold (a : ℝ) : ℕ := ⌊(1 : ℝ) / a ^ 2⌋₊

/-- At every dimension at least the threshold, a 2/3-success strategy must pass the exact
single-mark query bound, with the conditional trace-distance error fixed to 1/100. -/
theorem g31_finite (x0 : Fin d) (a : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hd : dimensionThreshold a ≤ d) (D : Circuit (Fin d) W E)
    (hD : Guarantees D x0 a (2 / 3) (1 / 100)) :
    (33 / 50 : ℝ) * (dimensionThreshold a : ℝ) ≤ D.slots.length + 1 := by
  let S : Finset (Fin d) := Finset.univ.map (Fin.castLEEmb hd)
  have hcard : S.card = dimensionThreshold a := by simp [S]
  have ha2 : 0 < a ^ 2 := by positivity
  have hone : 1 ≤ (1 : ℝ) / a ^ 2 := (le_div_iff₀ ha2).2 (by nlinarith)
  have hS : 0 < S.card := by
    rw [hcard, dimensionThreshold]
    exact Nat.floor_pos.mpr hone
  have hp : a ^ 2 * (S.card : ℝ) ≤ 1 := by
    rw [hcard, dimensionThreshold, mul_comm]
    exact (le_div_iff₀ ha2).1 (Nat.floor_le (by positivity))
  have h := exactAmplitudeLower D x0 a (2 / 3) (1 / 100) ha ha1
    (by norm_num) (by norm_num) S hS hp hD
  rw [hcard] at h
  nlinarith

/-- For all sufficiently small positive known amplitudes, the G31 strategy uses at least
33/(100 a²) calls. The oracle slot type allows controlled forward calls. -/
theorem g31 (x0 : Fin d) (a : ℝ) (ha : 0 < a) (hsmall : a ^ 2 ≤ 1 / 8)
    (hd : dimensionThreshold a ≤ d) (D : Circuit (Fin d) W E)
    (hD : Guarantees D x0 a (2 / 3) (1 / 100)) :
    (33 / 100 : ℝ) / a ^ 2 ≤ D.slots.length := by
  have ha2 : 0 < a ^ 2 := by positivity
  have ha1 : a < 1 := by nlinarith
  have h := g31_finite x0 a ha ha1 hd D hD
  have hf := Nat.lt_floor_add_one ((1 : ℝ) / a ^ 2)
  change (1 : ℝ) / a ^ 2 < (dimensionThreshold a : ℝ) + 1 at hf
  have h8 : (8 : ℝ) ≤ 1 / a ^ 2 := (le_div_iff₀ ha2).2 (by linarith)
  have he : (33 / 100 : ℝ) / a ^ 2 = (33 / 100 : ℝ) * (1 / a ^ 2) := by ring
  rw [he]
  linarith

/-- Every strategy below the G31 budget has a legal oracle at that same exact amplitude
on which one of its two guarantees fails. -/
theorem g31_obstruction (x0 : Fin d) (a : ℝ) (ha : 0 < a) (hsmall : a ^ 2 ≤ 1 / 8)
    (hd : dimensionThreshold a ≤ d) (D : Circuit (Fin d) W E)
    (hT : (D.slots.length : ℝ) < (33 / 100 : ℝ) / a ^ 2) :
    ∃ (U : Gate (Fin d × Bool) (Fin d × Bool)) (g b : Fin d → ℂ),
      Promised U x0 a g b ∧
      (success (D.eval U) < (2 / 3 : ℝ) ∨
        (1 / 100 : ℝ) < Matrix.traceNorm (conditional (D.eval U) - projector g) / 2) := by
  by_contra hn
  apply (not_le_of_gt hT)
  apply g31 x0 a ha hsmall hd D
  intro U g b h
  exact ⟨le_of_not_gt fun ht => hn ⟨U, g, b, h, Or.inl ht⟩,
    le_of_not_gt fun ht => hn ⟨U, g, b, h, Or.inr ht⟩⟩

end G31

section Upper

variable [DecidableEq X]

/-- Prepare the known input, apply one ordinary oracle call, and retain one flag slice. -/
def trial (U : Gate (X × Bool) (X × Bool)) (x0 : X) (f : Bool) : X → ℂ :=
  fun x => U.map (ket (x0, false)) (x, f)

/-- A successful trial returns the promised good density with weight a². -/
theorem trial_good (U : Gate (X × Bool) (X × Bool)) (x0 : X) (a : ℝ) (g b : X → ℂ)
    (h : Promised U x0 a g b) : projector (trial U x0 false) = a ^ 2 • projector g := by
  ext i j
  have hi := h.2.2 i false
  have hj := h.2.2 j false
  change trial U x0 false i = (a : ℂ) * g i at hi
  change trial U x0 false j = (a : ℂ) * g j at hj
  change trial U x0 false i * star (trial U x0 false j) =
    (a ^ 2 : ℝ) • (g i * star (g j))
  rw [hi, hj, star_mul, Complex.star_def, Complex.conj_ofReal]
  change ((a : ℂ) * g i) * (star (g j) * (a : ℂ)) =
    ((a ^ 2 : ℝ) : ℂ) * (g i * star (g j))
  push_cast
  ring

/-- The probability of the failure flag on an actual ordinary query is 1-a². -/
theorem trial_bad (U : Gate (X × Bool) (X × Bool)) (x0 : X) (a : ℝ) (g b : X → ℂ)
    (h : Promised U x0 a g b) (ha : a ^ 2 ≤ 1) :
    mass (trial U x0 true) = 1 - a ^ 2 := by
  unfold mass trial
  simp only [h.2.2, ite_true, normSq_real_scale, ← Finset.mul_sum]
  change Real.sqrt (1 - a ^ 2) ^ 2 * mass b = _
  rw [h.2.1, mul_one, Real.sq_sqrt (sub_nonneg.mpr ha)]

/-- The successful output block of the protocol that queries a fresh input, measures its flag,
retains that system on success, and on failure discards it and enters the smaller budget. -/
def repeatBlock (U : Gate (X × Bool) (X × Bool)) (x0 : X) : ℕ → Matrix X X ℂ
  | 0 => 0
  | n + 1 => projector (trial U x0 false) + mass (trial U x0 true) • repeatBlock U x0 n

/-- The protocol uses at most n ordinary calls and its exact unnormalized output is the good
projector times the probability of seeing at least one success in n trials. -/
theorem repeatBlock_eq (U : Gate (X × Bool) (X × Bool)) (x0 : X) (a : ℝ) (g b : X → ℂ)
    (h : Promised U x0 a g b) (ha : a ^ 2 ≤ 1) (n : ℕ) :
    repeatBlock U x0 n = (1 - (1 - a ^ 2) ^ n) • projector g := by
  induction n with
  | zero => simp [repeatBlock]
  | succ n ih =>
    rw [repeatBlock, trial_good U x0 a g b h, trial_bad U x0 a g b h ha, ih,
      smul_smul, ← add_smul]
    congr 1
    rw [pow_succ]
    ring

/-- The no-success probability is bounded by the reciprocal of one plus the expected hits. -/
theorem failure_bound (p : ℝ) (hp1 : p ≤ 1) (n : ℕ) :
    (1 - p) ^ n * (1 + n * p) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hb : (1 - p) * (1 + ((n : ℝ) + 1) * p) ≤ 1 + n * p := by
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity) (sq_nonneg p)]
    push_cast
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hb (pow_nonneg (sub_nonneg.mpr hp1) _)).trans ih

/-- An explicit budget for the ordinary-query repetition protocol. -/
def repeatBudget (a : ℝ) : ℕ := ⌈(2 : ℝ) / a ^ 2⌉₊

/-- The ordinary-query upper bound reaches success at least 2/3 and exact output, for every
oracle at the same amplitude. The same budget is at most 3/a². -/
theorem g31_upper (x0 : X) (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    (repeatBudget a : ℝ) ≤ 3 / a ^ 2 ∧
    ∀ (U : Gate (X × Bool) (X × Bool)) (g b : X → ℂ), Promised U x0 a g b →
      ∃ s : ℝ, (2 / 3 : ℝ) ≤ s ∧ repeatBlock U x0 (repeatBudget a) = s • projector g := by
  have hp : 0 < a ^ 2 := by positivity
  have hp1 : a ^ 2 ≤ 1 := by nlinarith
  have hn : (2 : ℝ) / a ^ 2 ≤ repeatBudget a := Nat.le_ceil _
  have hn' : (repeatBudget a : ℝ) < 2 / a ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ 1 / a ^ 2 := (le_div_iff₀ hp).2 (by simpa using hp1)
    have he : (3 : ℝ) / a ^ 2 = 2 / a ^ 2 + 1 / a ^ 2 := by ring
    linarith
  · intro U g b h
    have hmul : (2 : ℝ) ≤ (repeatBudget a : ℝ) * a ^ 2 := (div_le_iff₀ hp).1 hn
    have hf := failure_bound (a ^ 2) hp1 (repeatBudget a)
    have hnonneg : 0 ≤ (1 - a ^ 2) ^ repeatBudget a := pow_nonneg (sub_nonneg.mpr hp1) _
    have h3 : (1 - a ^ 2) ^ repeatBudget a * 3 ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by linarith) hnonneg).trans hf
    refine ⟨1 - (1 - a ^ 2) ^ repeatBudget a, ?_,
      repeatBlock_eq U x0 a g b h hp1 (repeatBudget a)⟩
    linarith

end Upper

end
end
end QuantumAlgorithmResearch.InverseFreeAmplitudeAmplification
