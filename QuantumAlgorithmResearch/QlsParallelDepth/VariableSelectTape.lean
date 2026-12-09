module

public import QuantumAlgorithmResearch.QlsParallelDepth.SignedSelect
public import QuantumAlgorithmResearch.QlsParallelDepth.TapeLaws

/-!

A lane executes its walk the number of times indicated by a physical
prefix bank. Every scheduled opcode is charged, including on branches
whose shorter length disables it.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.VariableSelectTape

open PhysicalTape

structure Ports (n aw vw cap : ℕ) where
  prefixBank : Register n cap
  phase : Fin n
  location : Register n aw
  value : Register n vw

def control {n aw vw cap : ℕ} (p : Ports n aw vw cap) (k : Fin cap) :
    SignedSelect.ControlPort n aw vw :=
  ⟨p.prefixBank k, p.phase, p.location, p.value⟩

def cells {n aw slots vw cap : ℕ} (p : Ports n aw vw cap) (raw : List (Op n aw slots vw)) :
    List (Fin cap) → Tape n aw slots vw
  | [] => []
  | k :: rest => SignedSelect.enabled (control p k) raw ++ cells p raw rest

/-- Capped variable-length SELECT uses the same paid walk opcode
sequence at every physical slot. -/
def tape {n aw slots vw cap : ℕ} (p : Ports n aw vw cap) (raw : List (Op n aw slots vw)) :
    Tape n aw slots vw :=
  cells p raw (List.finRange cap)

def Masked {n aw vw cap : ℕ} (p : Ports n aw vw cap) (mag : ℕ) (x : Reg n) : Prop :=
  (∀ k, x (p.prefixBank k) = decide (k.val < mag)) ∧
    x p.phase = false ∧ (∀ i, x (p.location i) = false) ∧ (∀ i, x (p.value i) = false)

private def Supported {n aw vw cap : ℕ} (p : Ports n aw vw cap) (mag : ℕ) (ψ : QState (Reg n)) : Prop :=
  ∀ x, ¬ Masked p mag x → ψ x = 0

private theorem op_supported {n aw slots vw ticks cap : ℕ}
    (p : Ports n aw vw cap) (mag : ℕ) (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (op : Op n aw slots vw) (h : ∀ k, SignedSelect.Keeps (control p k) op) (hcap : 0 < cap)
    (ψ : QState (Reg n)) (hψ : Supported p mag ψ) :
    Supported p mag (ApplyGate (op.matrix D) ψ) := by
  intro y hy
  unfold ApplyGate Matrix.mulVec dotProduct
  apply Finset.sum_eq_zero
  intro x _
  change op.matrix D y x * ψ x = 0
  by_cases hx : Masked p mag x
  · have hn : op.matrix D y x = 0 := by
      by_contra hn
      have he (i : Fin n) (hi : i ∉ op.support) : y i = x i := by
        by_contra hb
        exact hn (op.matrix_off D i hi y x hb)
      have h0 := h ⟨0, hcap⟩
      exact hy ⟨fun k => (he _ (h k).1).trans (hx.1 k), (he _ h0.2.1).trans hx.2.1,
        fun i => (he _ (h0.2.2.1 i)).trans (hx.2.2.1 i),
        fun i => (he _ (h0.2.2.2 i)).trans (hx.2.2.2 i)⟩
    rw [hn, zero_mul]
  · rw [hψ x hx, mul_zero]

private theorem raw_supported {n aw slots vw ticks cap : ℕ}
    (p : Ports n aw vw cap) (mag : ℕ) (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (raw : List (Op n aw slots vw)) (h : ∀ op ∈ raw, ∀ k, SignedSelect.Keeps (control p k) op)
    (hcap : 0 < cap) (ψ : QState (Reg n)) (hψ : Supported p mag ψ) :
    Supported p mag (ApplyGate (wordMatrix D raw) ψ) := by
  induction raw generalizing ψ with
  | nil => simpa [wordMatrix, applyGate_one] using hψ
  | cons op tail ih =>
    rw [wordMatrix, applyGate_mul]
    exact ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) _
      (op_supported p mag D op (h op List.mem_cons_self) hcap ψ hψ)

private theorem cells_correct {n aw slots vw ticks cap : ℕ}
    (p : Ports n aw vw cap) (mag : ℕ) (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (raw : List (Op n aw slots vw))
    (h : ∀ op ∈ raw, ∀ k, SignedSelect.Admissible (control p k) op ∧ SignedSelect.Keeps (control p k) op)
    (xs : List (Fin cap)) (ψ : QState (Reg n)) (hψ : Supported p mag ψ) :
    PhysicalTape.run D (cells p raw xs) ψ =
      ApplyGate (wordMatrix D raw ^ xs.countP (fun k => decide (k.val < mag))) ψ := by
  induction xs generalizing ψ with
  | nil => simp [cells, PhysicalTape.run, applyGate_one]
  | cons k xs ih =>
    have hin (x : Reg n) :
        ¬ (x (control p k).flag = decide (k.val < mag) ∧ SignedSelect.Clean (control p k) x) →
        ψ x = 0 := fun hx => hψ x (fun hm => hx ⟨hm.1 k, hm.2⟩)
    rw [cells, PhysicalTape.run_append, SignedSelect.enabled_correct D (control p k) raw _ ψ
      (fun op hop => h op hop k) hin]
    by_cases hk : k.val < mag
    · simp only [hk, decide_true, ite_true, List.countP_cons]
      rw [ih _ (raw_supported p mag D raw (fun op hop j => (h op hop j).2)
        (Nat.pos_of_ne_zero (fun hc => by simpa [hc] using k.isLt)) ψ hψ), pow_succ, applyGate_mul]
    · simpa only [hk, decide_false, Bool.false_eq_true, ite_false, List.countP_cons, Nat.add_zero] using
        ih ψ hψ

/-- Correct as an operator on each length fibre, including when the
data are entangled with other lanes and spectator registers. -/
theorem tape_correct {n aw slots vw ticks cap : ℕ}
    (p : Ports n aw vw cap) (mag : ℕ) (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (raw : List (Op n aw slots vw))
    (h : ∀ op ∈ raw, ∀ k, SignedSelect.Admissible (control p k) op ∧ SignedSelect.Keeps (control p k) op)
    (ψ : QState (Reg n)) (hψ : ∀ x, ¬ Masked p mag x → ψ x = 0) :
    PhysicalTape.run D (tape p raw) ψ = ApplyGate (wordMatrix D raw ^ min cap mag) ψ := by
  rw [tape, cells_correct p mag D raw h _ ψ hψ]
  congr 2
  have hCount (c : ℕ) : ((List.finRange c).countP (fun i => decide (i.val < mag))) = min c mag := by
    induction c with
    | zero => rfl
    | succ c ih =>
      rw [List.finRange_succ_last, List.countP_append]
      have hmap :
          ((List.finRange c).map Fin.castSucc).countP (fun i => decide (i.val < mag)) =
            (List.finRange c).countP (fun i => decide (i.val < mag)) := by simp [List.countP_map, Function.comp_def]
      rw [hmap, ih]
      by_cases hc : c < mag
      · simp [hc, min_eq_left (Nat.le_of_lt hc)]
      · have he : min (c + 1) mag = mag := min_eq_right (by omega)
        simp [hc, he, min_eq_right (Nat.le_of_not_gt hc)]
  exact hCount cap

/-- The same uniform opcode count applies on short and long branches. -/
theorem tape_queries {n aw slots vw cap : ℕ} (p : Ports n aw vw cap) (raw : List (Op n aw slots vw)) :
    (resources (tape p raw)).2.1 = 2 * cap * (raw.map (fun op => op.units.2)).sum := by
  have h (xs : List (Fin cap)) :
      (resources (cells p raw xs)).2.1 = xs.length * (2 * (raw.map (fun op => op.units.2)).sum) := by
    induction xs with
    | nil => simp [cells, resources, countTape]
    | cons k xs ih =>
      simp only [cells, resources_append, SignedSelect.enabled_queries, ih, List.length_cons, Nat.succ_mul]
      omega
  simp only [tape, h, List.length_finRange, ← Nat.mul_assoc]
  rw [Nat.mul_comm cap 2]

/-- The gate work of one controlled occurrence of an original opcode. -/
def gateWork {n aw slots vw : ℕ} : Op n aw slots vw → ℕ
  | .gate g => ControlWord.gateCost g
  | .query (.row ..) | .query (.col ..) => 15 * aw
  | .query (.value ..) => 15 * vw

private theorem instruction_resources {n aw slots vw : ℕ}
    (c : SignedSelect.ControlPort n aw vw) (op : Op n aw slots vw) :
    resources (SignedSelect.instruction c op) =
      (gateWork op, 2 * op.units.2, gateWork op + 2 * op.units.2) := by
  cases op with
  | gate g => simp [SignedSelect.instruction, gateWork, Op.units, serial_resources, ControlWord.gate_length]
  | query q =>
    cases q <;> simp [SignedSelect.instruction, gateWork, Op.units, ControlledRead.location,
      ControlledRead.value, ControlledRead.resources]

private theorem enabled_resources {n aw slots vw : ℕ}
    (c : SignedSelect.ControlPort n aw vw) (raw : List (Op n aw slots vw)) :
    let g := (raw.map gateWork).sum
    let q := 2 * (raw.map (fun op => op.units.2)).sum
    resources (SignedSelect.enabled c raw) = (g, q, g + q) := by
  induction raw with
  | nil => rfl
  | cons op tail ih =>
    change resources (SignedSelect.instruction c op ++ SignedSelect.enabled c tail) = _
    simp only [resources_append, instruction_resources, ih, List.map_cons, List.sum_cons, Prod.mk.injEq,
      Nat.mul_add]
    exact ⟨True.intro, True.intro, by omega⟩

/-- Gate work and depth are counted from the same scheduled tape that
executes the fibre-wise powers, uniformly over the point table. -/
theorem tape_resources {n aw slots vw cap : ℕ} (p : Ports n aw vw cap) (raw : List (Op n aw slots vw)) :
    let g := (raw.map gateWork).sum
    let q := 2 * (raw.map (fun op => op.units.2)).sum
    resources (tape p raw) = (cap * g, cap * q, cap * (g + q)) := by
  have h (xs : List (Fin cap)) :
      let g := (raw.map gateWork).sum
      let q := 2 * (raw.map (fun op => op.units.2)).sum
      resources (cells p raw xs) = (xs.length * g, xs.length * q, xs.length * (g + q)) := by
    induction xs with
    | nil => simp [cells, resources, countTape]
    | cons k xs ih =>
      simp only [cells, resources_append, enabled_resources, ih, List.length_cons, Nat.succ_mul,
        Prod.mk.injEq]
      exact ⟨by omega, by omega, by omega⟩
  simp only [tape, h, List.length_finRange]

end QuantumAlgorithmResearch.QlsParallelDepth.VariableSelectTape
