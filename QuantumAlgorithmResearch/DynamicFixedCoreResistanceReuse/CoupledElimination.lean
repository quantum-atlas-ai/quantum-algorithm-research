module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.StarElimination
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp

/-!

# Fixed-grid rounding along an executed elimination prefix
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

@[expose] public section

variable {V : Type} {w : ℕ}

/-- On a shared occurrence history, each oriented edge carries its exact
rational weight and the weight on the fixed word grid. -/
structure CoupledEdge (V : Type) (w : ℕ) where
  source : V
  target : V
  ideal : ℚ
  rounded : BitVec w

/-- Initialize the two conductances from the same literal input record. -/
def CoupledEdge.start (edge : ConductanceEdge V w) : CoupledEdge V w :=
  ⟨edge.source, edge.target, edge.word.toNat, edge.word⟩

def CoupledEdge.close (edge : CoupledEdge V w) (floorWeight : ℕ) (l : ℝ) : Prop :=
  floorWeight ≤ edge.rounded.toNat ∧
    l * (edge.ideal : ℝ) ≤ (edge.rounded.toNat : ℝ) ∧ (edge.rounded.toNat : ℝ) ≤ (edge.ideal : ℝ)

/-- The integer quotient rounds a harmonic weight down to the given grid. -/
def roundedHarmonic (a b : BitVec w) : BitVec w :=
  BitVec.ofNat w ((a.toNat * b.toNat) / (a.toNat + b.toNat))

/-- The returned bitvector is the exact quotient, with no wrapped numerator
or reduction of the quotient. -/
theorem roundedHarmonic_exact (a b : BitVec w) :
    (roundedHarmonic a b).toNat = (a.toNat * b.toNat) / (a.toNat + b.toNat) := by
  have ha : (a.toNat * b.toNat) / (a.toNat + b.toNat) ≤ a.toNat :=
    Nat.div_le_of_le_mul (by
      rw [Nat.add_mul, Nat.mul_comm b.toNat a.toNat]
      omega)
  rw [roundedHarmonic, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ha.trans_lt a.isLt)]

/-- If both input words are at least twice a positive grid weight, floor
rounding preserves that grid weight and loses at most one unit. -/
theorem roundedHarmonic_error (a b : BitVec w) (m : ℕ) (hm : 0 < m)
    (ha : 2 * m ≤ a.toNat) (hb : 2 * m ≤ b.toNat) :
    m ≤ (roundedHarmonic a b).toNat ∧
      (1 - 1 / (m : ℝ)) * harmonicConductance (a.toNat : ℝ) (b.toNat : ℝ) ≤
        ((roundedHarmonic a b).toNat : ℝ) ∧
      ((roundedHarmonic a b).toNat : ℝ) ≤ harmonicConductance (a.toNat : ℝ) (b.toNat : ℝ) := by
  let A := a.toNat
  let B := b.toNat
  let C := A + B
  let D := A * B
  have hC : 0 < C := by dsimp [C, A, B]; omega
  have hA : m * (A + B) ≤ A * B := by
    have hA' : 2 * m * A ≤ B * A := Nat.mul_le_mul_right _ hb
    have hB' : 2 * m * B ≤ A * B := Nat.mul_le_mul_right _ ha
    rw [Nat.mul_comm B A] at hA'
    simp only [Nat.mul_add, Nat.mul_assoc] at *
    omega
  have hMin : m ≤ D / C := (Nat.le_div_iff_mul_le hC).mpr hA
  have hMod := Nat.mod_lt D hC
  have hDivision := Nat.mod_add_div D C
  have hlo : (D / C : ℕ) * C ≤ D := by rw [Nat.mul_comm]; omega
  have hhi : D < (D / C + 1) * C := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (D / C)]
    omega
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hLower : (m : ℝ) ≤ (D : ℝ) / (C : ℝ) := by
    apply (le_div_iff₀ hCR).mpr
    exact_mod_cast hA
  have hUpper : ((D / C : ℕ) : ℝ) ≤ (D : ℝ) / (C : ℝ) :=
    (le_div_iff₀ hCR).mpr (by exact_mod_cast hlo)
  have hNext : (D : ℝ) / (C : ℝ) < ((D / C : ℕ) : ℝ) + 1 :=
    (div_lt_iff₀ hCR).mpr (by exact_mod_cast hhi)
  have hLoss : 1 ≤ (1 / (m : ℝ)) * ((D : ℝ) / (C : ℝ)) := by
    simpa only [div_mul_cancel₀ _ hmR.ne'] using mul_le_mul_of_nonneg_left hLower (by positivity : 0 ≤ 1 / (m : ℝ))
  rw [roundedHarmonic_exact]
  change m ≤ D / C ∧ (1 - 1 / (m : ℝ)) * harmonicConductance (A : ℝ) (B : ℝ) ≤
    ((D / C : ℕ) : ℝ) ∧ ((D / C : ℕ) : ℝ) ≤ harmonicConductance (A : ℝ) (B : ℝ)
  have he : harmonicConductance (A : ℝ) (B : ℝ) = (D : ℝ) / (C : ℝ) := by
    simp only [harmonicConductance, D, C, Nat.cast_mul, Nat.cast_add]
  rw [he]
  refine ⟨hMin, ?_, hUpper⟩
  rw [sub_mul, one_mul]
  linarith only [hLoss, hNext]

/-- The exact and rounded update use the same selected neighbor addresses. -/
def CoupledEdge.combine (a b : CoupledEdge V w) : CoupledEdge V w :=
  ⟨a.target, b.target, a.ideal * b.ideal / (a.ideal + b.ideal), roundedHarmonic a.rounded b.rounded⟩

/-- One coupled update loses one factor of relative precision, including
the effects of perturbation at either of its incident edges. -/
theorem CoupledEdge.combine_close (a b : CoupledEdge V w) (m s : ℕ) (hm : 0 < m) (hms : m ≤ s)
    (l : ℝ) (hl : 0 < l)
    (ha : a.close (2 * s) l) (hb : b.close (2 * s) l) :
    (a.combine b).close s ((1 - 1 / (m : ℝ)) * l) := by
  have hs : 0 < s := hm.trans_le hms
  obtain ⟨hMin, _, _⟩ := roundedHarmonic_error a.rounded b.rounded s hs ha.1 hb.1
  obtain ⟨_, hGrid, hUpper⟩ := roundedHarmonic_error a.rounded b.rounded m hm
    ((Nat.mul_le_mul_left 2 hms).trans ha.1) ((Nat.mul_le_mul_left 2 hms).trans hb.1)
  have hPosA : 0 ≤ (a.ideal : ℝ) := (Nat.cast_nonneg _).trans ha.2.2
  have hPosB : 0 ≤ (b.ideal : ℝ) := (Nat.cast_nonneg _).trans hb.2.2
  obtain ⟨hL, hU⟩ := harmonicConductance_sandwich hPosA hPosB hl zero_lt_one
    ha.2.1 hb.2.1 (by simpa only [one_mul] using ha.2.2) (by simpa only [one_mul] using hb.2.2)
  have hf : 0 ≤ 1 - 1 / (m : ℝ) := by
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    exact sub_nonneg.mpr ((div_le_one hmR).mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm.ne'))
  simp only [CoupledEdge.close, CoupledEdge.combine, Rat.cast_div, Rat.cast_add, Rat.cast_mul]
  refine ⟨hMin, ?_, hUpper.trans (by simpa only [one_mul, harmonicConductance] using hU)⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hL hf).trans hGrid

/-- Visit each occurrence once. A loop at the pivot is discarded and
discarding it leaves the other occurrence order intact. Incident edges are
oriented out of the pivot. -/
def splitCoupledPivot [DecidableEq V] (v : V) :
    List (CoupledEdge V w) → (List (CoupledEdge V w) × List (CoupledEdge V w)) × ℕ
  | [] => (([], []), 0)
  | edge :: rest =>
    let ((incident, retained), probes) := splitCoupledPivot v rest
    if edge.source = v then
      if edge.target = v then ((incident, retained), probes + 1)
      else ((edge :: incident, retained), probes + 1)
    else if edge.target = v then
      (({ edge with source := edge.target, target := edge.source } :: incident, retained), probes + 1)
    else ((incident, edge :: retained), probes + 1)

/-- The scan preserves weights of all retained and oriented occurrences.
The counter comes from the same graph traversal as the split. -/
theorem splitCoupledPivot_spec [DecidableEq V] (v : V) (edges : List (CoupledEdge V w))
    (m : ℕ) (l : ℝ) (h : ∀ edge ∈ edges, edge.close m l) :
    let r := splitCoupledPivot v edges
    (∀ edge ∈ r.1.1, edge.close m l) ∧ (∀ edge ∈ r.1.2, edge.close m l) ∧
      r.1.1.length + r.1.2.length ≤ edges.length ∧ r.2 = edges.length := by
  induction edges with
  | nil => simp [splitCoupledPivot]
  | cons edge rest ih =>
    have hE := h edge (List.mem_cons_self ..)
    obtain ⟨hi, hr, htotal, hcount⟩ := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    let r := splitCoupledPivot v rest
    change r.1.1.length + r.1.2.length ≤ rest.length at htotal
    change r.2 = rest.length at hcount
    by_cases hS : edge.source = v
    · by_cases hT : edge.target = v
      · simp only [splitCoupledPivot, hS, hT, ↓reduceIte]
        exact ⟨hi, hr, htotal.trans (Nat.le_succ _), congrArg (· + 1) hcount⟩
      · simp only [splitCoupledPivot, hS, hT, ↓reduceIte, List.forall_mem_cons, List.length_cons]
        exact ⟨⟨hE, hi⟩, hr, by change (r.1.1.length + 1) + r.1.2.length ≤ rest.length + 1; omega,
          congrArg (· + 1) hcount⟩
    · by_cases hT : edge.target = v
      · simp only [splitCoupledPivot, hS, hT, ↓reduceIte, List.forall_mem_cons, List.length_cons]
        exact ⟨⟨hE, hi⟩, hr, by change (r.1.1.length + 1) + r.1.2.length ≤ rest.length + 1; omega,
          congrArg (· + 1) hcount⟩
      · simp only [splitCoupledPivot, hS, hT, ↓reduceIte, List.forall_mem_cons, List.length_cons]
        exact ⟨hi, ⟨hE, hr⟩, by change r.1.1.length + (r.1.2.length + 1) ≤ rest.length + 1; omega,
          congrArg (· + 1) hcount⟩

/-- Fetch one occurrence by counting the actual inspected cells. -/
def readCoupledOccurrence : List (CoupledEdge V w) → ℕ → Option (CoupledEdge V w) × ℕ
  | [], _ => (none, 0)
  | edge :: _, 0 => (some edge, 1)
  | _ :: edges, i + 1 =>
    let (result, visits) := readCoupledOccurrence edges i
    (result, visits + 1)

/-- Every successful read returns an occurrence of the input and uses at
most one visit per original cell. -/
theorem readCoupledOccurrence_spec (edges : List (CoupledEdge V w)) (i : ℕ) :
    ((readCoupledOccurrence edges i).2 ≤ edges.length) ∧
      (∀ e, (readCoupledOccurrence edges i).1 = some e → e ∈ edges) := by
  induction edges generalizing i with
  | nil => simp [readCoupledOccurrence]
  | cons edge rest ih =>
    cases i with
    | zero => simp [readCoupledOccurrence]
    | succ i =>
      have h := ih i
      refine ⟨Nat.succ_le_succ h.1, fun e he => List.mem_cons_of_mem _ (h.2 e he)⟩

/-- Emit the coupled sampled edges in front of the kept suffix, charging
one command read and both endpoint reads at each occurrence pair. -/
def emitCoupledEdges (incident retained : List (CoupledEdge V w)) :
    List (ℕ × ℕ) → List (CoupledEdge V w) × ℕ
  | [] => (retained, 0)
  | (i, j) :: rest =>
    let (a, x) := readCoupledOccurrence incident i
    let (b, y) := readCoupledOccurrence incident j
    let (out, reads) := emitCoupledEdges incident retained rest
    let next := if i = j then out else
      match a, b with
      | some u, some v => u.combine v :: out
      | _, _ => out
    (next, reads + x + y + 1)

/-- Agreement of the sampled indices gives an aligned successor graph. Its
weight invariant allows the same theorem to be used on an adjacent pivot. -/
theorem emitCoupledEdges_spec (incident retained : List (CoupledEdge V w)) (samples : List (ℕ × ℕ))
    (m s : ℕ) (hm : 0 < m) (hms : m ≤ s) (l : ℝ) (hl : 0 < l)
    (hi : ∀ e ∈ incident, e.close (2 * s) l) (hr : ∀ e ∈ retained, e.close (2 * s) l) :
    let run := emitCoupledEdges incident retained samples
    (∀ e ∈ run.1, e.close s ((1 - 1 / (m : ℝ)) * l)) ∧
      run.1.length ≤ retained.length + samples.length ∧
        run.2 ≤ samples.length * (2 * incident.length + 1) := by
  induction samples with
  | nil =>
    refine ⟨?_, by simp [emitCoupledEdges], by simp [emitCoupledEdges]⟩
    intro e he
    obtain ⟨hm0, hlo, hhi⟩ := hr e he
    have hR : 0 ≤ (e.ideal : ℝ) := (Nat.cast_nonneg _).trans hhi
    have hf : 1 - 1 / (m : ℝ) ≤ 1 := sub_le_self _ (by positivity)
    refine ⟨by omega, ?_, hhi⟩
    exact ((mul_le_mul_of_nonneg_right (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hf hl.le) hR)).trans hlo
  | cons pair rest ih =>
    obtain ⟨hOut, hSize, hCost⟩ := ih
    rcases pair with ⟨i, j⟩
    have hiRead := readCoupledOccurrence_spec incident i
    have hjRead := readCoupledOccurrence_spec incident j
    dsimp only [emitCoupledEdges, List.length_cons]
    constructor
    · intro e he
      split at he
      · exact hOut e he
      · split at he
        · rename_i a b hA hB
          rcases List.mem_cons.mp he with rfl | hRest
          · exact CoupledEdge.combine_close _ _ m s hm hms l hl
              (hi _ (hiRead.2 _ hA)) (hi _ (hjRead.2 _ hB))
          · exact hOut e hRest
        all_goals exact hOut e he
    · constructor
      · split
        · omega
        · split <;> (try rw [List.length_cons]) <;> omega
      · rw [Nat.succ_mul]
        omega

/-- An executed elimination step reads the old graph to split its pivot,
then consumes the selected address pairs. -/
def eliminateCoupled [DecidableEq V] (v : V) (samples : List (ℕ × ℕ))
    (edges : List (CoupledEdge V w)) : List (CoupledEdge V w) × ℕ :=
  let ((incident, retained), visits) := splitCoupledPivot v edges
  let (next, reads) := emitCoupledEdges incident retained samples
  (next, visits + reads)

/-- The arithmetic and read bounds apply to the actual output of one step,
including the case where a newly created edge becomes incident next. -/
theorem eliminateCoupled_spec [DecidableEq V] (v : V) (samples : List (ℕ × ℕ))
    (edges : List (CoupledEdge V w)) (m s : ℕ) (hm : 0 < m) (hms : m ≤ s)
    (l : ℝ) (hl : 0 < l) (h : ∀ e ∈ edges, e.close (2 * s) l) :
    (∀ e ∈ (eliminateCoupled v samples edges).1, e.close s ((1 - 1 / (m : ℝ)) * l)) ∧
      (eliminateCoupled v samples edges).1.length ≤ edges.length + samples.length ∧
      (eliminateCoupled v samples edges).2 ≤
        edges.length + samples.length * (2 * edges.length + 1) := by
  obtain ⟨hi, hr, hsize, hreads⟩ := splitCoupledPivot_spec v edges (2 * s) l h
  let split := splitCoupledPivot v edges
  obtain ⟨hclose, hOut, hcost⟩ := emitCoupledEdges_spec split.1.1 split.1.2 samples m s hm hms l hl hi hr
  change split.1.1.length + split.1.2.length ≤ edges.length at hsize
  refine ⟨hclose, hOut.trans (Nat.add_le_add_right (by omega) _), ?_⟩
  change split.2 + (emitCoupledEdges split.1.1 split.1.2 samples).2 ≤ _
  rw [hreads]
  apply Nat.add_le_add_left
  exact hcost.trans (Nat.mul_le_mul_left _ (by omega))

/-- Execute a successive pivot schedule on a common sequence of sampled
occurrence pairs. Newly emitted rows are read by every later pivot. -/
def runCoupledElimination [DecidableEq V] :
    List (V × List (ℕ × ℕ)) → List (CoupledEdge V w) → List (CoupledEdge V w) × ℕ
  | [], edges => (edges, 0)
  | (v, samples) :: forecasts, edges =>
    let (next, reads) := eliminateCoupled v samples edges
    let (out, later) := runCoupledElimination forecasts next
    (out, reads + later + 1)

/-- The same-history conductances remain multiplicatively aligned across
interacting pivots. The a priori grid reserve depends on the tape length
and common precision, and the executed program never reads that length. -/
theorem runCoupledElimination_close [DecidableEq V] (commands : List (V × List (ℕ × ℕ)))
    (edges : List (CoupledEdge V w)) (m : ℕ) (hm : 1 < m)
    (l : ℝ) (hl : 0 < l) (h : ∀ e ∈ edges, e.close (2 ^ commands.length * m) l) :
    ∀ e ∈ (runCoupledElimination commands edges).1, e.close m ((1 - 1 / (m : ℝ)) ^ commands.length * l) := by
  let ρ : ℝ := 1 - 1 / (m : ℝ)
  have hmR : (1 : ℝ) < m := by exact_mod_cast hm
  have hρ : 0 < ρ := sub_pos.mpr ((div_lt_one (by positivity)).mpr hmR)
  induction commands generalizing edges l with
  | nil => simpa only [List.length_nil, pow_zero, one_mul, runCoupledElimination] using h
  | cons command rest ih =>
    rcases command with ⟨v, samples⟩
    let s := 2 ^ rest.length * m
    have hms : m ≤ s := by
      exact Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
    have hPrev : ∀ e ∈ edges, e.close (2 * s) l := by
      simpa only [List.length_cons, pow_succ', Nat.mul_assoc, s] using h
    have hNext := (eliminateCoupled_spec v samples edges m s (by omega) hms l hl hPrev).1
    have hFinal := ih (eliminateCoupled v samples edges).1 (ρ * l) (mul_pos hρ hl) hNext
    simpa only [runCoupledElimination, List.length_cons, pow_succ, mul_assoc, ρ] using hFinal

/-- Observe the exact rational and rounded graph energies along the same
occurrence history. The sum of edge-square terms transports the weight
certificate simultaneously to all potentials. -/
theorem runCoupledElimination_energy [DecidableEq V]
    (commands : List (V × List (ℕ × ℕ))) (edges : List (CoupledEdge V w))
    (m : ℕ) (hm : 1 < m) (h : ∀ e ∈ edges, e.close (2 ^ commands.length * m) 1) (x : V → ℝ) :
    let out := (runCoupledElimination commands edges).1
    let exactEnergy := (out.map fun e => (e.ideal : ℝ) * (x e.source - x e.target) ^ 2).sum
    let roundedEnergy := (out.map fun e => (e.rounded.toNat : ℝ) * (x e.source - x e.target) ^ 2).sum
    (1 - 1 / (m : ℝ)) ^ commands.length * exactEnergy ≤ roundedEnergy ∧ roundedEnergy ≤ exactEnergy := by
  have hClose := runCoupledElimination_close commands edges m hm 1 zero_lt_one h
  dsimp only
  generalize (runCoupledElimination commands edges).1 = out at hClose ⊢
  induction out with
  | nil => simp
  | cons edge rest ih =>
    have he := hClose edge (List.mem_cons_self ..)
    obtain ⟨hLo, hHi⟩ := ih (fun e he => hClose e (List.mem_cons_of_mem _ he))
    simp only [List.map_cons, List.sum_cons, mul_add]
    constructor
    · rw [← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right (by simpa only [mul_one] using he.2.1)
        (sq_nonneg _)) hLo
    · exact add_le_add (mul_le_mul_of_nonneg_right he.2.2 (sq_nonneg _)) hHi

/-- Bound the actual graph, sample, and schedule reads using capacities
fixed before the input graph is chosen. Each step can add at most its
number of requested samples to the residual table. -/
theorem runCoupledElimination_reads [DecidableEq V]
    (commands : List (V × List (ℕ × ℕ))) (edges : List (CoupledEdge V w))
    (m N B : ℕ) (hm : 1 < m) (l : ℝ) (hl : 0 < l)
    (h : ∀ e ∈ edges, e.close (2 ^ commands.length * m) l)
    (hReserve : edges.length + B * commands.length ≤ N)
    (hDraws : ∀ c ∈ commands, c.2.length ≤ B) :
    (runCoupledElimination commands edges).2 ≤ commands.length * (N + B * (2 * N + 1) + 1) := by
  let frame := N + B * (2 * N + 1) + 1
  let ρ := 1 - 1 / (m : ℝ)
  have hmR : (1 : ℝ) < m := by exact_mod_cast hm
  have hρ : 0 < ρ := sub_pos.mpr ((div_lt_one (by positivity)).mpr hmR)
  induction commands generalizing edges l with
  | nil => simp [runCoupledElimination]
  | cons cmd rest ih =>
    rcases cmd with ⟨v, samples⟩
    let s := 2 ^ rest.length * m
    have hmS : m ≤ s := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
    have hPrev : ∀ e ∈ edges, e.close (2 * s) l := by
      simpa only [List.length_cons, pow_succ', Nat.mul_assoc, s] using h
    let next := eliminateCoupled v samples edges
    obtain ⟨hNext, hSize, hCost⟩ := eliminateCoupled_spec v samples edges m s (by omega) hmS l hl hPrev
    change next.1.length ≤ edges.length + samples.length at hSize
    change next.2 ≤ edges.length + samples.length * (2 * edges.length + 1) at hCost
    have hSample : samples.length ≤ B := hDraws _ (List.mem_cons_self ..)
    rw [List.length_cons, Nat.mul_succ] at hReserve
    have hEdges : edges.length ≤ N := by omega
    have hNextReserve : next.1.length + B * rest.length ≤ N := by omega
    have hTail := ih next.1 (ρ * l) (mul_pos hρ hl) hNext hNextReserve
      (fun c hc => hDraws c (List.mem_cons_of_mem _ hc))
    change (runCoupledElimination rest next.1).2 ≤ rest.length * frame at hTail
    have hHere : next.2 + 1 ≤ frame := by
      unfold frame
      exact Nat.add_le_add_right (hCost.trans (Nat.add_le_add hEdges (Nat.mul_le_mul hSample (by omega)))) _
    change next.2 + (runCoupledElimination rest next.1).2 + 1 ≤ (rest.length + 1) * frame
    rw [Nat.succ_mul]
    omega

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
