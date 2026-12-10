module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.IntegerCycleSolver
public import Init.Data.Vector.Lemmas

/-!

# Addressed execution of the dense integer cycle step
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open scoped BigOperators

@[expose] public section

/-- The data accesses and arithmetic primitives of a literal integer cycle step.
An integer arithmetic primitive may require multiple machine words. -/
inductive CyclePrimitive (n : ℕ)
  | readResistance (i : Fin n)
  | readFlow (i : Fin n)
  | readDirection (i : Fin n)
  | multiply | add | negate | divide
  | writeFlow (i : Fin n)

/-- Read and accumulate both dot products in one sweep over the supplied edge
addresses. The trace includes the three reads and six arithmetic primitives. -/
def accumulateCycle {n : ℕ} (r : Fin n → ℕ) (flow direction : Fin n → ℤ) :
    List (Fin n) → (ℤ × ℤ) × List (CyclePrimitive n)
  | [] => ((0, 0), [])
  | i :: is =>
    let ri : ℤ := r i
    let fi := flow i
    let ci := direction i
    let (acc, trace) := accumulateCycle r flow direction is
    ((ri * fi * ci + acc.1, ri * (ci * ci) + acc.2),
      [.readResistance i, .readFlow i, .readDirection i,
        .multiply, .multiply, .add, .multiply, .multiply, .add] ++ trace)

theorem accumulateCycle_spec {n : ℕ} (r : Fin n → ℕ) (flow direction : Fin n → ℤ)
    (addresses : List (Fin n)) :
    (accumulateCycle r flow direction addresses).1 =
      ((addresses.map fun i => (r i : ℤ) * flow i * direction i).sum,
       (addresses.map fun i => (r i : ℤ) * direction i ^ 2).sum) ∧
      (accumulateCycle r flow direction addresses).2.length = 9 * addresses.length := by
  induction addresses with
  | nil => simp [accumulateCycle]
  | cons i is ih =>
    simp only [accumulateCycle, ih.1, List.map_cons, List.sum_cons, pow_two, true_and,
      List.length_append, List.length_cons, List.length_nil, ih.2]
    omega

/-- One actual dense update reads the cycle data, calculates the signed correction,
and writes fresh indexed flow words. -/
def executeCycle {n : ℕ} (r : Fin n → ℕ) (flow direction : Fin n → ℤ) :
    Vector ℤ n × List (CyclePrimitive n) :=
  let (acc, trace) := accumulateCycle r flow direction (List.finRange n)
  let correction := -acc.1 / acc.2
  (Vector.ofFn (fun i => flow i + correction * direction i),
    trace ++ [.negate, .divide] ++ ((List.finRange n).flatMap fun i =>
      [.readFlow i, .readDirection i, .multiply, .add, .writeFlow i]))

/-- The actual vector returned by the addressed program equals the energy-certified
integer update, and its complete primitive trace has the displayed length. -/
theorem executeCycle_spec {n : ℕ} (r : Fin n → ℕ) (flow direction : Fin n → ℤ) :
    (∀ i : Fin n, (executeCycle r flow direction).1[i] = stepIntegerCycle r flow direction i) ∧
      (executeCycle r flow direction).2.length = 14 * n + 2 := by
  obtain ⟨hAcc, hTrace⟩ := accumulateCycle_spec r flow direction (List.finRange n)
  constructor
  · intro i
    change (executeCycle r flow direction).1[i.val] = _
    simp only [executeCycle, hAcc, Vector.getElem_ofFn, stepIntegerCycle, integerCycleNumerator,
      Nat.cast_one, mul_one]
    rfl
  · simp only [executeCycle, List.length_append, hTrace, List.length_finRange, List.length_cons,
      List.length_nil]
    have h (xs : List (Fin n)) :
        (xs.flatMap fun i : Fin n => ([.readFlow i, .readDirection i, .multiply, .add, .writeFlow i] :
          List (CyclePrimitive n))).length = 5 * xs.length := by
      induction xs with
      | nil => rfl
      | cons i is ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
        omega
    rw [h, List.length_finRange]
    omega

/-- Cycle-table execution over a sequence of already resolved tickets. Each loop
iteration reads a cycle choice and runs its addressed flow kernel. -/
def executeResolvedCycles {n m : ℕ} (r : Fin n → ℕ) (cycles : Fin m → Fin n → ℤ)
    (initial : Vector ℤ n) : List (Fin m) → Vector ℤ n × List (CyclePrimitive n)
  | [] => (initial, [])
  | cycle :: remaining =>
    let (next, here) := executeCycle r (fun i => initial[i]) (cycles cycle)
    let (output, there) := executeResolvedCycles r cycles next remaining
    (output, here ++ there)

/-- Costs are taken from the actual trace of the solver kernel, even when the
selected cycles depend on the input or have repeated occurrences. -/
theorem executeResolvedCycles_spec {n m : ℕ} (r : Fin n → ℕ) (cycles : Fin m → Fin n → ℤ)
    (initial : Vector ℤ n) (tickets : List (Fin m)) :
    (∀ i : Fin n, (executeResolvedCycles r cycles initial tickets).1[i] =
      (tickets.foldl (fun f j => stepIntegerCycle r f (cycles j)) (fun i => initial[i])) i) ∧
      (executeResolvedCycles r cycles initial tickets).2.length = (14 * n + 2) * tickets.length := by
  induction tickets generalizing initial with
  | nil => simp [executeResolvedCycles]
  | cons j js ih =>
    let next := (executeCycle r (fun i => initial[i]) (cycles j)).1
    have hStep := executeCycle_spec r (fun i => initial[i]) (cycles j)
    have hFlow : (fun i : Fin n => next[i]) = stepIntegerCycle r (fun i => initial[i]) (cycles j) :=
      funext hStep.1
    constructor
    · intro i
      change (executeResolvedCycles r cycles next js).1[i] = _
      rw [(ih next).1 i, hFlow]
      rfl
    · let here := (executeCycle r (fun i => initial[i]) (cycles j)).2
      change (here ++ (executeResolvedCycles r cycles next js).2).length = _
      have hh : here.length = 14 * n + 2 := hStep.2
      rw [List.length_append, hh, (ih next).2, List.length_cons, Nat.mul_succ]
      omega

/-- Resolve an in-range ticket of the executed integer solver to its distinct cycle
occurrence. The impossible branch follows from the actual decoder's range theorem. -/
def IntegerCycles.resolveTicket {n m : ℕ} {V : Type} (G : IntegerCycles (Fin n) V m)
    (ticket : Fin G.scores.sum) : Fin m :=
  match h : locateTicket G.scores ticket.val with
  | some i => i.cast List.length_ofFn
  | none => False.elim (by
      obtain ⟨i, hi⟩ := locateTicket_exists G.scores ticket.val ticket.isLt
      rw [h] at hi
      contradiction)

theorem IntegerCycles.iterate_resolved {n m : ℕ} {V : Type} (G : IntegerCycles (Fin n) V m)
    (initial : Fin n → ℤ) (ticket : Fin G.scores.sum) :
    G.iterate initial ticket = stepIntegerCycle G.resistance initial (G.cycle (G.resolveTicket ticket)) := by
  obtain ⟨i, hi⟩ := locateTicket_exists G.scores ticket.val ticket.isLt
  rw [IntegerCycles.iterate, hi, Option.elim_some]
  unfold IntegerCycles.resolveTicket
  split
  · rename_i j hj
    have h := Option.some.inj (hi.symm.trans hj)
    subst j
    rfl
  · contradiction

/-- The dense addressed execution of the same ticket tape used by the correctness
theorem. The trace describes the cycle arithmetic and flow-table accesses. -/
def executeSolverKernel {n m d : ℕ} {V : Type} (G : IntegerCycles (Fin n) V m)
    (initial : Vector ℤ n) (seed : Fin d → Fin G.scores.sum) : Vector ℤ n × List (CyclePrimitive n) :=
  executeResolvedCycles G.resistance G.cycle initial (List.ofFn fun j => G.resolveTicket (seed j))

/-- The actual integer solver has a witness execution with exactly the stated
primitive count for its cycle kernel. This holds on every input table and seed. -/
theorem executeSolverKernel_spec {n m d : ℕ} {V : Type} (G : IntegerCycles (Fin n) V m)
    (initial : Vector ℤ n) (seed : Fin d → Fin G.scores.sum) :
    (∀ i : Fin n, (executeSolverKernel G initial seed).1[i] = (G.solve (fun j => initial[j]) seed) i) ∧
      (executeSolverKernel G initial seed).2.length = (14 * n + 2) * d := by
  obtain ⟨hf, hc⟩ := executeResolvedCycles_spec G.resistance G.cycle initial
    (List.ofFn fun j => G.resolveTicket (seed j))
  constructor
  · intro i
    have hUpdate : (fun f ticket =>
        stepIntegerCycle G.resistance f (G.cycle (G.resolveTicket ticket))) = G.iterate :=
      funext fun f => funext fun ticket => (G.iterate_resolved f ticket).symm
    rw [executeSolverKernel, hf i, ← Function.comp_def, ← List.map_ofFn,
      List.foldl_map, IntegerCycles.solve, hUpdate]
  · simpa only [executeSolverKernel, List.length_ofFn] using hc

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
