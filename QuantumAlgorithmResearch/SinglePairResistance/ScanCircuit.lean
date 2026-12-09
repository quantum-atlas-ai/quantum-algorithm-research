module

public import QuantumAlgorithmResearch.SinglePairResistance.PromisedResistance

/-!

A reversible implementation of the full scan in the ordinary physical XOR model.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped Classical BigOperators

noncomputable section

namespace QuantumAlgorithmResearch.SinglePairResistance.ScanCircuit

variable {A : Type*} [Fintype A] {w N : ℕ} [Fintype (BitVec w)]

/-- The word oracle with all words read literally from the supplied table. -/
def oracle (word : A → BitVec w) : Query.WordOracle 0 A (BitVec w × (A → BitVec w)) where
  owner _ := none
  perm a _ := Direct.xorPerm (word a)

/-- A computational basis state at one address and workspace value. -/
def basis {B : Type*} (p : A × B) : Query.State A B :=
  fun a b => if (a,b) = p then 1 else 0

/-- A basis state is normalized. -/
theorem overlap_basis {B : Type*} [Fintype B] (p : A × B) :
    Query.overlap (basis p) (basis p) = 1 := by
  obtain ⟨a,b⟩ := p
  simp [Query.overlap, basis, Prod.mk.injEq, ite_and]

/-- Basis-state readout is deterministic. -/
theorem probability_basis {B : Type*} [Fintype B] (p : A × B) (outcome : A → B → ℝ)
    (E : ℝ → Prop) :
    Query.probability outcome E (basis p) = if E (outcome p.1 p.2) then 1 else 0 := by
  obtain ⟨a,b⟩ := p
  have eq (u : A) (v : B) :
      (if E (outcome u v) then basis (a,b) u v ^ 2 else 0) =
        if u = a then if v = b then if E (outcome a b) then 1 else 0 else 0 else 0 := by
    by_cases hu : u = a <;> by_cases hv : v = b <;> simp [basis, hu, hv]
  simp [Query.probability, eq]

omit [Fintype A] [Fintype (BitVec w)] in
/-- Store one word by swapping the response register with the addressed memory cell. -/
def save (a : A) : Equiv.Perm (BitVec w × (A → BitVec w)) where
  toFun b := (b.2 a, Function.update b.2 a b.1)
  invFun b := (b.2 a, Function.update b.2 a b.1)
  left_inv b := by
    apply Prod.ext
    · simp
    · funext j
      by_cases h : j = a <;> simp [Function.update, h]
  right_inv b := by
    apply Prod.ext
    · simp
    · funext j
      by_cases h : j = a <;> simp [Function.update, h]

/-- For a uniform public enumeration, this is the address of the next call. -/
def address (e : Fin N ≃ A) (start : A) (n : ℕ) : A :=
  if h : n < N then e ⟨n,h⟩ else start

/-- The full reversible step is a memory swap followed by a public address permutation. -/
def step (e : Fin N ≃ A) (start : A) (i : Fin N) :
    Equiv.Perm (A × (BitVec w × (A → BitVec w))) :=
  Equiv.prodCongr (Equiv.swap (e i) (address e start (i.val + 1))) (save (e i))

/-- Permuting basis coordinates preserves overlap. -/
theorem overlap_perm {B : Type*} [Fintype B] (e : Equiv.Perm (A × B))
    (ψ φ : Query.State A B) :
    Query.overlap (fun a b => ψ (e (a,b)).1 (e (a,b)).2)
        (fun a b => φ (e (a,b)).1 (e (a,b)).2) = Query.overlap ψ φ := by
  unfold Query.overlap
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Equiv.sum_comp e fun p => ψ p.1 p.2 * φ p.1 p.2

variable [Fintype (A → BitVec w)]

/-- The same circuit reads any table of encoded words, one word per public address. -/
def program (e : Fin N ≃ A) (start : A) (decode : (A → BitVec w) → ℝ) :
    Query.Program A (BitVec w × (A → BitVec w)) N where
  initial := basis (address e start 0, 0, fun _ => 0)
  normalized := overlap_basis _
  between i ψ a b :=
    let p := (step e start i).symm (a,b)
    ψ p.1 p.2
  preserves i ψ φ := overlap_perm (step e start i).symm ψ φ
  outcome _ b := decode b.2

/-- The portion of the public table scanned so far. -/
def scanned (e : Fin N ≃ A) (word : A → BitVec w) (n : ℕ) (a : A) : BitVec w :=
  if (e.symm a).val < n then word a else 0

/-- Before each call the response register is clean and the memory contains exactly the
previous replies. -/
theorem run (e : Fin N ≃ A) (start : A) (decode : (A → BitVec w) → ℝ)
    (word : A → BitVec w) (n : ℕ) (hn : n ≤ N) :
    (program e start decode).run (oracle word) (fun i => Fin.elim0 i) n =
      basis (address e start n, 0, scanned e word n) := by
  induction n with
  | zero =>
    have h : scanned e word 0 = fun _ => 0 := by funext a; simp [scanned]
    simp [Query.Program.run, program, h]
  | succ n ih =>
    have h : n < N := hn
    let i : Fin N := ⟨n,h⟩
    have curr : address e start n = e i := by simp [address, h, i]
    have empty : scanned e word n (e i) = 0 := by simp [scanned, i]
    have upd : Function.update (scanned e word n) (e i) (word (e i)) = scanned e word (n + 1) := by
      funext a
      by_cases ha : a = e i
      · subst a
        simp [scanned, i]
      · have hn' : (e.symm a).val ≠ n := by
          intro hv
          apply ha
          exact (e.apply_symm_apply a).symm.trans (congrArg e (Fin.ext hv))
        have iff : (e.symm a).val < n + 1 ↔ (e.symm a).val < n := by omega
        simp [Function.update_of_ne ha, scanned, iff]
    have step_eq : step e start i (e i, word (e i), scanned e word n) =
        (address e start (n + 1), 0, scanned e word (n + 1)) := by
      simp [step, save, i, empty, upd]
    simp only [Query.Program.run, h, ↓reduceDIte, ih h.le, curr]
    funext a b
    let p := (step e start i).symm (a,b)
    simp only [program, Query.WordOracle.act, oracle, Direct.xorPerm, basis,
      Equiv.symm_mk, Equiv.coe_fn_mk]
    have hp : (step e start ⟨n,h⟩).symm (a,b) = p := rfl
    rw [hp]
    have eq : (p.1, (p.2.1 ^^^ word p.1, p.2.2)) = (e i, 0, scanned e word n) ↔
        p = (e i, word (e i), scanned e word n) := by
      obtain ⟨u,r,m⟩ := p
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, hr, hm⟩
        exact ⟨rfl, by
          have hh := congrArg (fun x => x ^^^ word (e i)) hr
          simpa [BitVec.xor_assoc] using hh, hm⟩
      · rintro ⟨rfl,rfl,rfl⟩
        simp
    have iff : p = (e i, word (e i), scanned e word n) ↔
        (a,b) = (address e start (n + 1), 0, scanned e word (n + 1)) := by
      rw [← Equiv.apply_eq_iff_eq (step e start i), step_eq]
      exact iff_of_eq (congrArg (fun v => v = _) ((step e start i).apply_symm_apply (a,b)))
    simp only [eq, iff]
    split <;> simp_all

/-- The reversible scan uses exactly N physical calls and returns the decoded full table. -/
theorem probability_run (e : Fin N ≃ A) (start : A) (decode : (A → BitVec w) → ℝ)
    (word : A → BitVec w) (E : ℝ → Prop) :
    Query.probability (program e start decode).outcome E
        ((program e start decode).run (oracle word) (fun i => Fin.elim0 i) N) =
      if E (decode word) then 1 else 0 := by
  rw [run e start decode word N le_rfl, probability_basis]
  have h : scanned e word N = word := by funext a; simp [scanned, (e.symm a).isLt]
  simp [program, h]

end QuantumAlgorithmResearch.SinglePairResistance.ScanCircuit
