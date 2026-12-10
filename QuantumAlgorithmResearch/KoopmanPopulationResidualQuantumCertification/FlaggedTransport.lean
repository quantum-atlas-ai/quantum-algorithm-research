module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.PrefixControl

/-!

The clock and selector conjunction is computed once for an entire
compute/swap/uncompute word. The controlled exchanges are Toffolis,
and the same flags are uncomputed after the two controlled queries.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.FlaggedTransport

open PrefixControl

/-- The additional basis gates are Toffoli. Controlled query letters
    carry the supplied reversible XOR interfaces. -/
inductive Gate (w : ℕ)
  | flag (gate : PrefixControl.Gate)
  | query (inverse : Bool) (flag : ℕ)
  | toffoli (rightTarget : Bool) (flag : ℕ) (wire : Fin w)

abbrev State (w : ℕ) := WireValues × XorNative.Pair w

def applyGate {w : ℕ} (oracle : Equiv.Perm (DeviceXor.Register w)) (input : WireValues)
    (f : State w) : Gate w → State w
  | .flag g => (PrefixControl.applyGate input f.1 g,f.2)
  | .query inverse flag =>
    if f.1 flag then
      (f.1, DeviceXor.applyGate oracle f.2 (if inverse then .xorInverse else .xorForward))
    else f
  | .toffoli true flag i =>
    (f.1, f.2.1, Function.update f.2.2 i (f.2.2 i ^^ (f.1 flag && f.2.1 i)))
  | .toffoli false flag i =>
    (f.1, Function.update f.2.1 i (f.2.1 i ^^ (f.1 flag && f.2.2 i)), f.2.2)

def execute {w : ℕ} (oracle : Equiv.Perm (DeviceXor.Register w)) (input : WireValues)
    (word : List (Gate w)) (f : State w) : State w :=
  word.foldl (applyGate oracle input) f

def enabledGate {w : ℕ} (flag : ℕ) : XorNative.Gate w → Gate w
  | .queryForward => .query false flag
  | .queryInverse => .query true flag
  | .leftToRight i => .toffoli true flag i
  | .rightToLeft i => .toffoli false flag i

/-- Gate emission uses the flag index returned by the prefix encoder. -/
def compile (w : ℕ) (cs : List Condition) (raw : List DeviceXor.Gate) : List (Gate w) :=
  let ctl := prepare cs
  let flags : List (Gate w) := ctl.1.map .flag
  flags ++ (XorNative.compile w raw).map (enabledGate ctl.2) ++ flags.reverse

private theorem flag_word {w : ℕ} (p : Equiv.Perm (DeviceXor.Register w)) (input f : WireValues)
    (l : List PrefixControl.Gate) (r : XorNative.Pair w) :
    execute p input (l.map .flag) (f,r) = (PrefixControl.execute input l f,r) := by
  induction l generalizing f with
  | nil => rfl
  | cons g l ih => exact ih (PrefixControl.applyGate input f g)

private theorem enabled_step {w : ℕ} (p : Equiv.Perm (DeviceXor.Register w)) (input f : WireValues)
    (flag : ℕ) (g : XorNative.Gate w) (r : XorNative.Pair w) :
    applyGate p input (f,r) (enabledGate flag g) =
      (f, if f flag then XorNative.applyGate p r g else r) := by
  cases g <;> cases h : f flag <;>
    simp [applyGate, enabledGate, XorNative.applyGate, h]

private theorem enabled_word {w : ℕ} (p : Equiv.Perm (DeviceXor.Register w)) (input f : WireValues)
    (flag : ℕ) (raw : List (XorNative.Gate w)) (r : XorNative.Pair w) :
    execute p input (raw.map (enabledGate flag)) (f,r) =
      (f, if f flag then XorNative.execute p raw r else r) := by
  induction raw generalizing r with
  | nil => by_cases h : f flag = true <;> simp [execute, XorNative.execute, h]
  | cons g raw ih =>
    change execute p input (raw.map (enabledGate flag)) (applyGate p input (f,r) (enabledGate flag g)) = _
    rw [enabled_step, ih]
    by_cases h : f flag = true <;> simp [h, XorNative.execute]

/-- The actual fixed-control word agrees with the requested conditional
    transport and restores the full clean flag bank. -/
theorem compile_execute {w : ℕ} (p : Equiv.Perm (DeviceXor.Register w)) (input : WireValues)
    (cs : List Condition) (raw : List DeviceXor.Gate) (r : XorNative.Pair w) :
    execute p input (compile w cs raw) (fun _ => false,r) =
      (fun _ => false, if cs.all (Condition.holds input) then DeviceXor.execute p raw r else r) := by
  let t := prepare cs
  let f : WireValues := fun _ => false
  change execute p input ((t.1.map .flag ++ (XorNative.compile w raw).map (enabledGate t.2)) ++
    (t.1.map .flag).reverse) (f,r) = _
  simp only [execute, List.foldl_append]
  change execute p input (t.1.map Gate.flag).reverse
    (execute p input ((XorNative.compile w raw).map (enabledGate t.2))
      (execute p input (t.1.map .flag) (f,r))) = _
  rw [flag_word, enabled_word, ← List.map_reverse, flag_word, execute_reverse,
    XorNative.compile_execute]
  have hp : PrefixControl.execute input t.1 f t.2 = cs.all (Condition.holds input) :=
    prepared_flag input cs
  rw [hp]

/-- Query letters are extracted directly from the compiled word. -/
def queryDirection {w : ℕ} : Gate w → Option DeviceXor.Gate
  | .query false _ => some .xorForward
  | .query true _ => some .xorInverse
  | _ => none

private theorem map_flags_query {w : ℕ} (l : List PrefixControl.Gate) :
    ((l.map (Gate.flag (w := w))).filterMap queryDirection) = [] := by
  simp [queryDirection]

/-- Adding control flags neither adds nor reorders the paid queries. -/
theorem compile_queries (w : ℕ) (cs : List Condition) (raw : List DeviceXor.Gate) :
    (compile w cs raw).filterMap queryDirection = raw.filter (fun g => g != .swapWords) := by
  have h (l : List (XorNative.Gate w)) (j : ℕ) :
      (l.map (enabledGate j)).filterMap queryDirection = l.filterMap XorNative.queryDirection := by
    induction l with
    | nil => rfl
    | cons g l ih =>
      cases g <;> simp only [List.map_cons, List.filterMap_cons, enabledGate, queryDirection,
        XorNative.queryDirection, ih]
  unfold compile
  rw [List.filterMap_append, List.filterMap_append, ← List.map_reverse, map_flags_query,
    map_flags_query, h, XorNative.compile_queries]
  simp

private theorem nativeWord_length (w : ℕ) (raw : List DeviceXor.Gate) :
    (XorNative.compile w raw).length =
      raw.count .xorForward + raw.count .xorInverse + 3*w*raw.count .swapWords := by
  have h (l : List (Fin w)) : (l.flatMap XorNative.bitSwap).length = 3*l.length := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [XorNative.bitSwap, ih]; omega
  induction raw with
  | nil => simp [XorNative.compile]
  | cons g raw ih =>
    simp only [XorNative.compile, List.flatMap_cons, List.length_append] at *
    rw [ih]
    cases g <;> simp [XorNative.lower, h, Nat.mul_add] <;> omega

/-- Charge both flag ladders, each controlled query, and three
    Toffolis per bit of every exchange. -/
theorem compile_length (w : ℕ) (cs : List Condition) (raw : List DeviceXor.Gate) :
    (compile w cs raw).length =
      2*(cs.length+1) + raw.count .xorForward + raw.count .xorInverse + 3*w*raw.count .swapWords := by
  simp only [compile, List.length_append, List.length_reverse, List.length_map,
    (prepare_ledger cs).1, nativeWord_length]
  omega

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.FlaggedTransport
