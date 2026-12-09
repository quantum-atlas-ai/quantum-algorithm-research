import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeGrayFrame

/-! Big-endian bit flip and the literal integer XOR performed by the addressed
compiler. This is an address identity, not a proof of the numerical producer. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open scoped Classical BigOperators

private theorem nativeCode_testBit {n : ℕ} (x : Fin n → Fin 2) (i : Fin n) :
    (nativeBigEndianEquiv n x).val.testBit i.val = decide ((x i.rev).val=1) := by
  have hi : n-1-i.rev.val=i.val := by
    have hr : i.rev.val=n-1-i.val := by simp [Fin.val_rev]; omega
    rw [hr]
    omega
  have h := nativeBigEndianEquiv_symm_val (nativeBigEndianEquiv n x) i.rev
  rw [hi] at h
  simp only [Equiv.symm_apply_apply] at h
  rw [Nat.testBit_eq_decide_div_mod_eq]
  exact congrArg (fun z : ℕ => decide (z=1)) h.symm

def nativeFlipBit (b : Fin 2) : Fin 2 := if b=0 then 1 else 0

theorem nativeBigEndian_flip_xor {n : ℕ} (x : Fin n → Fin 2) (w : Fin n) :
    (nativeBigEndianEquiv n (Function.update x w (nativeFlipBit (x w)))).val =
      (nativeBigEndianEquiv n x).val ^^^ (1 <<< (n-1-w.val)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases hj : j<n
  · let i : Fin n := ⟨j,hj⟩
    change (nativeBigEndianEquiv n (Function.update x w (nativeFlipBit (x w)))).val.testBit i.val =
      ((nativeBigEndianEquiv n x).val.testBit i.val ^^ decide (n-1-w.val=i.val))
    rw [nativeCode_testBit,nativeCode_testBit]
    by_cases hw : i.rev=w
    · have he : n-1-w.val=i.val := by
        rw [← hw]
        have hh : i.rev.val=n-1-i.val := by simp [Fin.val_rev]; omega
        rw [hh]; omega
      rw [hw]
      simp only [Function.update_self,he,decide_true,Bool.xor_true]
      generalize hb : x w = b
      fin_cases b <;> simp [nativeFlipBit] at *
    · have he : n-1-w.val≠i.val := by
        intro he
        apply hw
        apply Fin.ext
        simp only [Fin.val_rev]
        omega
      simp [Function.update_of_ne hw,he]
  · have hw : n-1-w.val<j := by have := w.isLt; omega
    have h1 : (nativeBigEndianEquiv n (Function.update x w (nativeFlipBit (x w)))).val < 2^j := by
      exact lt_of_lt_of_le (nativeBigEndianEquiv n _).isLt (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : (nativeBigEndianEquiv n x).val < 2^j := by
      exact lt_of_lt_of_le (nativeBigEndianEquiv n x).isLt (Nat.pow_le_pow_right (by omega) (by omega))
    simp [Nat.testBit_lt_two_pow h1,Nat.testBit_lt_two_pow h2, Nat.ne_of_lt hw]

/-- The integer addresses emitted by Python's prefix loop, in its actual
chronological order. Every visited address is retained. -/
def nativeXorAddressTargets {n : ℕ} (p : ℕ) : List (Fin n) → List ℕ
  | [] => []
  | w::ws =>
    let q := p ^^^ (1 <<< (n-1-w.val))
    q::nativeXorAddressTargets q ws

/-- Under the same distinct differing-wire condition used by the real Gray
prefix, every bit update encodes to the next literal XOR address. -/
theorem nativeGrayTargets_literalXor {n : ℕ} (x y : Fin n → Fin 2) (ws : List (Fin n))
    (hws : ws.Nodup) (hdiff : ∀ w ∈ ws, x w ≠ y w) :
    (nativeGrayTargets x y ws).map Fin.val =
      nativeXorAddressTargets (nativeBigEndianEquiv n x).val ws := by
  induction ws generalizing x with
  | nil => rfl
  | cons w ws ih =>
    have hnd := List.nodup_cons.mp hws
    have hbit : y w=nativeFlipBit (x w) := by
      have hne := hdiff w (List.mem_cons_self)
      generalize hx : x w = a at *
      generalize hy : y w = b at *
      fin_cases a <;> fin_cases b <;> simp_all [nativeFlipBit]
    have hrest : ∀ u ∈ ws, (Function.update x w (y w)) u ≠ y u := by
      intro u hu
      have huw : u ≠ w := fun he => hnd.1 (he ▸ hu)
      simpa only [Function.update_of_ne huw] using! hdiff u (List.mem_cons_of_mem w hu)
    simp only [nativeGrayTargets,List.map_cons,nativeXorAddressTargets]
    rw [hbit,nativeBigEndian_flip_xor]
    congr 1
    have hh := ih (Function.update x w (nativeFlipBit (x w))) hnd.2
      (by simpa only [hbit] using! hrest)
    rw [nativeBigEndian_flip_xor] at hh
    exact hh

/-- The actual all-but-last differing-wire prefix satisfies those conditions. -/
theorem nativeGrayPrefix_literalXor {n : ℕ} (x y : Fin n → Fin 2) :
    (nativeGrayTargets x y (nativeGrayPrefix x y)).map Fin.val =
      nativeXorAddressTargets (nativeBigEndianEquiv n x).val (nativeGrayPrefix x y) := by
  apply nativeGrayTargets_literalXor
  · exact List.Nodup.sublist (List.dropLast_sublist _) (nativeDifferentWires_nodup x y)
  · intro w hw
    exact (nativeDifferentWires_mem x y w).mp (List.mem_of_mem_dropLast hw)

#print axioms nativeXorAddressTargets
#print axioms nativeGrayTargets_literalXor
#print axioms nativeGrayPrefix_literalXor

#print axioms nativeFlipBit
#print axioms nativeBigEndian_flip_xor
end TrotterLongRangeResearch
