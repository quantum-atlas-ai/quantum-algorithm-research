import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicCompilerIsometry
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! Strict full-physical, source-derived ideal row and isometry consumers. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.CouplingCPDyadicCompilerIdeal
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open Matrix
open scoped Classical

example {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (hP : ∀ a x, 0 ≤ P a x) (hπ : ∀ x, 0 < π x)
    (hstationary : ∀ a, ∑ x, P a x * π x = π a) (precision : ℕ) (a : Fin n) :
    ApplyGate (denseCompilerIdeal P π precision)
      (Qatlib.Foundations.PureStateMath.Ket (compilerRegister (rowAddressBits n) (rowSelectorBits n precision) a.val 0)) =
      ∑ x : Fin n, (Real.sqrt (π x * P a x / π a : ℚ) : ℂ) •
        Qatlib.Foundations.PureStateMath.Ket (compilerRegister (rowAddressBits n) (rowSelectorBits n precision) a.val x.val) :=
  denseCompilerIdeal_reverseRow P π hP hπ hstationary precision a

example {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (hP : ∀ a x, 0 ≤ P a x) (hπ : ∀ x, 0 < π x)
    (hstationary : ∀ a, ∑ x, P a x * π x = π a) (precision : ℕ) :
    denseCompilerIdeal P π precision * denseCompilerInput n precision =
      denseReverseRowMatrix P π precision ∧
    (denseCompilerInput n precision)ᴴ * denseCompilerInput n precision = 1 ∧
    (denseReverseRowMatrix P π precision)ᴴ * denseReverseRowMatrix P π precision = 1 :=
  ⟨denseCompilerIdeal_mul_input P π hP hπ hstationary precision,
    denseCompilerInput_isometry n precision,
    denseReverseRowMatrix_isometry P π hP hπ hstationary precision⟩

-- No probability normalization is needed to prove that padded old rows
-- are untouched by the complete product, even with nonzero output data.
example {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (precision old v : ℕ) (ho : old < 2^rowAddressBits n) (hv : v < 2^rowAddressBits n)
    (hpad : n ≤ old) :
    ApplyGate (denseCompilerIdeal P π precision)
      (Qatlib.Foundations.PureStateMath.Ket (compilerRegister (rowAddressBits n) (rowSelectorBits n precision) old v)) =
      Qatlib.Foundations.PureStateMath.Ket (compilerRegister (rowAddressBits n) (rowSelectorBits n precision) old v) :=
  denseCompilerIdeal_padding P π precision old v ho hv hpad

-- Full physical vector action for a complete real prefix level. The input
-- is computed slice mass, not a supplied preparation certificate.
example (row : List ℚ) (hn : ∀ z ∈ row, 0 ≤ z)
    (s q a bit : ℕ) (hb : bit < s) (ha : a < 2^s) :
    ApplyGate (rowScheduleIdeal (compilerControl s q) (compilerWork s q)
      (compilerLevelRequests row s q a bit (List.range (2^(s-(bit+1))))))
      (∑ pref ∈ Finset.range (2^(s-(bit+1))),
        (Real.sqrt (prefixMass row (bit+1) pref : ℝ) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q a (pref <<< (bit+1)))) =
      ∑ x ∈ Finset.range (2^(s-bit)),
        (Real.sqrt (prefixMass row bit x : ℝ) : ℂ) • Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q a (x <<< bit)) :=
  compilerLevel_frontier row hn s q a bit hb ha

example (row : List ℚ) (hn : ∀ z ∈ row, 0 ≤ z) (s q a bit pref : ℕ)
    (hb : bit < s) (ha : a < 2^s) (hp : pref < 2^(s-(bit+1))) :
    ApplyGate (compilerPrefixIdeal row s q a bit pref)
      ((Real.sqrt (prefixMass row (bit+1) pref : ℝ) : ℂ) •
        Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q a (pref <<< (bit+1)))) =
      (Real.sqrt (prefixMass row bit (2*pref) : ℝ) : ℂ) •
        Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q a (Nat.bit false pref <<< bit)) +
      (Real.sqrt (prefixMass row bit (2*pref+1) : ℝ) : ℂ) •
        Qatlib.Foundations.PureStateMath.Ket (compilerRegister s q a (Nat.bit true pref <<< bit)) :=
  compilerPrefixIdeal_mass row hn s q a bit pref hb ha hp

example (s q bit a pref old v : ℕ) (ha : a < 2^s) (ho : old < 2^s)
    (hv : v < 2^s) (hp : pref < 2^(s-(bit+1))) :
    patternMatches (compilerOld s q ++ compilerHigh s q bit) (rowPrefixPattern a pref s)
      (compilerRegister s q old v) = decide (old = a ∧ v >>> (bit+1) = pref) :=
  compilerPattern_matches s q bit a pref old v ha ho hv hp

example {n : ℕ} (P : Fin n → Fin n → ℚ) (π : Fin n → ℚ)
    (a : Fin n) (bit pref : ℕ) (p : ℚ) (hm : (a,bit,pref,p) ∈ reversePrefixSchedule P π) :
    bit < rowAddressBits n ∧ pref < 2^(rowAddressBits n-(bit+1)) :=
  ⟨reversePrefixSchedule_bit_lt P π a bit pref p hm,
    reversePrefixSchedule_pref_lt P π a bit pref p hm⟩

-- The high-prefix bound prevents aliasing after the final high wire.
example : patternMatches (compilerOld 2 1 ++ compilerHigh 2 1 1) (rowPrefixPattern 0 1 2)
    (compilerRegister 2 1 0 0) = true ∧ (0 : ℕ) >>> 2 ≠ 1 := by decide +kernel
-- Physical bit order: old=5 (101), output=6 (110), followed by zero aux.
example : (List.finRange (compilerWidth 3 2)).map (compilerRegister 3 2 5 6) =
    [true,false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false] := by
  decide +kernel
example (s q a pref bit : ℕ) (hb : bit < s) (b : Bool) :
    Function.update (compilerRegister s q a (pref <<< (bit+1))) (compilerOutput s q bit) b =
      compilerRegister s q a (Nat.bit b pref <<< bit) := compilerRegister_child s q a pref bit hb b

private def singletonKernel : Fin 1 → Fin 1 → ℚ := fun _ _ => 1
private def singletonLaw : Fin 1 → ℚ := fun _ => 1
example (precision : ℕ) :
    ApplyGate (denseCompilerIdeal singletonKernel singletonLaw precision)
      (Qatlib.Foundations.PureStateMath.Ket (compilerRegister 0 (rowSelectorBits 1 precision) 0 0)) =
      Qatlib.Foundations.PureStateMath.Ket (compilerRegister 0 (rowSelectorBits 1 precision) 0 0) := by
  have he : compilerRequests singletonKernel singletonLaw (rowSelectorBits 1 precision) = [] := by
    simp [compilerRequests, reverseRowRequests, reversePrefixSchedule, rowPrefixSchedule, rowAddressBits]
  change ApplyGate (rowScheduleIdeal (compilerControl 0 (rowSelectorBits 1 precision))
    (compilerWork 0 (rowSelectorBits 1 precision))
    (compilerRequests singletonKernel singletonLaw (rowSelectorBits 1 precision))) _ = _
  rw [he]
  exact applyGate_one _

end Tests.CouplingCPDyadicCompilerIdeal
