import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelRetrySchedule
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! Complete raw-input and reference consumers of the actual label retry. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace Tests.CouplingCPLabelRetry
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle

-- The physical channel uses the actual well-formedness proof and every leaf;
-- no externally stipulated channel or clean-input certificate is assumed.
example {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N) (work : List (Fin N))
    (hd : (flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (n k : ℕ) :
    (labelRetryChannel label flag work hd hw n k).map =
      labelQuantumMap (labelRetryProgram label flag work n k) :=
  labelRetryChannel_map label flag work hd hw n k

example {q N : ℕ} (label : Fin q → Fin N) (hinj : Function.Injective label)
    (flag : Fin N) (work : List (Fin N))
    (hd : (flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (n : ℕ) (hn0 : 0 < n) (hn : n ≤ 2 ^ q)
    (k : ℕ) (hk : 0 < k) (x y : Reg N)
    (hxl : ∀ i, x (label i) = false) (hxf : x flag = false) (hxc : ∀ w ∈ work, x w = false)
    (hyl : ∀ i, y (label i) = false) (hyf : y flag = false) (hyc : ∀ w ∈ work, y w = false) :
    let e := bitVecEquiv N
    let f : ℂ := ((2 ^ q - n : ℕ) : ℂ) / ((2 ^ q : ℕ) : ℂ)
    (labelRetryChannel label flag work hd hw n k).map (Matrix.single (e x) (e y) 1) =
      ((1 - f ^ k) / (n : ℂ)) • labelPair (labelSelectedFiber label x n 1) (labelSelectedFiber label y n 1) +
        f ^ k • Matrix.single (e x) (e y) 1 := by
  rw [labelRetryChannel_map]
  exact labelRetryProgram_raw_output label hinj flag work hd hw n hn0 hn k hk x y
    hxl hxf hxc hyl hyf hyc

-- Arbitrary complex coefficients can entangle logical and reference indices.
example {q D N r : ℕ} (label : Fin q → Fin N) (hinj : Function.Injective label)
    (flag : Fin N) (work : List (Fin N))
    (hd : (flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (n : ℕ) (hn0 : 0 < n) (hn : n ≤ 2 ^ q)
    (k : ℕ) (hk : 0 < k) (basis : Fin D → Reg N)
    (hl : ∀ s i, basis s (label i) = false) (hf : ∀ s, basis s flag = false)
    (hc : ∀ s w, w ∈ work → basis s w = false)
    (X : Matrix (Fin D × Fin r) (Fin D × Fin r) ℂ) :
    let f : ℂ := ((2 ^ q - n : ℕ) : ℂ) / ((2 ^ q : ℕ) : ℂ)
    tensorLeft (labelRetryChannel label flag work hd hw n k).map (labelRawFrame basis X) =
      (1 - f ^ k) • labelUniformRawFrame label basis n X + f ^ k • labelRawFrame basis X := by
  rw [labelRetryChannel_map]
  exact labelRetryProgram_raw_reference label hinj flag work hd hw n hn0 hn k hk basis hl hf hc X

-- Non-power-of-two, multiple attempts: the unnormalized good-fiber coefficient
-- is 5/16 and the actual ultimate-failure coefficient is 1/16.
example {N : ℕ} (label : Fin 2 → Fin N) (hinj : Function.Injective label)
    (flag : Fin N) (work : List (Fin N))
    (hd : (flag :: ((List.finRange 2).map label ++ work)).Nodup)
    (hw : 1 ≤ work.length) (x y : Reg N)
    (hxl : ∀ i, x (label i) = false) (hxf : x flag = false) (hxc : ∀ w ∈ work, x w = false)
    (hyl : ∀ i, y (label i) = false) (hyf : y flag = false) (hyc : ∀ w ∈ work, y w = false) :
    labelQuantumMap (labelRetryProgram label flag work 3 2)
      (Matrix.single (bitVecEquiv N x) (bitVecEquiv N y) 1) =
        (5 / 16 : ℂ) • labelPair (labelSelectedFiber label x 3 1) (labelSelectedFiber label y 3 1) +
          (1 / 16 : ℂ) • Matrix.single (bitVecEquiv N x) (bitVecEquiv N y) 1 := by
  convert labelRetryProgram_raw_output label hinj flag work hd hw 3 (by decide) (by decide)
    2 (by decide) x y hxl hxf hxc hyl hyf hyc using 1
  norm_num

-- Empty label register uses the actual H-only early return (empty word),
-- not a measured flag trial. Its action is identity for arbitrary raw input.
example {N : ℕ} (label : Fin 0 → Fin N) (flag : Fin N) (work : List (Fin N))
    (k : ℕ) (A : Operator (2 ^ N)) :
    labelQuantumMap (labelRetryProgram label flag work 1 k) A = A := by
  simp [labelRetryProgram, labelFairWord, labelPrepend]

-- Norm preservation is derived from injective physical basis addresses and
-- clean labels, rather than appended as a final-certificate premise.
example {q D N r : ℕ} (label : Fin q → Fin N) (hinj : Function.Injective label)
    (basis : Fin D → Reg N) (hb : Function.Injective basis)
    (hl : ∀ s i, basis s (label i) = false) (n : ℕ) (hn0 : 0 < n) (hn : n ≤ 2 ^ q)
    (X : Matrix (Fin D × Fin r) (Fin D × Fin r) ℂ) :
    Matrix.traceNorm (labelRawFrame basis X) = Matrix.traceNorm X ∧
      Matrix.traceNorm (labelUniformRawFrame label basis n X) = Matrix.traceNorm X :=
  ⟨labelRawFrame_traceNorm basis hb X, labelUniformRawFrame_traceNorm label hinj basis hb hl n hn0 hn X⟩

example {q D N r : ℕ} (label : Fin q → Fin N) (hinj : Function.Injective label)
    (flag : Fin N) (work : List (Fin N))
    (hd : (flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (n : ℕ) (hn0 : 0 < n) (hn : n ≤ 2 ^ q)
    (k : ℕ) (hk : 0 < k) (basis : Fin D → Reg N) (hb : Function.Injective basis)
    (hl : ∀ s i, basis s (label i) = false) (hf : ∀ s, basis s flag = false)
    (hc : ∀ s w, w ∈ work → basis s w = false)
    (X : Matrix (Fin D × Fin r) (Fin D × Fin r) ℂ) :
    let f : ℝ := ((2 ^ q - n : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ)
    (1 / 2 : ℝ) * Matrix.traceNorm
        (tensorLeft (labelRetryChannel label flag work hd hw n k).map (labelRawFrame basis X) -
          labelUniformRawFrame label basis n X) ≤ f ^ k * Matrix.traceNorm X :=
  labelRetryProgram_reference_error label hinj flag work hd hw n hn0 hn k hk basis hb hl hf hc X

-- Actual emitted layout and precision schedule, arbitrary raw/reference X.
example (n degree m K : ℕ) (hn : 0 < n) (hm : 0 < m) {D r : ℕ}
    (basis : Fin D → Reg (compilerQubits n (labelBits n) degree))
    (hb : Function.Injective basis)
    (hl : ∀ s i, basis s (compilerLabelWire n (labelBits n) degree i) = false)
    (hf : ∀ s, basis s (compilerFlag n (labelBits n) degree) = false)
    (hc : ∀ s w, w ∈ compilerWork n (labelBits n) degree → basis s w = false)
    (X : Matrix (Fin D × Fin r) (Fin D × Fin r) ℂ) :
    (m : ℝ) * ((1 / 2 : ℝ) * Matrix.traceNorm
        (tensorLeft (labelQuantumMap (compilerLabelProgram n degree (labelRetryCount m K)))
          (labelRawFrame basis X) -
            labelUniformRawFrame (compilerLabelWire n (labelBits n) degree) basis n X)) ≤
      ((1 / 2 : ℝ) ^ K / 8) * Matrix.traceNorm X :=
  compiler_label_precision_error n degree m K hn hm basis hb hl hf hc X

example : labelRetryCount 1 0 = 3 := rfl
example : labelRetryCount 8 7 = 13 := rfl
example : labelRetryCount 9 7 = 14 := rfl

#print axioms labelTrialBranch_raw_endpoint
#print axioms labelRetryCore_map_succ
#print axioms labelRetryChannel_map
#print axioms labelRetryProgram_raw_output
#print axioms labelRetryProgram_raw_reference
#print axioms labelUniformEmbedding_isometry
#print axioms labelUniformRawFrame_traceNorm
#print axioms labelRetryProgram_reference_error
#print axioms compiler_label_reference_error
#print axioms compiler_label_precision_error

end Tests.CouplingCPLabelRetry
