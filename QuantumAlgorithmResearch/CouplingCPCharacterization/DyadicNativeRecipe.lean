import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicNative
set_option backward.isDefEq.respectTransparency false
/-! # The same rational emitter before native lowering

The lowering identities are literal list equalities, including native
reversal before positive CCX/Z lowering and the endpoint shortcuts.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord

def nativeMCX {N : ℕ} (t : Fin N) : List (Fin N) → List (Fin N) → List (NativeGate N)
  | [], _ => [.x t]
  | [a], _ => [.cx a t]
  | [a,b], _ => [.ccx a b t]
  | a :: b :: c :: cs, w :: ws => [.ccx a b w] ++ nativeMCX t (w :: c :: cs) ws ++ [.ccx a b w]
  | _ :: _ :: _ :: _, [] => []
termination_by cs _ => cs.length

theorem nativeMCX_lower {N : ℕ} (t : Fin N) (cs ws : List (Fin N)) :
    nativeLower (nativeMCX t cs ws) = mcxCode t cs ws := by
  cases cs with
  | nil => simp [nativeMCX, mcxCode, nativeLower, nativeGateCode]
  | cons a rest =>
    cases rest with
    | nil => simp [nativeMCX, mcxCode, nativeLower, nativeGateCode]
    | cons b rest =>
      cases rest with
      | nil => simp [nativeMCX, mcxCode, nativeLower, nativeGateCode]
      | cons c cs =>
        cases ws with
        | nil => simp [nativeMCX, mcxCode, nativeLower, nativeGateCode]
        | cons w ws =>
          simp only [nativeMCX, mcxCode, nativeLower_append,
            nativeMCX_lower t (w :: c :: cs) ws]
          rfl
termination_by cs.length

theorem nativeMCX_reverse {N : ℕ} (t : Fin N) (cs ws : List (Fin N)) :
    (nativeMCX t cs ws).reverse = nativeMCX t cs ws := by
  cases cs with
  | nil => simp [nativeMCX]
  | cons a rest =>
    cases rest with
    | nil => simp [nativeMCX]
    | cons b rest =>
      cases rest with
      | nil => simp [nativeMCX]
      | cons c cs =>
        cases ws with
        | nil => simp [nativeMCX]
        | cons w ws =>
          simp only [nativeMCX, List.reverse_append, List.reverse_singleton,
            nativeMCX_reverse t (w :: c :: cs) ws, List.append_assoc]
termination_by cs.length

def nativeNegative {N : ℕ} (xs : List (Fin N)) : List (NativeGate N) := xs.map .x
def nativeMasked {N : ℕ} (t : Fin N) (cs negative ws : List (Fin N)) : List (NativeGate N) :=
  nativeNegative negative ++ nativeMCX t cs ws ++ nativeNegative negative.reverse

theorem nativeMasked_lower {N : ℕ} (t : Fin N) (cs negative ws : List (Fin N)) :
    nativeLower (nativeMasked t cs negative ws) = maskedCode t cs negative ws := by
  have hn (xs : List (Fin N)) : nativeLower (nativeNegative xs) = negativeWord xs := by
    simp [nativeLower, nativeNegative, negativeWord, List.flatMap_map, nativeGateCode,
      ← List.map_eq_flatMap]
  simp only [nativeMasked, nativeLower_append, hn, nativeMCX_lower, maskedCode]

theorem nativeMasked_reverse {N : ℕ} (t : Fin N) (cs negative ws : List (Fin N)) :
    (nativeMasked t cs negative ws).reverse = nativeMasked t cs negative ws := by
  simp [nativeMasked, nativeNegative, List.reverse_append, List.map_reverse,
    nativeMCX_reverse, List.append_assoc]

def nativePrefix {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (ws : List (Fin N)) (n : ℕ) : List (Fin q) → List (NativeGate N)
  | [] => []
  | i :: is => (if n.testBit i.val then
      nativeMasked flag (termControls label i) (termNegative label n i) ws else []) ++
        nativePrefix label flag ws n is

theorem nativePrefix_lower {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (ws : List (Fin N)) (n : ℕ) (is : List (Fin q)) :
    nativeLower (nativePrefix label flag ws n is) = prefixCode label flag ws n is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    cases h : n.testBit i.val <;>
      simp [nativePrefix, prefixCode, h, ih, nativeMasked_lower, termCode]

theorem nativePrefix_reverse {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (ws : List (Fin N)) (n : ℕ) (is : List (Fin q)) :
    (nativePrefix label flag ws n is).reverse = nativePrefix label flag ws n is.reverse := by
  have ha (is js : List (Fin q)) : nativePrefix label flag ws n (is ++ js) =
      nativePrefix label flag ws n is ++ nativePrefix label flag ws n js := by
    induction is with
    | nil => rfl
    | cons i is ih => simp [nativePrefix, ih, List.append_assoc]
  induction is with
  | nil => rfl
  | cons i is ih =>
    cases h : n.testBit i.val <;>
      simp [nativePrefix, h, ha, ih, nativeMasked_reverse]

def nativeComparator {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (ws : List (Fin N)) (n : ℕ) : List (NativeGate N) :=
  if n = 2 ^ q then [.x flag] else nativePrefix label flag ws n (List.finRange q)

@[simp] theorem nativeComparator_lower {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (ws : List (Fin N)) (n : ℕ) :
    nativeLower (nativeComparator label flag ws n) = comparatorCode label flag ws n := by
  unfold nativeComparator comparatorCode
  split <;> simp [nativePrefix_lower, nativeGateCode]

@[simp] theorem nativeComparator_reverse_lower {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (ws : List (Fin N)) (n : ℕ) :
    nativeLower (nativeComparator label flag ws n).reverse = inverseComparatorCode label flag ws n := by
  unfold nativeComparator inverseComparatorCode
  split <;> simp [nativePrefix_reverse, nativePrefix_lower, nativeGateCode]

def nativePhase {N : ℕ} (flag target : Fin N) (kind : Fin 4) : List (NativeGate N) :=
  match kind.val with
  | 0 => []
  | 1 => [.z flag]
  | 2 => [.cz flag target, .cx flag target]
  | _ => [.cz flag target, .cx flag target, .z flag]

@[simp] theorem nativePhase_lower {N : ℕ} (flag target : Fin N) (kind : Fin 4) :
    nativeLower (nativePhase flag target kind) = phaseCode flag target kind := by
  fin_cases kind <;> simp [nativePhase, nativeLower, nativeGateCode, phaseCode]

@[simp] theorem nativePhase_reverse_lower {N : ℕ} (flag target : Fin N) (kind : Fin 4) :
    nativeLower (nativePhase flag target kind).reverse = inversePhaseCode flag target kind := by
  fin_cases kind <;> simp [nativePhase, nativeLower, nativeGateCode, inversePhaseCode]

def nativeInterval {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (lo hi : ℕ) (kind : Fin 4) : List (NativeGate N) :=
  if kind.val = 0 ∨ lo = hi then [] else
    let test := nativeComparator label flag ws hi ++ nativeComparator label flag ws lo
    test ++ nativePhase flag target kind ++ test.reverse

@[simp] theorem nativeInterval_lower {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (lo hi : ℕ) (kind : Fin 4) :
    nativeLower (nativeInterval label flag target ws lo hi kind) =
      signedIntervalCode label flag target ws lo hi kind := by
  unfold nativeInterval signedIntervalCode
  split <;> simp [intervalCompute, intervalUncompute, List.reverse_append]

@[simp] theorem nativeInterval_reverse_lower {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (lo hi : ℕ) (kind : Fin 4) :
    nativeLower (nativeInterval label flag target ws lo hi kind).reverse =
      inverseSignedIntervalCode label flag target ws lo hi kind := by
  unfold nativeInterval inverseSignedIntervalCode
  split <;> simp [intervalCompute, intervalUncompute, List.reverse_append, List.append_assoc]

def nativeSelect {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (e₀ e₁ e₂ : ℕ) : List (NativeGate N) :=
  nativeInterval label flag target ws e₀ e₁ 1 ++
    nativeInterval label flag target ws e₁ e₂ 2 ++ nativeInterval label flag target ws e₂ (2 ^ q) 3

def nativeFair {q N : ℕ} (label : Fin q → Fin N) : List (NativeGate N) :=
  (List.finRange q).map (fun i => .h (label i))

@[simp] theorem nativeFair_lower {q N : ℕ} (label : Fin q → Fin N) :
    nativeLower (nativeFair label) = labelFairWord label := by
  simp [nativeFair, nativeLower, nativeGateCode, labelFairWord, List.flatMap_map,
    ← List.map_eq_flatMap]

@[simp] theorem nativeFair_reverse_lower {q N : ℕ} (label : Fin q → Fin N) :
    nativeLower (nativeFair label).reverse = (labelFairWord label).reverse := by
  simp [nativeFair, nativeLower, nativeGateCode, labelFairWord, List.flatMap_map,
    List.flatMap_reverse, ← List.map_eq_flatMap]

def nativeBlock {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (e₀ e₁ e₂ : ℕ) : List (NativeGate N) :=
  nativeFair label ++ nativeSelect label flag target ws e₀ e₁ e₂ ++ nativeFair label

@[simp] theorem nativeBlock_lower {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (e₀ e₁ e₂ : ℕ) :
    nativeLower (nativeBlock label flag target ws e₀ e₁ e₂) = blockCode label flag target ws e₀ e₁ e₂ := by
  simp [nativeBlock, nativeSelect, blockCode, selectCode]

@[simp] theorem nativeBlock_reverse_lower {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (e₀ e₁ e₂ : ℕ) :
    nativeLower (nativeBlock label flag target ws e₀ e₁ e₂).reverse =
      inverseBlockCode label flag target ws e₀ e₁ e₂ := by
  simp [nativeBlock, nativeSelect, List.reverse_append, inverseBlockCode, inverseSelectCode,
    List.append_assoc]

def nativeReflection {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (ws : List (Fin N)) : List (NativeGate N) :=
  let test := nativeMasked flag ((List.finRange q).map label) ((List.finRange q).map label) ws
  test ++ [.z flag] ++ test.reverse

@[simp] theorem nativeReflection_lower {q N : ℕ} (label : Fin q → Fin N) (flag : Fin N)
    (ws : List (Fin N)) : nativeLower (nativeReflection label flag ws) = reflectionCode label flag ws := by
  simp [nativeReflection, nativeMasked_reverse, nativeMasked_lower,
    nativeGateCode, reflectionCode, zeroMaskCode]

def nativeMinus {N : ℕ} (target : Fin N) : List (NativeGate N) := [.x target,.z target,.x target,.z target]

def nativeRationalRotation {q N : ℕ} (p : ℚ) (negativeC negativeS : Bool)
    (label : Fin q → Fin N) (flag target : Fin N) (ws : List (Fin N)) : List (NativeGate N) :=
  if p = 0 then if negativeC then nativeMinus target else []
  else if p = 1 then if negativeS then [.x target,.z target] else [.z target,.x target]
  else
    let B := nativeBlock label flag target ws (rationalE0 p q negativeC negativeS)
      (rationalE1 p q negativeC negativeS) (rationalE2 p q negativeC negativeS)
    let R := nativeReflection label flag ws
    B ++ R ++ B.reverse ++ R ++ B ++ nativeMinus target

/-- Literal equality to the previously proved executable rational compiler,
not merely equality of ideal matrices or a supplied representation. -/
theorem nativeRationalRotation_lower {q N : ℕ} (p : ℚ) (negativeC negativeS : Bool)
    (label : Fin q → Fin N) (flag target : Fin N) (ws : List (Fin N)) :
    nativeLower (nativeRationalRotation p negativeC negativeS label flag target ws) =
      rationalRotationCode p negativeC negativeS label flag target ws := by
  by_cases h0 : p = 0
  · cases negativeC <;> simp [nativeRationalRotation, rationalRotationCode, h0,
      endpointZeroCode, nativeMinus, nativeGateCode, minusCode]
  · by_cases h1 : p = 1
    · cases negativeS <;> simp [nativeRationalRotation, rationalRotationCode, h0, h1,
        endpointOneCode, nativeGateCode]
    · simp [nativeRationalRotation, rationalRotationCode, h0, h1, rationalOAACode,
        oaaCode, nativeMinus, nativeGateCode, minusCode]

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
