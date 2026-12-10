import QuantumAlgorithmResearch.OutputMarginalsPathRankWidth.ExplicitLayout

/-! Native gate words, sparse rows and their shared path semantics. -/

namespace QuantumAlgorithmResearch.OutputMarginalsPathRankWidth

open scoped BigOperators ComplexConjugate

/-- The primitive instructions of the target circuit. -/
inductive NativeGate (P : Type*) where
  | h (wire : P)
  | t (wire : P)
  | cz (left right : P)
  deriving DecidableEq, Repr

/-- Relabel the operands of a native instruction. -/
def NativeGate.map {P Q : Type*} (f : P → Q) : NativeGate P → NativeGate Q
  | .h p => .h (f p)
  | .t p => .t (f p)
  | .cz p q => .cz (f p) (f q)

/-- The diagonal instructions in the middle of the circuit. -/
inductive PhaseGate (P : Type*) where
  | t (wire : P)
  | cz (left right : P)

/-- Compile one diagonal instruction into the native gate alphabet. -/
def PhaseGate.emit {P : Type*} : PhaseGate P → NativeGate P
  | .t p => .t p
  | .cz p q => .cz p q

/-- The native diagonal entry of a phase instruction. -/
noncomputable def PhaseGate.entry {P : Type*} (x : Bits P) : PhaseGate P → ℂ
  | .t p => if x p = 0 then 1 else omega8
  | .cz p q => czEntry (x p) (x q)

/-- One literal three-wire phase word has ten primitive gates. -/
def pathWord {P : Type*} (a b c : P) : List (PhaseGate P) :=
  .t a :: List.replicate 7 (.t c) ++ [.cz a b, .cz b c]

/-- The product of the ten gate entries is the required three-wire phase. -/
theorem pathWord_entry {P : Type*} (a b c : P) (x : Bits P) :
    ((pathWord a b c).map (PhaseGate.entry x)).prod = path3Phase (x a, x b, x c) := by
  simp only [pathWord, List.map_cons, List.map_append, List.map_replicate, List.prod_cons,
    List.prod_append, List.prod_replicate, List.map_nil, List.prod_nil, PhaseGate.entry, mul_one,
    path3Phase, czEntry, bitSign_add]
  have h : (if x c = 0 then (1 : ℂ) else omega8) ^ 7 =
      if x c = 0 then 1 else conj omega8 := by
    split <;> simp [seven_T_phase]
  rw [h]

/-- One directed readout instruction emits its native three-gate word. -/
def cnotWord {P : Type*} (control target : P) : List (NativeGate P) :=
  [.h target, .cz control target, .h target]

/-- The inner matrix entry of the emitted readout instruction adds the control bit. -/
theorem cnotWord_entry (control input output : Bit) :
    (∑ mid : Bit, hadamardEntry output mid * czEntry control mid * hadamardEntry mid input) =
      if output = control + input then 1 else 0 :=
  hadamard_cz_hadamard control input output

/-- On a chain of positions, pull a label back through the CNOT from position i+1 to position i. -/
def pullCnot (y : ℕ → Bit) (i : ℕ) : ℕ → Bit :=
  Function.update y i (y i + y (i + 1))

/-- Pulling back through the reversed word processes targets in ascending order. -/
theorem pullCnot_range (y : ℕ → Bit) (k i : ℕ) :
    ((List.range k).foldl pullCnot y) i =
      if i < k then y i + y (i + 1) else y i := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hi : i = k
    · subst i
      simp [pullCnot, ih]
    · rw [show pullCnot ((List.range k).foldl pullCnot y) k i =
          ((List.range k).foldl pullCnot y) i by simp [pullCnot, hi]]
      rw [ih]
      by_cases h : i < k
      · simp only [ite_eq_left h, ite_eq_left (show i < k + 1 by omega)]
      · simp only [ite_eq_right h, ite_eq_right (show ¬ i < k + 1 by omega)]

/-- Pulling labels back through a chain's emitted CNOTs realizes the transpose of the rows. -/
theorem pullCnot_transpose {n : ℕ} (y : Bits (Fin (n + 1))) (i : Fin (n + 1)) :
    ((List.range n).foldl pullCnot (fun k => if h : k < n + 1 then y ⟨k, h⟩ else 0)) i =
      chainTranspose y i := by
  rw [pullCnot_range]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [chainTranspose]; rfl
  · have hj : j.val + 1 < n + 1 := by omega
    simp [chainTranspose, j.isLt, hj]; rfl

/-- A binary decomposition relabelled by its physical wire indices. -/
def CutTree.mapPorts {P Q : Type*} (f : P → Q) : CutTree P → CutTree Q
  | .empty => .empty
  | .leaf p => .leaf (f p)
  | .join a b => .join (mapPorts f a) (mapPorts f b)

/-- Converting a physical tree back to semantic ports preserves the exact certificate. -/
theorem CutTree.mapPorts_roundTrip {P Q : Type*} (e : P ≃ Q) (t : CutTree P) :
    (t.mapPorts e).mapPorts e.symm = t := by
  induction t with
  | empty => rfl
  | leaf p => simp [CutTree.mapPorts]
  | join a b ha hb => simp [CutTree.mapPorts, ha, hb]

namespace BipartiteTable

variable {l r : ℕ} (g : BipartiteTable l r)

/-- The H layer lists each physical wire once, in its numerical order. -/
def hWires : List g.Port := List.ofFn g.portOrder

/-- The phase table uses the same block order as the decomposition. -/
def phaseWords : List (List (PhaseGate g.Port)) :=
  List.ofFn fun j =>
    let b := g.blockOrder j
    pathWord (.inl (b, 0)) (.inl (b, 1)) (.inl (b, 2))

/-- A readout instruction's two semantic ports are adjacent in the generated group. -/
def readoutPorts (v : Fin l ⊕ Fin r) (i : Fin (g.tail v)) : g.Port × g.Port :=
  (g.layout ⟨v, i.succ⟩, g.layout ⟨v, i.castSucc⟩)

/-- Every emitted readout instruction acts on two distinct wires. -/
theorem readoutPorts_distinct (v : Fin l ⊕ Fin r) (i : Fin (g.tail v)) :
    (g.readoutPorts v i).1 ≠ (g.readoutPorts v i).2 := by
  intro h
  have he := g.layout.injective h
  have hi := congrArg (fun p : GroupPort g.tail => p.2.val) he
  exact Nat.succ_ne_self _ hi

/-- The chronological readout schedule for a single group traverses adjacent pairs backwards. -/
def readoutIndices (v : Fin l ⊕ Fin r) : List (Fin (g.tail v)) :=
  (List.finRange (g.tail v)).reverse

/-- Serialize the complete query over numeric physical wires in the native alphabet. -/
def gateWord : List (NativeGate (Fin g.wires)) :=
  let label := g.portOrder.symm
  let hs := g.hWires.map (fun p => NativeGate.h (label p))
  let ds := g.phaseWords.flatMap fun word => word.map (NativeGate.map label ∘ PhaseGate.emit)
  let cs := (List.ofFn (fun j => (finSumFinEquiv.symm j : Fin l ⊕ Fin r))).flatMap fun v =>
    (g.readoutIndices v).flatMap fun i =>
      let pair := g.readoutPorts v i
      cnotWord (label pair.1) (label pair.2)
  hs ++ ds ++ hs ++ cs

/-- The two-term row constructor uses the same adjacent pair as the readout gate. -/
def rowSupport (i : GroupPort g.tail) : List g.Port :=
  Fin.cases [g.layout ⟨i.1, 0⟩] (fun j =>
    let p := g.readoutPorts i.1 j
    [p.2, p.1]) i.2

/-- Each row of the actual sparse descriptor has at most two entries. -/
theorem rowSupport_length (i : GroupPort g.tail) : (g.rowSupport i).length ≤ 2 := by
  obtain ⟨v, j⟩ := i
  refine Fin.cases ?_ (fun k => ?_) j <;> simp [rowSupport]

/-- The emitted entries implement the same full sparse row map used in the shared amplitude. -/
theorem rowSupport_correct (i : GroupPort g.tail) (x : Bits g.Port) :
    ((g.rowSupport i).map x).sum = groupedRows g.tail (reindexPath g.layout x) i := by
  obtain ⟨v, j⟩ := i
  refine Fin.cases ?_ (fun k => ?_) j <;> simp [rowSupport, readoutPorts, groupedRows,
    chainRows, reindexPath]

/-- Physical sparse-row table, in physical output order, with numerical column indices. -/
def rowWords : List (List (Fin g.wires)) :=
  List.ofFn fun p => (g.rowSupport (g.layout.symm (g.portOrder p))).map g.portOrder.symm

/-- Each physical row has at most two entries belonging to the same generated layout. -/
theorem rowWords_length : g.rowWords.length = g.wires := List.length_ofFn

/-- The first physical output rows are precisely the single-wire observed rows. -/
theorem prefixRows (v : Fin l ⊕ Fin r) :
    (g.rowSupport (g.layout.symm (g.portOrder ((finSumFinEquiv v).castAdd (g.blocks * 3))))).map
      g.portOrder.symm = [(finSumFinEquiv v).castAdd (g.blocks * 3)] := by
  have h : g.layout.symm (g.portOrder ((finSumFinEquiv v).castAdd (g.blocks * 3))) = ⟨v, 0⟩ := by
    rw [← g.portOrder_anchor, Equiv.apply_symm_apply, ← g.layout_anchor v, Equiv.symm_apply_apply]
  rw [h]
  change [g.portOrder.symm (g.layout ⟨v, 0⟩)] = _
  rw [g.layout_anchor, g.portOrder_anchor]

/-- The binary tree component of the query, labelled in the same coordinates as its gates. -/
def physicalTree : CutTree (Fin g.wires) := g.tree.mapPorts g.portOrder.symm

/-- The physical tree sent with the query decodes to the width-one certificate. -/
theorem physicalTree_correct : g.physicalTree.mapPorts g.portOrder = g.tree :=
  CutTree.mapPorts_roundTrip g.portOrder.symm g.tree

/-- The aggregate number of non-anchor positions plus anchors is the wire count. -/
theorem tailCount_add :
    (∑ v, g.tail v) + (l + r) = g.wires := by
  have h := (Fintype.card_congr g.layout).trans (Fintype.card_congr g.portOrder.symm)
  simpa [GroupPort, Fintype.card_sigma, Finset.sum_add_distrib] using h

/-- Flat mapping a word of constant-size emissions gives the expected instruction count. -/
private theorem flatMap_length_of_constant {A B : Type*} (xs : List A) (f : A → List B) (k : ℕ)
    (h : ∀ x ∈ xs, (f x).length = k) :
    (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx])), Nat.add_mul, one_mul, add_comm]

/-- The literal word has two H instructions per wire, ten per path and three per tail position. -/
theorem gateWord_length :
    g.gateWord.length = 2 * g.wires + 10 * g.blocks + 3 * (∑ v, g.tail v) := by
  unfold gateWord
  simp only [List.length_append, List.length_map, hWires, List.length_ofFn]
  have hphase : (g.phaseWords.flatMap fun word =>
      word.map (NativeGate.map g.portOrder.symm ∘ PhaseGate.emit)).length = g.blocks * 10 := by
    rw [flatMap_length_of_constant _ _ 10]
    · simp [phaseWords]
    · intro word hw
      rw [phaseWords, List.mem_ofFn] at hw
      obtain ⟨j, rfl⟩ := hw
      simp [pathWord]
  rw [hphase]
  have hread (v : Fin l ⊕ Fin r) :
      ((g.readoutIndices v).flatMap fun i =>
        let p := g.readoutPorts v i
        cnotWord (g.portOrder.symm p.1) (g.portOrder.symm p.2)).length = g.tail v * 3 := by
    rw [flatMap_length_of_constant _ _ 3]
    · simp [readoutIndices]
    · intros
      rfl
  simp only [List.length_flatMap, List.map_ofFn, hread, List.sum_ofFn]
  rw [← (finSumFinEquiv.symm : Fin (l + r) ≃ Fin l ⊕ Fin r).sum_comp
    (fun v => g.tail v)]
  simp only [Function.comp_apply]
  rw [← Finset.sum_mul]
  ring

/-- The columns of the emitted matrix have at most two terms as well. -/
theorem column_sparse (i : GroupPort g.tail) :
    ∃ s : Finset (Fin (g.tail i.1 + 1)), s.card ≤ 2 ∧ ∀ y : Bits (GroupPort g.tail),
      groupedTranspose g.tail y i = ∑ j ∈ s, y ⟨i.1, j⟩ := by
  obtain ⟨s, hs, hh⟩ := chainTranspose_sparse i.2
  exact ⟨s, hs, fun y => hh (fun j => y ⟨i.1, j⟩)⟩

/-- The actual list of H instructions has the tensor-product Hadamard matrix entry. -/
theorem hWires_entry (y x : Bits g.Port) :
    (g.hWires.map (fun p => hadamardEntry (y p) (x p))).prod = hadamardLayer y x := by
  simp only [hWires, List.map_ofFn, List.prod_ofFn, hadamardLayer]
  exact g.portOrder.prod_comp (fun p => hadamardEntry (y p) (x p))

/-- Multiplying the actual diagonal gate words recovers the shared forest phase. -/
theorem phaseWords_entry (x : Bits g.Port) :
    (g.phaseWords.map (fun word => (word.map (PhaseGate.entry x)).prod)).prod =
      forestPhase x := by
  simp only [phaseWords, List.map_ofFn, List.prod_ofFn, forestPhase, blockTuple]
  refine (Finset.prod_congr rfl (fun j _ => ?_)).trans
    (g.blockOrder.prod_comp (fun b => path3Phase (blockTuple x b)))
  exact pathWord_entry _ _ _ x

/-- Erasing bounded indices from the executable Fin enumeration gives the natural range. -/
private theorem finRange_values (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [List.getElem_range]

/-- Backward interpretation of one actual readout list, using its native three-gate entries.
Distinct owner groups act on disjoint wires, so the suffix pullback can be evaluated per group. -/
def pullReadout (y : Bits (GroupPort g.tail)) : Bits (GroupPort g.tail) :=
  fun i =>
    ((g.readoutIndices i.1).reverse.foldl (fun z j => pullCnot z j.val)
      (fun k => if h : k < g.tail i.1 + 1 then y ⟨i.1, ⟨k, h⟩⟩ else 0)) i.2

/-- The compiled readout pulls back to the very same transpose used by the sparse rows. -/
theorem pullReadout_correct (y : Bits (GroupPort g.tail)) :
    g.pullReadout y = groupedTranspose g.tail y := by
  funext i
  simp only [pullReadout, readoutIndices, List.reverse_reverse, ← List.foldl_map,
    finRange_values]
  exact pullCnot_transpose (fun j => y ⟨i.1, j⟩) i.2

/-- Matrix coefficient of the emitted H/diagonal/H/readout word on zero input.
Each parallel H layer is evaluated by its tensor product, the diagonal layers multiply,
and each readout triple is pulled back using its one nonzero entry. -/
noncomputable def wordAmplitude (v : Bits (Fin l ⊕ Fin r))
    (u : Bits (Σ i : Fin l ⊕ Fin r, Fin (g.tail i))) : ℂ :=
  let z := g.pullReadout (mergeOutput g.tail v u)
  ∑ x : Bits g.Port,
    (g.hWires.map (fun p => hadamardEntry (z (g.layout.symm p)) (x p))).prod *
    (g.phaseWords.map (fun word => (word.map (PhaseGate.entry x)).prod)).prod *
    (g.hWires.map (fun p => hadamardEntry (x p) 0)).prod

/-- The native word gives the shared amplitude at every output, with its common normalization. -/
theorem wordAmplitude_correct (v : Bits (Fin l ⊕ Fin r))
    (u : Bits (Σ i : Fin l ⊕ Fin r, Fin (g.tail i))) :
    g.wordAmplitude v u = gateAmplitude g.layout forestPhase v u := by
  simp only [wordAmplitude, pullReadout_correct, hWires_entry, phaseWords_entry, gateAmplitude]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  · congr 1
    unfold hadamardLayer
    rw [← g.layout.prod_comp]
    simp [reindexPath]
  · unfold hadamardLayer
    rw [← g.layout.prod_comp]
    rfl

/-- The exact oracle queries the all-zero physical prefix of the generated gate word. -/
noncomputable def wordProbability : ℂ :=
  ∑ u : Bits (Σ v : Fin l ⊕ Fin r, Fin (g.tail v)),
    g.wordAmplitude 0 u * conj (g.wordAmplitude 0 u)

/-- The single native gate query has the original partition-function probability. -/
theorem wordProbability_eq : g.wordProbability = g.gateProbability := by
  simp only [wordProbability, wordAmplitude_correct, gateProbability]

/-- The records sent to the exact prefix oracle, all in the same physical numbering. -/
structure Query (m : ℕ) where
  gates : List (NativeGate (Fin m))
  rows : List (List (Fin m))
  linearPhase : List (Fin 8)
  quadraticEdges : List (Fin m × Fin m)
  decomposition : CutTree (Fin m)
  normalizationExponent : ℕ
  outputPrefix : List Bool

/-- Assemble the actual oracle argument from its gate and shared-path descriptors. -/
def query : Query g.wires where
  gates := g.gateWord
  rows := g.rowWords
  linearPhase := List.ofFn fun p =>
    match g.portOrder p with
    | .inr _ => 0
    | .inl (_, i) => if i = 0 then 1 else if i = 2 then 7 else 0
  quadraticEdges := (List.ofFn g.blockOrder).flatMap fun b =>
    let label := fun i : Fin 3 => g.portOrder.symm (.inl (b, i))
    [(label 0, label 1), (label 1, label 2)]
  decomposition := g.physicalTree
  normalizationExponent := g.wires
  outputPrefix := List.replicate (l + r) false

end BipartiteTable

end QuantumAlgorithmResearch.OutputMarginalsPathRankWidth
