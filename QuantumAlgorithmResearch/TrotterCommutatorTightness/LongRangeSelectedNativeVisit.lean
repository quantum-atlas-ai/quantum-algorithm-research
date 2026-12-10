import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeSelectedNativeWord
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeSelectedClean
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeDoubledVisitRouting
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeInputPlacement

/-! Actual routed native programs consume local full-matrix certificates and
derive global clean errors. The desired global visit error is not an input. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeL1Distance manhattanPath
  manhattanPath_length)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open MatchingAugmentedSDP TriangleSpectralBound UPMMacroPreparation LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {D P : Type} [Fintype D] [Fintype P] [DecidableEq D] [DecidableEq P]

theorem selectedNativeRouted_unitary {n : ℕ} (es : List (P × P))
    (hne : ∀ e ∈ es, e.1 ≠ e.2) (w : Fin n ↪ P)
    (word : List (SelectedNativeInstruction (Fin n)))
    (hv : ∀ g ∈ word, selectedNativeValid g) :
    physicalFin2BoolRelabel (selectedNativeWordMatrix (selectedRoutedProgram es w word)) ∈
      Matrix.unitaryGroup (P → Bool) ℂ := by
  rw [selectedRoutedProgram_matrix es hne]
  apply physicalFin2BoolRelabel_unitary
  exact embedSelected_unitary w _ (selectedNativeWordMatrix_unitary word hv)

/-- The only implementation error premise is for the actual LOCAL word.
Global zero-fill intertwining, arbitrary spectators, and routing are derived. -/
theorem selectedNativeRouted_clean_error {n : ℕ}
    (s : Fin n ↪ D) (ι : D ↪ P) (h : P) (hh : h ∉ Set.range ι)
    (es : List (P × P)) (hne : ∀ e ∈ es, e.1 ≠ e.2)
    (word : List (SelectedNativeInstruction (Fin (n+1))))
    (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (η : ℝ)
    (hlocal : ‖selectedNativeWordMatrix word-helperFirstLift U‖ ≤ η) :
    ‖physicalFin2BoolRelabel (selectedNativeWordMatrix
        (selectedRoutedProgram es (helperSelectedWires s ι h hh) word))*cleanFin2Input ι-
      cleanFin2Input ι*embedSelected s U‖ ≤ η := by
  have herr : ‖physicalFin2BoolRelabel (selectedNativeWordMatrix
        (selectedRoutedProgram es (helperSelectedWires s ι h hh) word))-
      physicalFin2BoolRelabel (embedSelected (helperSelectedWires s ι h hh) (helperFirstLift U))‖ ≤ η := by
    change ‖relabelGate (latticeFin2BoolEquiv P) _-
      relabelGate (latticeFin2BoolEquiv P) _‖ ≤ η
    rw [l2_norm_relabelGate_sub,selectedRoutedProgram_error es hne]
    exact hlocal
  exact globalClean_local_error _ (cleanFin2Input_norm ι).le _ _ _ η
    (helperFirstLift_selected_intertwining s ι h hh U) herr

def selectedNativeLineNearest {n : ℕ} : SelectedNativeInstruction (Fin n) → Prop
  | .inl _ => True
  | .inr p => Nat.dist p.1.val p.2.val=1

theorem selectedNativeLineNearest_valid {n : ℕ} (g : SelectedNativeInstruction (Fin n))
    (hg : selectedNativeLineNearest g) : selectedNativeValid g := by
  cases g with
  | inl _ => trivial
  | inr p =>
    intro he
    change Nat.dist p.1.val p.2.val=1 at hg
    rw [he,Nat.dist_self] at hg
    omega

def selectedNativeNearest (R : P → P → Prop) : SelectedNativeInstruction P → Prop
  | .inl _ => True
  | .inr p => R p.1 p.2

omit [Fintype P] [DecidableEq P] in
theorem selectedRouteCXProgram_nearest (R : P → P → Prop) (hsym : Symmetric R)
    (es : List (P × P)) (hR : ∀ e ∈ es, R e.1 e.2) :
    ∀ g ∈ selectedRouteCXProgram es, selectedNativeNearest R g := by
  intro g hg
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hg
  obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp he
  have hh := hR f hf
  simp only [swapCXWord,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact hh
  · exact hsym hh
  · exact hh

omit [Fintype P] in
theorem selectedRoutedProgram_nearest {n : ℕ} (R : P → P → Prop) (hsym : Symmetric R)
    (es : List (P × P)) (hR : ∀ e ∈ es, R e.1 e.2) (w : Fin n ↪ P)
    (word : List (SelectedNativeInstruction (Fin n)))
    (hword : ∀ g ∈ word, selectedNativeNearest R
      (selectedNativeMap (w.trans (swapRoutePermutation es).toEmbedding) g)) :
    ∀ g ∈ selectedRoutedProgram es w word, selectedNativeNearest R g := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · rcases List.mem_append.mp hg with hg | hg
    · exact selectedRouteCXProgram_nearest R hsym es hR g hg
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
      exact hword f hf
  · exact selectedRouteCXProgram_nearest R hsym es hR g (List.mem_reverse.mp hg)

def doubledDataWireEmbedding (d L : ℕ) : LatticeSite d L ↪ LatticeSite d (2*L) :=
  ⟨doubledSite,doubledSite_injective d L⟩

def doubledPairDataWires {d L : ℕ} (x y : LatticeSite d L) (j : Fin d)
    (hpos : (x j).val < (y j).val) : Fin 2 ↪ LatticeSite d L where
  toFun := ![x,y]
  inj' := by
    intro u v huv
    have hj := congrArg (fun z : LatticeSite d L => (z j).val) huv
    fin_cases u <;> fin_cases v <;>
      norm_num [Matrix.cons_val_zero',Matrix.cons_val_succ'] at hj <;> omega

theorem doubledHelper_not_range {d L : ℕ} (x : LatticeSite d L) (j : Fin d) :
    doubledHelper x j ∉ Set.range (doubledDataWireEmbedding d L) := by
  rintro ⟨z,hz⟩
  apply doubledHelper_not_data x j
  exact Finset.mem_image.mpr ⟨z,Finset.mem_univ z,hz⟩

theorem doubledPair_helper_wires {d L : ℕ} (x y : LatticeSite d L) (j : Fin d)
    (hpos : (x j).val < (y j).val) :
    helperSelectedWires (doubledPairDataWires x y j hpos) (doubledDataWireEmbedding d L)
      (doubledHelper x j) (doubledHelper_not_range x j)=doubledVisitOriginalWires x y j hpos := by
  ext i
  fin_cases i <;> rfl

def doubledNativePairProgram {d L : ℕ} (x y : LatticeSite d L) (j : Fin d)
    (hpos : (x j).val < (y j).val)
    (word : List (SelectedNativeInstruction (Fin 3))) :
    List (SelectedNativeInstruction (LatticeSite d (2*L))) :=
  selectedRoutedProgram (doubledVisitPrefixEdges x y j hpos)
    (doubledVisitOriginalWires x y j hpos) word

/-- The concrete doubled-grid pair program has its global clean error
derived from its actual three-wire local word's full-matrix certificate. -/
theorem doubledNativePair_clean_error {d L : ℕ}
    (x y : LatticeSite d L) (j : Fin d) (hpos : (x j).val < (y j).val)
    (word : List (SelectedNativeInstruction (Fin 3)))
    (U : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) (η : ℝ)
    (hlocal : ‖selectedNativeWordMatrix word-helperFirstLift U‖ ≤ η) :
    ‖physicalFin2BoolRelabel (selectedNativeWordMatrix (doubledNativePairProgram x y j hpos word))*
        doubledCleanInput d L-
      doubledCleanInput d L*embedSelected (doubledPairDataWires x y j hpos) U‖ ≤ η := by
  have hh := selectedNativeRouted_clean_error
    (doubledPairDataWires x y j hpos) (doubledDataWireEmbedding d L)
    (doubledHelper x j) (doubledHelper_not_range x j)
    (doubledVisitPrefixEdges x y j hpos)
    (fun e he => (doubledVisitPrefixEdges_adjacent x y j hpos e he).2) word U η hlocal
  rw [doubledPair_helper_wires] at hh
  change ‖physicalFin2BoolRelabel (selectedNativeWordMatrix (doubledNativePairProgram x y j hpos word))*
      cleanFin2Input doubledSite-cleanFin2Input doubledSite*
        embedSelected (doubledPairDataWires x y j hpos) U‖ ≤ η at hh
  simpa only [cleanFin2Input_doubledSite] using hh

theorem doubledNativePair_unitary {d L : ℕ}
    (x y : LatticeSite d L) (j : Fin d) (hpos : (x j).val < (y j).val)
    (word : List (SelectedNativeInstruction (Fin 3)))
    (hword : ∀ g ∈ word, selectedNativeLineNearest g) :
    physicalFin2BoolRelabel (selectedNativeWordMatrix (doubledNativePairProgram x y j hpos word)) ∈
      Matrix.unitaryGroup (LatticeSite d (2*L) → Bool) ℂ :=
  selectedNativeRouted_unitary _
    (fun e he => (doubledVisitPrefixEdges_adjacent x y j hpos e he).2) _ word
    (fun g hg => selectedNativeLineNearest_valid g (hword g hg))

theorem doubledNativePair_nearest {d L : ℕ}
    (x y : LatticeSite d L) (j : Fin d) (hpos : (x j).val < (y j).val)
    (word : List (SelectedNativeInstruction (Fin 3)))
    (hword : ∀ g ∈ word, selectedNativeLineNearest g) :
    ∀ g ∈ doubledNativePairProgram x y j hpos word,
      selectedNativeNearest (fun a b => latticeL1Distance a b=1) g := by
  apply selectedRoutedProgram_nearest _
    (fun a b hab => by simpa only [latticeL1Distance,Nat.dist_comm] using hab)
    _ (fun e he => (doubledVisitPrefixEdges_adjacent x y j hpos e he).1) _ word
  intro g hg
  cases g with
  | inl p => trivial
  | inr p =>
    change latticeL1Distance
      (((doubledVisitOriginalWires x y j hpos).trans
        (doubledVisitPrefixPermutation x y j hpos).toEmbedding) p.1)
      (((doubledVisitOriginalWires x y j hpos).trans
        (doubledVisitPrefixPermutation x y j hpos).toEmbedding) p.2)=1
    rw [doubledVisitPrefix_wires]
    exact doubledVisitExecutionWires_adjacent x y j hpos p.1 p.2 (hword (.inr p) hg)

def pairConfigEquiv : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) where
  toFun p := ![p.1,p.2]
  invFun x := (x 0,x 1)
  left_inv p := rfl
  right_inv x := by funext i; fin_cases i <;> rfl

theorem pairConfigMatrix_eq (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    relabelGate pairConfigEquiv A=embedTwoQubit (0 : Fin 2) 1 A := by
  ext x y
  have hh : ∀ i : Fin 2, i ≠ 0 → i ≠ 1 → x i=y i := by
    intro i hi0 hi1
    fin_cases i <;> contradiction
  change A (x 0,x 1) (y 0,y 1)=(if _ then A (x 0,x 1) (y 0,y 1) else 0)
  exact (if_pos hh).symm

theorem doubledPairDataWires_embed {d L : ℕ}
    (x y : LatticeSite d L) (j : Fin d) (hpos : (x j).val < (y j).val)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embedSelected (doubledPairDataWires x y j hpos) (relabelGate pairConfigEquiv A)=
      embedTwoQubit x y A := by
  rw [pairConfigMatrix_eq,embedSelected_two_wires]
  rfl

/-- The pair target is the original logical source exponential, in its original
ordered x/y basis, rather than a fresh abstract target on another register. -/
theorem doubledNativePair_exponential_error {d L : ℕ}
    (x y : LatticeSite d L) (j : Fin d) (hpos : (x j).val < (y j).val)
    (word : List (SelectedNativeInstruction (Fin 3)))
    (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (q η : ℝ)
    (hlocal : ‖selectedNativeWordMatrix word-
      helperFirstLift (relabelGate pairConfigEquiv (NormedSpace.exp (q • X)))‖ ≤ η) :
    ‖physicalFin2BoolRelabel (selectedNativeWordMatrix (doubledNativePairProgram x y j hpos word))*
        doubledCleanInput d L-
      doubledCleanInput d L*NormedSpace.exp (q • embedTwoQubit x y X)‖ ≤ η := by
  have hxy : x ≠ y := by
    intro he
    have hj := congrArg (fun z : LatticeSite d L => (z j).val) he
    change (x j).val=(y j).val at hj
    omega
  have hh := doubledNativePair_clean_error x y j hpos word
    (relabelGate pairConfigEquiv (NormedSpace.exp (q • X))) η hlocal
  rw [doubledPairDataWires_embed,embedTwoQubit_exp_time x y hxy] at hh
  exact hh

def onsiteConfigEquiv : Fin 2 ≃ (Fin 1 → Fin 2) where
  toFun b := fun _ => b
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i; rfl

theorem onsiteConfigMatrix_eq (A : Matrix (Fin 2) (Fin 2) ℂ) :
    relabelGate onsiteConfigEquiv A=embedOneQubit (0 : Fin 1) A := by
  ext x y
  have hh : ∀ i : Fin 1, i ≠ 0 → x i=y i := by
    intro i hi
    fin_cases i
    contradiction
  change A (x 0) (y 0)=(if _ then A (x 0) (y 0) else 0)
  exact (if_pos hh).symm

def doubledOnsiteDataWire {d L : ℕ} (x : LatticeSite d L) : Fin 1 ↪ LatticeSite d L :=
  ⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _⟩

def doubledOnsiteHelperWires {d L : ℕ} (x : LatticeSite d L) (j : Fin d) :
    Fin 2 ↪ LatticeSite d (2*L) :=
  helperSelectedWires (doubledOnsiteDataWire x) (doubledDataWireEmbedding d L)
    (doubledHelper x j) (doubledHelper_not_range x j)

def doubledNativeOnsiteProgram {d L : ℕ} (x : LatticeSite d L) (j : Fin d)
    (word : List (SelectedNativeInstruction (Fin 2))) :
    List (SelectedNativeInstruction (LatticeSite d (2*L))) :=
  word.map (selectedNativeMap (doubledOnsiteHelperWires x j))

theorem doubledNativeOnsite_clean_error {d L : ℕ}
    (x : LatticeSite d L) (j : Fin d) (word : List (SelectedNativeInstruction (Fin 2)))
    (U : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ) (η : ℝ)
    (hlocal : ‖selectedNativeWordMatrix word-helperFirstLift U‖ ≤ η) :
    ‖physicalFin2BoolRelabel (selectedNativeWordMatrix (doubledNativeOnsiteProgram x j word))*
      doubledCleanInput d L-doubledCleanInput d L*embedSelected (doubledOnsiteDataWire x) U‖ ≤ η := by
  have hh := selectedNativeRouted_clean_error (doubledOnsiteDataWire x)
    (doubledDataWireEmbedding d L) (doubledHelper x j) (doubledHelper_not_range x j)
    [] (by simp) word U η hlocal
  have hp : selectedRoutedProgram [] (doubledOnsiteHelperWires x j) word=
      doubledNativeOnsiteProgram x j word := by
    unfold selectedRoutedProgram selectedRouteCXProgram routeCXWord doubledNativeOnsiteProgram
    simp only [List.flatMap_nil,List.map_nil,List.nil_append,List.reverse_nil,List.append_nil]
    congr 1
  dsimp only [doubledOnsiteHelperWires] at hp
  rw [hp] at hh
  have hJ : cleanFin2Input (doubledDataWireEmbedding d L)=doubledCleanInput d L :=
    cleanFin2Input_doubledSite d L
  simpa only [hJ] using hh

theorem doubledNativeOnsite_exponential_error {d L : ℕ}
    (x : LatticeSite d L) (j : Fin d) (word : List (SelectedNativeInstruction (Fin 2)))
    (X : Matrix (Fin 2) (Fin 2) ℂ) (q η : ℝ)
    (hlocal : ‖selectedNativeWordMatrix word-
      helperFirstLift (relabelGate onsiteConfigEquiv (NormedSpace.exp (q • X)))‖ ≤ η) :
    ‖physicalFin2BoolRelabel (selectedNativeWordMatrix (doubledNativeOnsiteProgram x j word))*
        doubledCleanInput d L-
      doubledCleanInput d L*NormedSpace.exp (q • embedOneQubit x X)‖ ≤ η := by
  have hh := doubledNativeOnsite_clean_error x j word
    (relabelGate onsiteConfigEquiv (NormedSpace.exp (q • X))) η hlocal
  rw [onsiteConfigMatrix_eq,embedSelected_one_wire,embedOneQubit_exp_time] at hh
  exact hh

theorem doubledNativeOnsite_unitary {d L : ℕ}
    (x : LatticeSite d L) (j : Fin d) (word : List (SelectedNativeInstruction (Fin 2)))
    (hword : ∀ g ∈ word, selectedNativeLineNearest g) :
    physicalFin2BoolRelabel (selectedNativeWordMatrix (doubledNativeOnsiteProgram x j word)) ∈
      Matrix.unitaryGroup (LatticeSite d (2*L) → Bool) ℂ := by
  rw [doubledNativeOnsiteProgram,selectedNativeWordMatrix_mapped]
  apply physicalFin2BoolRelabel_unitary
  apply embedSelected_unitary
  exact selectedNativeWordMatrix_unitary word
    (fun g hg => selectedNativeLineNearest_valid g (hword g hg))

theorem doubledNativeOnsite_nearest {d L : ℕ}
    (x : LatticeSite d L) (j : Fin d) (word : List (SelectedNativeInstruction (Fin 2)))
    (hword : ∀ g ∈ word, selectedNativeLineNearest g) :
    ∀ g ∈ doubledNativeOnsiteProgram x j word,
      selectedNativeNearest (fun a b => latticeL1Distance a b=1) g := by
  intro g hg
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
  cases f with
  | inl _ => trivial
  | inr p =>
    have hc := hword (.inr p) hf
    rcases p with ⟨u,v⟩
    fin_cases u <;> fin_cases v
    · norm_num [selectedNativeLineNearest] at hc
    · change latticeL1Distance (doubledHelper x j) (doubledSite x)=1
      simpa only [latticeL1Distance,Nat.dist_comm] using doubledHelper_adjacent x j
    · exact doubledHelper_adjacent x j
    · norm_num [selectedNativeLineNearest] at hc

/-- The actual pair program pays its complete native local word plus exactly
12*logical_distance-6 routing CX, expressed without truncated subtraction. -/
theorem doubledNativePairProgram_length {d L : ℕ}
    (x y : LatticeSite d L) (j : Fin d) (hpos : (x j).val < (y j).val)
    (word : List (SelectedNativeInstruction (Fin 3))) :
    (doubledNativePairProgram x y j hpos word).length+6=
      word.length+12*latticeL1Distance x y := by
  have hp : 0 < (doubledVisitPath x y j hpos).length := by
    have hh := manhattanPath_length (doubledSite y) (doubledNeighbor x y j hpos)
    change 0 < (manhattanPath (doubledSite y) (doubledNeighbor x y j hpos)).length
    omega
  have he : (doubledVisitPrefixEdges x y j hpos).length=(doubledVisitPath x y j hpos).length := by
    simp only [doubledVisitPrefixEdges,List.length_append,List.length_zip,List.length_tail,
      List.length_singleton,Nat.min_eq_right (Nat.sub_le _ _)]
    omega
  have hl := doubledPairRoute_length x y j hpos
  change (doubledVisitPath x y j hpos).length=2*latticeL1Distance x y-1 at hl
  rw [doubledNativePairProgram,selectedRoutedProgram_length,he]
  omega

private theorem selected_exp_time_bound {I : Type} [Fintype I] [DecidableEq I]
    (X : Matrix I I ℂ) (hX : Xᴴ = -X) (q theta : ℝ) :
    ‖NormedSpace.exp (q • X)-NormedSpace.exp (theta • X)‖ ≤ |q-theta| * ‖X‖ := by
  have hq : (q • X)ᴴ= -(q • X) := by simp [Matrix.conjTranspose_smul,hX]
  have ht : (theta • X)ᴴ= -(theta • X) := by simp [Matrix.conjTranspose_smul,hX]
  have hh := TrotterNonquadraticResearch.skew_exp_lipschitz (q • X) (theta • X) 1 hq ht
  simpa only [one_smul,abs_one,one_mul,← sub_smul,norm_smul,Real.norm_eq_abs] using hh

private theorem doubled_target_error_add (d L : ℕ)
    (C : Matrix (LatticeSite d (2*L) → Bool) (LatticeSite d (2*L) → Bool) ℂ)
    (U V : Matrix (LatticeSite d L → Fin 2) (LatticeSite d L → Fin 2) ℂ)
    (η theta : ℝ)
    (herr : ‖C*doubledCleanInput d L-doubledCleanInput d L*U‖ ≤ η)
    (hUV : ‖U-V‖ ≤ theta) :
    ‖C*doubledCleanInput d L-doubledCleanInput d L*V‖ ≤ η+theta := by
  have hh : ‖doubledCleanInput d L*U-doubledCleanInput d L*V‖ ≤ theta := by
    rw [← Matrix.mul_sub]
    calc
      _ ≤ ‖doubledCleanInput d L‖*‖U-V‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖U-V‖ := by rw [doubledCleanInput_norm,one_mul]
      _ ≤ theta := hUV
  exact (norm_sub_le_norm_sub_add_norm_sub _ (doubledCleanInput d L*U) _).trans
    (add_le_add herr hh)

/-- The local word may use a finite rounded q. Its genuine local certificate
and the original skew source pay the separate error to the real visit time. -/
theorem doubledNativePair_timed_error {d L : ℕ}
    (x y : LatticeSite d L) (j : Fin d) (hpos : (x j).val < (y j).val)
    (word : List (SelectedNativeInstruction (Fin 3)))
    (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hX : Xᴴ= -X) (q theta η : ℝ)
    (hlocal : ‖selectedNativeWordMatrix word-
      helperFirstLift (relabelGate pairConfigEquiv (NormedSpace.exp (q • X)))‖ ≤ η) :
    ‖physicalFin2BoolRelabel (selectedNativeWordMatrix (doubledNativePairProgram x y j hpos word))*
        doubledCleanInput d L-
      doubledCleanInput d L*NormedSpace.exp (theta • embedTwoQubit x y X)‖ ≤
        η+|q-theta| * ‖X‖ := by
  have hxy : x ≠ y := by
    intro he
    have hj : (x j).val=(y j).val := congrArg (fun z : LatticeSite d L => (z j).val) he
    omega
  have hUV : ‖NormedSpace.exp (q • embedTwoQubit x y X)-
      NormedSpace.exp (theta • embedTwoQubit x y X)‖ ≤ |q-theta| * ‖X‖ := by
    rw [← embedTwoQubit_exp_time x y hxy,← embedTwoQubit_exp_time x y hxy,
      embedTwoQubit_norm_error x y hxy]
    exact selected_exp_time_bound X hX q theta
  exact doubled_target_error_add d L _ _ _ η _
    (doubledNativePair_exponential_error x y j hpos word X q η hlocal) hUV

theorem doubledNativeOnsite_timed_error {d L : ℕ}
    (x : LatticeSite d L) (j : Fin d) (word : List (SelectedNativeInstruction (Fin 2)))
    (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : Xᴴ= -X) (q theta η : ℝ)
    (hlocal : ‖selectedNativeWordMatrix word-
      helperFirstLift (relabelGate onsiteConfigEquiv (NormedSpace.exp (q • X)))‖ ≤ η) :
    ‖physicalFin2BoolRelabel (selectedNativeWordMatrix (doubledNativeOnsiteProgram x j word))*
        doubledCleanInput d L-
      doubledCleanInput d L*NormedSpace.exp (theta • embedOneQubit x X)‖ ≤
        η+|q-theta| * ‖X‖ := by
  have hUV : ‖NormedSpace.exp (q • embedOneQubit x X)-
      NormedSpace.exp (theta • embedOneQubit x X)‖ ≤ |q-theta| * ‖X‖ := by
    rw [← embedOneQubit_exp_time,← embedOneQubit_exp_time,embedOneQubit_norm_error]
    exact selected_exp_time_bound X hX q theta
  exact doubled_target_error_add d L _ _ _ η _
    (doubledNativeOnsite_exponential_error x j word X q η hlocal) hUV

#print axioms selectedNativeRouted_unitary
#print axioms selectedNativeRouted_clean_error
#print axioms selectedNativeLineNearest
#print axioms selectedNativeLineNearest_valid
#print axioms selectedNativeNearest
#print axioms selectedRouteCXProgram_nearest
#print axioms selectedRoutedProgram_nearest
#print axioms doubledDataWireEmbedding
#print axioms doubledPairDataWires
#print axioms doubledHelper_not_range
#print axioms doubledPair_helper_wires
#print axioms doubledNativePairProgram
#print axioms doubledNativePair_clean_error
#print axioms doubledNativePair_unitary
#print axioms doubledNativePair_nearest
#print axioms pairConfigEquiv
#print axioms pairConfigMatrix_eq
#print axioms doubledPairDataWires_embed
#print axioms doubledNativePair_exponential_error
#print axioms onsiteConfigEquiv
#print axioms onsiteConfigMatrix_eq
#print axioms doubledOnsiteDataWire
#print axioms doubledOnsiteHelperWires
#print axioms doubledNativeOnsiteProgram
#print axioms doubledNativeOnsite_clean_error
#print axioms doubledNativeOnsite_exponential_error
#print axioms doubledNativeOnsite_unitary
#print axioms doubledNativeOnsite_nearest
#print axioms doubledNativePairProgram_length
#print axioms doubledNativePair_timed_error
#print axioms doubledNativeOnsite_timed_error
end TrotterLongRangeResearch
