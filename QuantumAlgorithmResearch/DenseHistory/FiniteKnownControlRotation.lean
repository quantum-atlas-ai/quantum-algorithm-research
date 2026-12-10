import QuantumAlgorithmResearch.DenseHistory.TaylorFiniteInstructions
import QuantumAlgorithmResearch.DenseHistory.TaylorInstructionEmbedding
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Qatlib.Foundations.OperatorErrors.OperatorError
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth

/-!
Paid external control of an original finite rational real rotation. Only the
finite c,s, their signs, the numerator/denominator of c^2, and precision b
enter the instruction constructor. The four-gate controlled probability-node
word is reused, its literal inverse restores a negative sine, and four actual
T gates on the external control restore a negative cosine quadrant.

The comparison controlledMatrix below is a proof object with a derived full
physical controlled-U action. Its Euler angles never enter the finite word.
The target is the original finite realRotation z, not the ideal rotation of
an earlier probability packet. No clean old workspace is required. No fixed
alphabet approximation or complete controlled-word/AE consumer is asserted.

-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlRotation

open Matrix
open TaylorTreeRotation TaylorControlledNode TaylorFiniteInstructions
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- Finite rational probability used only to approximate this original z. -/
def probability (z : GaussianRat) : ℚ := z.1^2
def numerator (z : GaussianRat) : ℕ := (probability z).num.toNat
def denominator (z : GaussianRat) : ℕ := (probability z).den

theorem denominator_pos (z : GaussianRat) : 0<denominator z := (probability z).den_pos

theorem probability_ratio (z : GaussianRat) :
    (numerator z:ℚ)/(denominator z:ℚ)=z.1^2 := by
  have hn : 0≤(probability z).num := Rat.num_nonneg.mpr (sq_nonneg z.1)
  have hi : ((probability z).num.toNat:ℤ)=(probability z).num := Int.toNat_of_nonneg hn
  have hq : ((probability z).num.toNat:ℚ)=((probability z).num:ℚ) := by exact_mod_cast hi
  change ((probability z).num.toNat:ℚ)/(probability z).den=probability z
  rw [hq]
  exact (probability z).num_div_den

theorem numerator_le_denominator (z : GaussianRat) (hz : z.1^2+z.2^2=1) :
    numerator z≤denominator z := by
  have hp : (z.1:ℚ)^2≤1 := by nlinarith [sq_nonneg z.2]
  have hd : (0:ℚ)<(denominator z:ℚ) := by exact_mod_cast denominator_pos z
  rw [← probability_ratio z] at hp
  have hh := (div_le_one hd).mp hp
  exact_mod_cast hh

def absoluteData (z : GaussianRat) : GaussianRat := (|z.1|,|z.2|)
def orientedSine (z : GaussianRat) : ℚ := if z.1<0 then -z.2 else z.2
def orientedData (z : GaussianRat) : GaussianRat := (|z.1|,orientedSine z)

theorem absolute_norm (z : GaussianRat) (hz : z.1^2+z.2^2=1) :
    (absoluteData z).1^2+(absoluteData z).2^2=1 := by
  simpa only [absoluteData,sq_abs] using hz

theorem oriented_norm (z : GaussianRat) (hz : z.1^2+z.2^2=1) :
    (orientedData z).1^2+(orientedData z).2^2=1 := by
  by_cases hc : z.1<0
  · simpa only [orientedData,orientedSine,if_pos hc,sq_abs,neg_sq] using hz
  · simpa only [orientedData,orientedSine,if_neg hc,sq_abs] using hz

theorem absolute_oriented_sine (z : GaussianRat) : |orientedSine z|=|z.2| := by
  by_cases hc : z.1<0 <;> simp [orientedSine,hc]

theorem oriented_nonnegative (z : GaussianRat) (hc : ¬z.1<0) : orientedData z=z := by
  apply Prod.ext
  · exact abs_of_nonneg (le_of_not_gt hc)
  · simp [orientedData,orientedSine,hc]

theorem oriented_negative (z : GaussianRat) (hc : z.1<0) :
    realRotation (orientedData z)= -realRotation z := by
  ext i j
  cases i <;> cases j <;>
    simp [realRotation,orientedData,orientedSine,hc,abs_of_neg hc]

theorem oriented_positive_sine (z : GaussianRat) (hs : ¬orientedSine z<0) :
    absoluteData z=orientedData z := by
  apply Prod.ext
  · rfl
  · exact (absolute_oriented_sine z).symm.trans (abs_of_nonneg (le_of_not_gt hs))

theorem oriented_negative_sine (z : GaussianRat) (hs : orientedSine z<0) :
    rotationDataAdjoint (absoluteData z)=orientedData z := by
  apply Prod.ext
  · rfl
  · change -|z.2|=orientedSine z
    rw [← absolute_oriented_sine z,abs_of_neg hs,neg_neg]

/-- The exact same rational c^2 gives the absolute-value rotation, with no
replacement of the original finite data by its ancestral ideal packet. -/
theorem ideal_absolute (z : GaussianRat) (hz : z.1^2+z.2^2=1) :
    idealRotation (numerator z) (denominator z)=realRotation (absoluteData z) := by
  have hr : (numerator z:ℝ)/(denominator z:ℝ)=(z.1:ℝ)^2 := by
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_pow] using
      congrArg (fun q : ℚ => (q:ℝ)) (probability_ratio z)
  have hn : (z.1:ℝ)^2+(z.2:ℝ)^2=1 := by exact_mod_cast hz
  have hs : 1-(z.1:ℝ)^2=(z.2:ℝ)^2 := by linarith
  rw [idealRotation,hr,hs,Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,realRotation_eq_plane]
  congr 1 <;> simp only [absoluteData,Rat.cast_abs]

/-- Proof-side physical controlled matrix. This reference is never read by
any finite constructor below; its full controlled action is proved next. -/
noncomputable def controlledMatrix {N : ℕ} (c t : Fin N) (U : Matrix Bool Bool ℂ) :
    Matrix (Reg N) (Reg N) ℂ :=
  reflectionProgramMatrix (multiKnownPairSteps c t (knownQubitAnglesOfUnitary U))

theorem controlledMatrix_unitary {N : ℕ} (c t : Fin N) (hct : c≠t) (U : Matrix Bool Bool ℂ) :
    controlledMatrix c t U ∈ Matrix.unitaryGroup (Reg N) ℂ :=
  reflectionProgramMatrix_unitary _ (multiKnownPairSteps_legal c t hct _)

theorem controlledMatrix_action {N : ℕ} (c t : Fin N) (hct : c≠t)
    (U : Matrix Bool Bool ℂ) (hU : U ∈ Matrix.unitaryGroup Bool ℂ)
    (x : Reg N) (φ : Qatlib.Foundations.PureStateMath.QState Bool) :
    ApplyGate (controlledMatrix c t U) (multiWireState t x φ)=
      multiWireState t x (ApplyGate (if x c then U else 1) φ) := by
  have h := multiKnownPairSteps_action c t hct (knownQubitAnglesOfUnitary U) x φ
  simpa only [run_reflectionCompile,controlledMatrix,
    (knownQubitEuler_explicit_angles_cover_unitaries U hU).1] using h

private theorem ket_column {H : Type*} [Fintype H] [DecidableEq H]
    (M : Matrix H H ℂ) (i j : H) : ApplyGate M (Qatlib.Foundations.PureStateMath.Ket j) i=M i j := by
  simp [ApplyGate,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

private theorem fiber_ext {N : ℕ} (t : Fin N)
    (M H : Matrix (Reg N) (Reg N) ℂ)
    (h : ∀ x φ,ApplyGate M (multiWireState t x φ)=ApplyGate H (multiWireState t x φ)) : M=H := by
  ext i j
  have hh := congrFun (h j (Qatlib.Foundations.PureStateMath.Ket (j t))) i
  simpa only [multiWireState_ket,ket_column] using hh

/-- Explicit every-entry formula; this reference is exactly controlled-U on
the actual c,t wires, including every off-diagonal/spectator entry. -/
theorem controlledMatrix_entry {N : ℕ} (c t : Fin N) (hct : c≠t)
    (U : Matrix Bool Bool ℂ) (hU : U ∈ Matrix.unitaryGroup Bool ℂ) (x y : Reg N) :
    controlledMatrix c t U x y=
      if y c then wireGate N t U x y else (1 : Matrix (Reg N) (Reg N) ℂ) x y := by
  have h := controlledMatrix_action c t hct U hU y (Qatlib.Foundations.PureStateMath.Ket (y t))
  cases hy : y c
  · simp only [hy,Bool.false_eq_true,if_false,applyGate_one,multiWireState_ket] at h ⊢
    have hx := congrFun h x
    rw [ket_column] at hx
    simpa only [Qatlib.Foundations.PureStateMath.Ket,Matrix.one_apply] using hx
  · simp only [hy,if_true] at h ⊢
    rw [← multiWireState_single,multiWireState_ket] at h
    simpa only [ket_column] using congrFun h x

private theorem adjoint_unitary {H : Type*} [Fintype H] [DecidableEq H]
    (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) :
    Uᴴ ∈ Matrix.unitaryGroup H ℂ := by
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]
  simpa [Matrix.star_eq_conjTranspose] using hU.2

private theorem negative_unitary {H : Type*} [Fintype H] [DecidableEq H]
    (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) :
    -U ∈ Matrix.unitaryGroup H ℂ := by
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_neg, neg_mul_neg] using hU.1

private theorem adjoint_fiber_action {N : ℕ} (c t : Fin N)
    (U : Matrix Bool Bool ℂ) (M : Matrix (Reg N) (Reg N) ℂ)
    (hU : U ∈ Matrix.unitaryGroup Bool ℂ) (hM : M ∈ Matrix.unitaryGroup (Reg N) ℂ)
    (hact : ∀ x φ,ApplyGate M (multiWireState t x φ)=
      multiWireState t x (ApplyGate (if x c then U else 1) φ))
    (x : Reg N) (φ : Qatlib.Foundations.PureStateMath.QState Bool) :
    ApplyGate Mᴴ (multiWireState t x φ)=
      multiWireState t x (ApplyGate (if x c then Uᴴ else 1) φ) := by
  have h := hact x (ApplyGate (if x c then Uᴴ else 1) φ)
  have hc : ApplyGate (if x c then U else 1)
      (ApplyGate (if x c then Uᴴ else 1) φ)=φ := by
    cases x c <;> simp only [Bool.false_eq_true,if_false,if_true,← applyGate_mul,applyGate_one]
    rw [show U*Uᴴ=1 from hU.2,applyGate_one]
  rw [hc] at h
  rw [← h,← applyGate_mul,show Mᴴ*M=1 from hM.1,applyGate_one]

theorem controlledMatrix_adjoint {N : ℕ} (c t : Fin N) (hct : c≠t)
    (U : Matrix Bool Bool ℂ) (hU : U ∈ Matrix.unitaryGroup Bool ℂ) :
    controlledMatrix c t Uᴴ=(controlledMatrix c t U)ᴴ := by
  apply fiber_ext t
  intro x φ
  rw [controlledMatrix_action c t hct Uᴴ (adjoint_unitary U hU),
    adjoint_fiber_action c t U _ hU (controlledMatrix_unitary c t hct U)
      (controlledMatrix_action c t hct U hU)]

theorem controlledMatrix_negative {N : ℕ} (c t : Fin N) (hct : c≠t)
    (U : Matrix Bool Bool ℂ) (hU : U ∈ Matrix.unitaryGroup Bool ℂ) :
    wireGate N c PauliZ*controlledMatrix c t U=controlledMatrix c t (-U) := by
  apply fiber_ext t
  intro x φ
  rw [applyGate_mul,controlledMatrix_action c t hct U hU,
    controlledMatrix_action c t hct (-U) (negative_unitary U hU)]
  rw [PauliZ,multiWireState_phase c t hct]
  cases hx : x c
  · simp only [Bool.false_eq_true,if_false,one_smul]
  · simp only [if_true,ApplyGate,Matrix.neg_mulVec,← multiWireState_smul]
    simp

/-- The actual finite four-tag packet word. -/
def baseWord {N : ℕ} (c t : Fin N) (z : GaussianRat) (b : ℕ) : List (Instruction N) :=
  centralInstructions c t (numerator z) (denominator z) b

/-- Invert the very same packet word, rather than round the sine again. -/
def orientedWord {N : ℕ} (c t : Fin N) (z : GaussianRat) (b : ℕ) : List (Instruction N) :=
  if orientedSine z<0 then wordAdjoint (baseWord c t z b) else baseWord c t z b

/-- Exact paid Z on the external control; Frozen T is diag(1,exp(i*pi/4)). -/
def signWord {N : ℕ} (c : Fin N) : List (Instruction N) := [.t c,.t c,.t c,.t c]

/-- All inputs are finite. No semantic matrix or angle extraction is called. -/
def word {N : ℕ} (c t : Fin N) (z : GaussianRat) (b : ℕ) : List (Instruction N) :=
  orientedWord c t z b ++ if z.1<0 then signWord c else []

noncomputable def wordMatrix {N : ℕ} (w : List (Instruction N)) :
    Matrix (Reg N) (Reg N) ℂ := reflectionProgramMatrix (w.map interpret)

private theorem wordMatrix_append {N : ℕ} (u v : List (Instruction N)) :
    wordMatrix (u++v)=wordMatrix v*wordMatrix u := by
  simp only [wordMatrix,List.map_append,reflectionProgramMatrix_append]

private theorem wordMatrix_adjoint {N : ℕ} (w : List (Instruction N))
    (hw : reflectionLegal (w.map interpret)) : wordMatrix (wordAdjoint w)=(wordMatrix w)ᴴ := by
  simp only [wordMatrix,interpret_wordAdjoint,reflectionAdjoint_matrix _ hw]

theorem baseWord_length {N : ℕ} (c t : Fin N) (z : GaussianRat) (b : ℕ) :
    (baseWord c t z b).length=4 := by
  simp only [baseWord,centralInstructions,List.length_map,controlledInstructions_length]

theorem orientedWord_length {N : ℕ} (c t : Fin N) (z : GaussianRat) (b : ℕ) :
    (orientedWord c t z b).length=4 := by
  unfold orientedWord
  split <;> simp only [wordAdjoint_length,baseWord_length]

theorem word_length {N : ℕ} (c t : Fin N) (z : GaussianRat) (b : ℕ) :
    (word c t z b).length=4+(if z.1<0 then 4 else 0) := by
  simp only [word,List.length_append,orientedWord_length]
  split <;> rfl

theorem word_length_le {N : ℕ} (c t : Fin N) (z : GaussianRat) (b : ℕ) :
    (word c t z b).length≤8 := by
  rw [word_length]
  split <;> omega

theorem baseWord_legal {N : ℕ} (c t : Fin N) (hct : c≠t) (z : GaussianRat) (b : ℕ) :
    reflectionLegal ((baseWord c t z b).map interpret) := by
  rw [baseWord,interpret_centralInstructions]
  exact controlledSteps_legal c t hct _ _ _

theorem orientedWord_legal {N : ℕ} (c t : Fin N) (hct : c≠t) (z : GaussianRat) (b : ℕ) :
    reflectionLegal ((orientedWord c t z b).map interpret) := by
  unfold orientedWord
  split
  · rw [interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (baseWord_legal c t hct z b)
  · exact baseWord_legal c t hct z b

theorem signWord_legal {N : ℕ} (c : Fin N) : reflectionLegal ((signWord c).map interpret) := by
  intro g hg
  have he : g=Sum.inl (c,tGate) := by simpa [signWord,interpret] using hg
  subst g
  exact tGate_mem_unitary

theorem word_legal {N : ℕ} (c t : Fin N) (hct : c≠t) (z : GaussianRat) (b : ℕ) :
    reflectionLegal ((word c t z b).map interpret) := by
  intro g hg
  simp only [word,List.map_append,List.mem_append] at hg
  rcases hg with hg | hg
  · exact orientedWord_legal c t hct z b g hg
  · by_cases hc : z.1<0
    · simp only [if_pos hc] at hg
      exact signWord_legal c g hg
    · simp only [if_neg hc,List.map_nil,List.not_mem_nil] at hg

theorem word_unitary {N : ℕ} (c t : Fin N) (hct : c≠t) (z : GaussianRat) (b : ℕ) :
    wordMatrix (word c t z b) ∈ Matrix.unitaryGroup (Reg N) ℂ :=
  reflectionProgramMatrix_unitary _ (word_legal c t hct z b)

theorem word_resources {N : ℕ} (c t : Fin N) (hct : c≠t) (z : GaussianRat) (b : ℕ) :
    reflectionLegal ((word c t z b).map interpret) ∧
      QueryCount (reflectionCompile ((word c t z b).map interpret))=0 ∧
      GateCount (reflectionCompile ((word c t z b).map interpret))≤8 := by
  refine ⟨word_legal c t hct z b,queryCount_reflectionCompile _,?_⟩
  rw [gateCount_reflectionCompile,List.length_map]
  exact word_length_le c t z b

private theorem t_four : tGate*tGate*tGate*tGate=PauliZ := by
  rw [tGate,Rz,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal,PauliZ]
  congr 1
  funext a
  cases a
  · simp
  · simp only [if_true]
    rw [← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
    have hh : ((((Real.pi/4:ℝ):ℂ)*Complex.I+((Real.pi/4:ℝ):ℂ)*Complex.I)+
        ((Real.pi/4:ℝ):ℂ)*Complex.I)+((Real.pi/4:ℝ):ℂ)*Complex.I=
        (Real.pi:ℂ)*Complex.I := by push_cast; ring
    rw [hh,Complex.exp_pi_mul_I]

theorem signWord_matrix {N : ℕ} (c : Fin N) : wordMatrix (signWord c)=wireGate N c PauliZ := by
  simp only [wordMatrix,signWord,List.map_cons,List.map_nil,interpret,
    reflectionProgramMatrix,reflectionGateMatrix,Matrix.one_mul]
  simp only [wireGate_mul]
  rw [t_four]

theorem baseWord_error {N : ℕ} (c t : Fin N) (hct : c≠t) (z : GaussianRat) (b : ℕ)
    (hz : z.1^2+z.2^2=1) :
    ‖wordMatrix (baseWord c t z b)-controlledMatrix c t (realRotation (absoluteData z))‖≤4/(2:ℝ)^b := by
  have he := controlledSteps_error c t hct (numerator z) (denominator z) b
    (denominator_pos z) (numerator_le_denominator z hz)
  unfold referenceControlledSteps at he
  rw [ideal_absolute z hz] at he
  simpa only [wordMatrix,baseWord,interpret_centralInstructions,
    referenceControlledSteps,controlledMatrix] using he

theorem orientedWord_error {N : ℕ} (c t : Fin N) (hct : c≠t) (z : GaussianRat) (b : ℕ)
    (hz : z.1^2+z.2^2=1) :
    ‖wordMatrix (orientedWord c t z b)-controlledMatrix c t (realRotation (orientedData z))‖≤4/(2:ℝ)^b := by
  by_cases hs : orientedSine z<0
  · rw [orientedWord,if_pos hs,wordMatrix_adjoint _ (baseWord_legal c t hct z b)]
    rw [← oriented_negative_sine z hs,realRotation_dataAdjoint,
      controlledMatrix_adjoint c t hct _ (realRotation_unitary _ (absolute_norm z hz)),
      ← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose]
    exact baseWord_error c t hct z b hz
  · rw [orientedWord,if_neg hs,← oriented_positive_sine z hs]
    exact baseWord_error c t hct z b hz

/-- Full physical operator approximation to controlled(realRotation z),
including c=-1,s=0. Every spectator coordinate may be dirty or entangled. -/
theorem word_error {N : ℕ} (c t : Fin N) (hct : c≠t) (z : GaussianRat) (b : ℕ)
    (hz : z.1^2+z.2^2=1) :
    ‖wordMatrix (word c t z b)-controlledMatrix c t (realRotation z)‖≤4/(2:ℝ)^b := by
  by_cases hc : z.1<0
  · have hu := realRotation_unitary (orientedData z) (oriented_norm z hz)
    have hr : -realRotation (orientedData z)=realRotation z := by rw [oriented_negative z hc,neg_neg]
    have hs : controlledMatrix c t (realRotation z)=
        wireGate N c PauliZ*controlledMatrix c t (realRotation (orientedData z)) := by
      rw [controlledMatrix_negative c t hct _ hu,hr]
    rw [word,if_pos hc,wordMatrix_append,signWord_matrix,hs,← Matrix.mul_sub]
    exact ((norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _)
        (l2_norm_unitary_le_one (wireGate_unitary N c PauliZ pauliZ_unitary)))).trans
      (orientedWord_error c t hct z b hz)
  · have ht : realRotation z=realRotation (orientedData z) :=
      congrArg realRotation (oriented_nonnegative z hc).symm
    rw [word,if_neg hc,List.append_nil,ht]
    exact orientedWord_error c t hct z b hz

/-- The requested comparison target has the literal full controlled-U entry
formula; the theorem does not accept a caller-controlled implementation law. -/
theorem target_entry {N : ℕ} (c t : Fin N) (hct : c≠t) (z : GaussianRat)
    (hz : z.1^2+z.2^2=1) (x y : Reg N) :
    controlledMatrix c t (realRotation z) x y=
      if y c then wireGate N t (realRotation z) x y else
        (1 : Matrix (Reg N) (Reg N) ℂ) x y :=
  controlledMatrix_entry c t hct _ (realRotation_unitary z hz) x y

/-- At the negative-identity endpoint the four paid control-phase tags are
actually present; they are not discarded as a global phase. -/
theorem minus_identity_phase_branch {N : ℕ} (c t : Fin N) (b : ℕ) :
    word c t ((-1:ℚ),0) b=orientedWord c t ((-1:ℚ),0) b++signWord c := by
  simp only [word,show (-1:ℚ)<0 by norm_num,if_pos]

private theorem halfRotation_self (A b : ℕ) : halfRotation A A b=1 := by
  have hc : (packet A A (b+1)).cNum=(packet A A (b+1)).den := by
    simp [packet]
  change realRotation (packet
    ((packet A A (b+1)).den+(packet A A (b+1)).cNum)
    (2*(packet A A (b+1)).den) (b+2)).data=1
  rw [hc,← two_mul,packet_all_left]
  ext i j
  cases i <;> cases j <;> simp [realRotation]

private theorem central_self_matrix {N : ℕ} (c t : Fin N) (hct : c≠t) (A b : ℕ) :
    wordMatrix (centralInstructions c t A A b)=1 := by
  change reflectionProgramMatrix ((centralInstructions c t A A b).map interpret)=1
  rw [interpret_centralInstructions]
  apply fiber_ext t
  intro x φ
  have h := controlledSteps_action c t hct A A b x φ
  simpa only [run_reflectionCompile,nodeRotation,halfRotation_self,Matrix.one_mul,
    ite_self,applyGate_one] using h

/-- Exact phase regression: control false is identity and control true is -I
at this endpoint, hence the actual physical word is Z on the control. -/
theorem minus_identity_matrix {N : ℕ} (c t : Fin N) (hct : c≠t) (b : ℕ) :
    wordMatrix (word c t ((-1:ℚ),0) b)=wireGate N c PauliZ := by
  have hs : orientedSine ((-1:ℚ),0)=0 := by norm_num [orientedSine]
  have hA : numerator ((-1:ℚ),0)=1 := by norm_num [numerator,probability]
  have hD : denominator ((-1:ℚ),0)=1 := by norm_num [denominator,probability]
  rw [minus_identity_phase_branch,wordMatrix_append,signWord_matrix,
    orientedWord,hs,if_neg (by norm_num : ¬(0:ℚ)<0),baseWord,hA,hD,
    central_self_matrix c t hct,Matrix.mul_one]

/-- Optional inverse to the ordinary legality lemma: finite rational norm is
derived from the actual matrix's Gram entry, not read by the constructor. -/
theorem norm_of_realRotation_unitary (z : GaussianRat)
    (hz : realRotation z ∈ Matrix.unitaryGroup Bool ℂ) : z.1^2+z.2^2=1 := by
  have hg := congrArg (fun M : Matrix Bool Bool ℂ => M false false) hz.1
  have hc : (z.1:ℂ)^2+(z.2:ℂ)^2=1 := by
    simpa only [Matrix.star_eq_conjTranspose,Matrix.mul_apply,Fintype.sum_bool,Matrix.conjTranspose_apply,
      realRotation,Bool.false_eq_true,if_false,star_ratCast,Matrix.one_apply_eq,
      if_true,pow_two,add_comm] using hg
  exact_mod_cast hc

end QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlRotation
