import QuantumAlgorithmResearch.CouplingWarmStart.NativeCoherentPreparation
import Qatlib.Concepts.MixedInstrument.Contraction.ChannelHelpers
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Reflection.Basic
import Qatlib.Foundations.PureStateMath.Tensor
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.InstrumentCore.PovmBridge
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib QuantumAlgorithmResearch.CouplingWarmStart Matrix
open scoped BigOperators ComplexOrder
set_option autoImplicit false
namespace QuantumAlgorithmResearchTests.CouplingWarmStartNativeCoherentPreparationRegression
abbrev edge : SimpleGraph (Fin 2) := ⊤
private def c0 : HCConfig edge := ⟨![false,false],by decide⟩
private def c1 : HCConfig edge := ⟨![true,false],by decide⟩
private def c2 : HCConfig edge := ⟨![false,true],by decide⟩
def edgeCode : Fin 3 ≃ HCConfig edge where
  toFun i := ![c0,c1,c2] i
  invFun x := if x.val 0 then 1 else if x.val 1 then 2 else 0
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    have hx : x.val 0=true → x.val 1=false := x.property 0 1 (by decide)
    apply Subtype.ext
    funext v
    fin_cases v <;> cases h0 : x.val 0 <;> cases h1 : x.val 1 <;>
      simp_all [c0,c1,c2]

private def edgeLists : Fin 2 → List (Fin 2) := ![[1],[0]]
private theorem edgeLists_mem (v a : Fin 2) : a ∈ edgeLists v ↔ edge.Adj v a := by
  fin_cases v <;> fin_cases a <;> decide
private theorem edgeLists_nodup (v : Fin 2) : (edgeLists v).Nodup := by
  fin_cases v <;> decide

private noncomputable def r : ℂ := (Real.sqrt 2 : ℂ)⁻¹

private theorem local_entry (v : Fin 2) (i j : Fin 3) :
    hcNativeCoherentLocalMatrix edge edgeCode v i j =
      if hcFree edge v (edgeCode j).val then
        Hadamard false ((edgeCode j).val v) *
          Qatlib.Foundations.PureStateMath.Ket (edgeCode.symm (hcUpdate edge v false (edgeCode j))) i +
        Hadamard true ((edgeCode j).val v) *
          Qatlib.Foundations.PureStateMath.Ket (edgeCode.symm (hcUpdate edge v true (edgeCode j))) i
      else Qatlib.Foundations.PureStateMath.Ket j i := by
  with_unfolding_all rfl

theorem literal_local_zero : hcNativeCoherentLocalMatrix edge edgeCode 0 =
    (!![r,r,0;r,-r,0;0,0,1] : Operator 3) := by
  ext i j
  rw [local_entry]
  fin_cases i <;> fin_cases j <;>
    norm_num [hcFree,edgeCode,c0,c1,c2,hcUpdate,hcRawUpdate,hcFreeBit,
      Qatlib.Foundations.PureStateMath.Ket,Hadamard,r,Fin.forall_fin_two,Fin.ext_iff]

theorem literal_local_one : hcNativeCoherentLocalMatrix edge edgeCode 1 =
    (!![r,0,r;0,1,0;r,0,-r] : Operator 3) := by
  ext i j
  rw [local_entry]
  fin_cases i <;> fin_cases j <;>
    norm_num [hcFree,edgeCode,c0,c1,c2,hcUpdate,hcRawUpdate,hcFreeBit,
      Qatlib.Foundations.PureStateMath.Ket,Hadamard,r,Fin.forall_fin_two,Fin.ext_iff]

theorem actual_chronological_word : hcNativeCoherentWord 0 edgeLists [0,1] =
    hcLocalHadamardWord (0 : Fin 2) [1] [] ++
      hcLocalHadamardWord (1 : Fin 2) [0] [] := by
  with_unfolding_all rfl

theorem unused_bank_changes_no_tag : hcNativeCoherentWord 3 edgeLists [0,1] =
    hcNativeCoherentWord 0 edgeLists [0,1] := by
  with_unfolding_all rfl

theorem degree_three_prefix :
    hcNativeCoherentLocalWord 2 (0 : Fin 4) [1,2,3] =
      hcLocalHadamardWord (0 : Fin 6) [1,2,3] [4] ∧
    (hcNativeCoherentLocalWord 2 (0 : Fin 4) [1,2,3]).length=67 := by
  constructor <;> with_unfolding_all rfl

theorem full_rectangular_word {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (w : ℕ)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v a, a ∈ Ls v ↔ G.Adj v a)
    (hnd : ∀ v, (Ls v).Nodup) (vs : List (Fin n))
    (hw : ∀ v ∈ vs, (Ls v).length-2 ≤ w) :
    finiteCodeWordMatrix (n+w) (hcNativeCoherentWord w Ls vs) * hcNativeCoherentFrame G e w =
      hcNativeCoherentFrame G e w * hcNativeCoherentMatrix G e vs :=
  hcNativeCoherentWord_intertwine G e w Ls hmem hnd vs hw

theorem actual_unitary {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (w : ℕ)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v a, a ∈ Ls v ↔ G.Adj v a)
    (hnd : ∀ v, (Ls v).Nodup) (vs : List (Fin n))
    (hw : ∀ v ∈ vs, (Ls v).length-2 ≤ w) :
    hcNativeCoherentMatrix G e vs ∈ Matrix.unitaryGroup (Fin N) ℂ :=
  hcNativeCoherentMatrix_unitary G e w Ls hmem hnd vs hw

theorem actual_outside_support {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (vs : List (Fin n)) :
    ∀ i j, hcNativeCoherentMatrix G e vs i j ≠ 0 →
      ∀ a ∉ vs.toFinset, (e i).val a=(e j).val a :=
  hcNativeCoherentMatrix_support G e vs


private theorem r_star : star r = r := by simp [r]

private theorem r_sq : r^2 = (1/2 : ℂ) := by
  dsimp [r]
  rw [inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem literal_chronological_matrix : hcNativeCoherentMatrix edge edgeCode [0,1] =
    (!![1/2,1/2,r;r,-r,0;1/2,1/2,-r] : Operator 3) := by
  simp only [hcNativeCoherentMatrix,Matrix.one_mul]
  rw [literal_local_zero,literal_local_one]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_three,Matrix.cons_val_two]
  all_goals ring_nf
  all_goals norm_num [r_sq]

theorem repeated_target_identity_still_paid : hcNativeCoherentMatrix edge edgeCode [0,0]=1 ∧
    GateCount (finiteCodeCircuit 2 (hcNativeCoherentWord 0 edgeLists [0,0]))=38 := by
  constructor
  · simp only [hcNativeCoherentMatrix,Matrix.one_mul]
    rw [literal_local_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_three,Matrix.cons_val_two]
    all_goals ring_nf
    all_goals norm_num [r_sq]
  · have he := (hcNativeCoherentWord_counts 0 edgeLists [0,0] (by simp [edgeLists])).2
    simpa [edgeLists] using he

private def imaginary02 : Operator 3 := fun i j => if i=0 ∧ j=2 then Complex.I else 0

theorem imaginary_cross_entry :
    (hcNativeCoherentMatrix edge edgeCode [0,1] * imaginary02 *
      (hcNativeCoherentMatrix edge edgeCode [0,1])ᴴ) 1 0 = Complex.I/2 := by
  rw [literal_chronological_matrix]
  norm_num [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_three,
    Matrix.cons_val_two,Matrix.conjTranspose_apply,imaginary02,map_ofNat]
  rw [show (starRingEnd ℂ) r = r from r_star]
  ring_nf
  norm_num [r_sq]
  ring

theorem compression_is_actual_product {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (w : ℕ)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v a, a ∈ Ls v ↔ G.Adj v a)
    (hnd : ∀ v, (Ls v).Nodup) (vs : List (Fin n))
    (hw : ∀ v ∈ vs, (Ls v).length-2 ≤ w) :
    (hcNativeCoherentFrame G e w)ᴴ *
      finiteCodeWordMatrix (n+w) (hcNativeCoherentWord w Ls vs) * hcNativeCoherentFrame G e w =
        hcNativeCoherentMatrix G e vs := by
  rw [Matrix.mul_assoc,hcNativeCoherentWord_intertwine G e w Ls hmem hnd vs hw,
    ← Matrix.mul_assoc,hcNativeCoherentFrame_isometry G e w,Matrix.one_mul]

theorem full_complex_conjugation {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (w : ℕ)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v a, a ∈ Ls v ↔ G.Adj v a)
    (hnd : ∀ v, (Ls v).Nodup) (vs : List (Fin n))
    (hw : ∀ v ∈ vs, (Ls v).length-2 ≤ w) (X : Operator N) :
    let W := finiteCodeWordMatrix (n+w) (hcNativeCoherentWord w Ls vs)
    let F := hcNativeCoherentFrame G e w
    let U := hcNativeCoherentMatrix G e vs
    W * (F * X * Fᴴ) * Wᴴ = F * (U * X * Uᴴ) * Fᴴ :=
  hcNativeCoherentWord_conjugation G e w Ls hmem hnd vs hw X

theorem ordinary_all_work_discard {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (w : ℕ)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v a, a ∈ Ls v ↔ G.Adj v a)
    (hnd : ∀ v, (Ls v).Nodup) (vs : List (Fin n))
    (hw : ∀ v ∈ vs, (Ls v).length-2 ≤ w) (X : Operator N) :
    let W := finiteCodeWordMatrix (n+w) (hcNativeCoherentWord w Ls vs)
    let F := hcNativeCoherentFrame G e w
    Qatlib.Concepts.TensorRegisters.RegisterModel.partitionReduce (regAppendEquiv n w) (W * (F * X * Fᴴ) * Wᴴ) =
      hcEmbed G e (hcNativeCoherentMatrix G e vs * X * (hcNativeCoherentMatrix G e vs)ᴴ) :=
  hcNativeCoherentWord_discard G e w Ls hmem hnd vs hw X

/-- This is the actual finite preheat law, not the Gibbs reference. -/
theorem actual_loading_record_and_finite_law {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (w : ℕ)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v a, a ∈ Ls v ↔ G.Adj v a)
    (hnd : ∀ v, (Ls v).Nodup) (vs : List (Fin n))
    (hw : ∀ v ∈ vs, (Ls v).length-2 ≤ w) (hn : 0 < n) (a d h r : ℕ) :
    hcNativeCoherentLoadedDensity G w Ls hmem hn a d h r vs =
      hcEmbed G e (hcNativeCoherentMatrix G e vs *
        Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal (classicalRun (fun _ => hcFiniteMarginal G e hn a d h)
          (classicalPointMass (e.symm (hcEmpty G))) r) * (hcNativeCoherentMatrix G e vs)ᴴ) :=
  hcNativeCoherentLoadedDensity_eq G e w Ls hmem hnd vs hw hn a d h r

/-- In contrast, this endpoint starts with the rotated Gibbs reference. -/
theorem actual_gibbs_reference_trace {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (w : ℕ)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v a, a ∈ Ls v ↔ G.Adj v a)
    (hnd : ∀ v, (Ls v).Nodup) (vs : List (Fin n))
    (hw : ∀ v ∈ vs, (Ls v).length-2 ≤ w) (u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hn : 0 < n) (m : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (htail : ∀ i j, survival (hcCoupling G e (hcFugacityProbability ((u : ℝ)/v))) m i j ≤ s) :
    Matrix.traceNorm (couplingIterate (hcGibbsCode G e ((u : ℝ)/v))
      (hcCoupling G e (hcFugacityProbability ((u : ℝ)/v))) m
      (hcNativeCoherentMatrix G e vs * stationaryDiagonal (hcGibbsCode G e ((u : ℝ)/v)) *
        (hcNativeCoherentMatrix G e vs)ᴴ) - qsampleMatrix (hcGibbsCode G e ((u : ℝ)/v))) / 2 ≤
      Real.sqrt ((hcCoherentWarmFactor u v vs.toFinset.card : ℝ)*s) :=
  hcNativeCoherent_trace_bound G e w Ls hmem hnd vs hw u v hu hv hn m s hs htail

private def starLists : Fin 4 → List (Fin 4) := ![[1,2,3],[0],[0],[0]]

theorem canonical_bank_sizes : hcNativeCoherentWorkSize edgeLists [0,1,0]=0 ∧
    hcNativeCoherentWorkSize starLists [0,0]=1 ∧
    hcNativeCoherentWorkSize starLists [1,2,3]=0 ∧
    hcNativeCoherentWorkSize starLists []=0 := by
  decide

theorem canonical_actual_finite_preparation {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v a, a ∈ Ls v ↔ G.Adj v a)
    (hnd : ∀ v, (Ls v).Nodup) (vs : List (Fin n)) (hn : 0 < n) (a d h r : ℕ) :
    hcNativeCoherentPreparedDensity G Ls hmem hn a d h r vs =
      hcEmbed G e (hcNativeCoherentMatrix G e vs *
        Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal (classicalRun (fun _ => hcFiniteMarginal G e hn a d h)
          (classicalPointMass (e.symm (hcEmpty G))) r) * (hcNativeCoherentMatrix G e vs)ᴴ) :=
  hcNativeCoherentPreparedDensity_eq G e Ls hmem hnd vs hn a d h r

theorem zero_preheat_empty_targets :
    hcNativeCoherentPreparedDensity edge edgeLists edgeLists_mem (by decide) 1 5 3 0 [] =
      outerProduct (Qatlib.Foundations.PureStateMath.Ket (![false,false] : Reg 2)) := by
  rw [hcNativeCoherentPreparedDensity_eq edge edgeCode edgeLists edgeLists_mem edgeLists_nodup]
  simp only [hcNativeCoherentMatrix,Matrix.one_mul,Matrix.conjTranspose_one,
    Matrix.mul_one,classicalRun_zero]
  have hi : edgeCode.symm (hcEmpty edge) = (0 : Fin 3) := rfl
  rw [hi]
  have hd : Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal (classicalPointMass (0 : Fin 3)) = outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3)) := by
    ext i j
    simp only [Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal,classicalPointMass,outerProduct,Qatlib.Foundations.PureStateMath.Ket,
      Matrix.diagonal_apply]
    split_ifs <;> simp_all
    all_goals aesop
  rw [hd]
  unfold hcEmbed
  rw [Qatlib.Concepts.InstrumentCore.PovmBridge.conjugate_outerProduct]
  have hk : hcCodeJ edge edgeCode *ᵥ Qatlib.Foundations.PureStateMath.Ket (0 : Fin 3) = Qatlib.Foundations.PureStateMath.Ket (![false,false] : Reg 2) := by
    ext x
    simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,hcCodeJ,Matrix.submatrix_apply,
      Matrix.one_apply,edgeCode,c0]
  rw [hk]

end QuantumAlgorithmResearchTests.CouplingWarmStartNativeCoherentPreparationRegression
