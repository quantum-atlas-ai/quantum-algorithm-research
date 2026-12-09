import QuantumAlgorithmResearch.CouplingWarmStart.ClassicalExecution
import Qatlib.Concepts.MixedInstrument.Contraction.ChannelHelpers
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.PauliClifford.ExactRank.MatrixTensor
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.InstrumentCore.PovmBridge
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Paid basis loading of the actual list preheat. Conditional X words act on
explicitly initialized zero wires; the classical output record is then forgotten.
No stationary-amplitude table or independent-set numbering is executed. -/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators Kronecker ComplexOrder
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Ascending X on exactly the occupied wires of a classical bit string. -/
def hcBasisLoadWord {n : ℕ} (x : Reg n) : List FiniteGateCode :=
  ((List.finRange n).filter x).map (fun i => .x i.val)

private theorem load_wire_product {n : ℕ} (w : Fin n) (U : Matrix Bool Bool ℂ) :
    wireGate n w U=pauliProductDensity (fun i => if i=w then relabelGate boolEquivFin2 U else 1) := by
  ext x y
  simp [wireGate,tensorPauliWireGate,tensorPauliProduct,relabelGate,
    Matrix.reindex_apply,Matrix.submatrix_apply]

private theorem load_Xword_product {n : ℕ} (ws : List (Fin n)) (hws : ws.Nodup) :
    finiteCodeWordMatrix n (ws.map (fun w => FiniteGateCode.x w.val))=
      pauliProductDensity (fun i => if i∈ws then relabelGate boolEquivFin2 PauliX else 1) := by
  induction ws with
  | nil => simp [finiteCodeWordMatrix,pauliProductDensity_one]
  | cons w ws ih =>
    obtain ⟨hw,hnd⟩ := List.nodup_cons.mp hws
    simp only [List.map_cons,finite_phase_word_cons,finiteCodeMatrix,dif_pos w.isLt,ih hnd]
    rw [load_wire_product,pauliProductDensity_mul]
    congr 1
    funext i
    by_cases hi : i=w
    · subst i
      simp [hw]
    · simp [hi]

theorem hcBasisLoadWord_legal {n : ℕ} (x : Reg n) :
    finiteWordLegal n (hcBasisLoadWord x)=true := by
  simp [hcBasisLoadWord,finiteWordLegal,finiteCodeLegal]

theorem hcBasisLoadWord_counts {n : ℕ} (x : Reg n) :
    QueryCount (finiteCodeCircuit n (hcBasisLoadWord x))=0 ∧
      GateCount (finiteCodeCircuit n (hcBasisLoadWord x))≤n := by
  rw [(finiteCodeCircuit_counts _ _).1,(finiteCodeCircuit_counts _ _).2]
  constructor
  · rfl
  · simpa only [hcBasisLoadWord,List.length_map,List.length_finRange] using
      List.length_filter_le x (List.finRange n)

/-- The initialized zero input is explicit. This is the action of the actual
X tag list, including all relative amplitudes, not a supplied ket result. -/
theorem hcBasisLoadWord_zero {n : ℕ} (x : Reg n) :
    finiteCodeWordMatrix n (hcBasisLoadWord x) *ᵥ Qatlib.Foundations.PureStateMath.Ket (ZeroStr n)=Qatlib.Foundations.PureStateMath.Ket x := by
  rw [hcBasisLoadWord,load_Xword_product _ ((List.nodup_finRange n).filter x)]
  ext y
  simp only [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  change (∏ i : Fin n,
    (if i∈(List.finRange n).filter x then relabelGate boolEquivFin2 PauliX else (1 : Operator 2))
      (boolEquivFin2 (y i)) (boolEquivFin2 false)) = _
  have he (i : Fin n) :
      (if i∈(List.finRange n).filter x then relabelGate boolEquivFin2 PauliX else (1 : Operator 2))
        (boolEquivFin2 (y i)) (boolEquivFin2 false) = if y i=x i then 1 else 0 := by
    simp only [List.mem_filter,List.mem_finRange,true_and]
    cases hx : x i <;> cases hy : y i <;>
      simp [relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,
        PauliX,permMatrix,boolEquivFin2]
  simp_rw [he]
  rw [Fintype.prod_boole]
  congr 1
  exact propext funext_iff.symm

theorem hcBasisLoadWord_density {n : ℕ} (x : Reg n) :
    let U := finiteCodeWordMatrix n (hcBasisLoadWord x)
    U * outerProduct (Qatlib.Foundations.PureStateMath.Ket (ZeroStr n)) * Uᴴ=outerProduct (Qatlib.Foundations.PureStateMath.Ket x) := by
  dsimp only
  rw [Qatlib.Concepts.InstrumentCore.PovmBridge.conjugate_outerProduct,hcBasisLoadWord_zero]

/-- Execute each sampled classical bit string's actual X word on fresh zero
wires, then forget the entire classical record and its random-bit ledger. -/
noncomputable def hcListLoadedDensity {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w)
    (hn : 0<n) (a d h r : ℕ) : Matrix (Reg n) (Reg n) ℂ :=
  ∑ x : HCConfig G, ((hcListPreheatLaw G Ls hmem hn a d h r x).toReal : ℂ) •
    (finiteCodeWordMatrix n (hcBasisLoadWord x.val) * outerProduct (Qatlib.Foundations.PureStateMath.Ket (ZeroStr n)) *
      (finiteCodeWordMatrix n (hcBasisLoadWord x.val))ᴴ)

/-- The classical n-bit record is kept as the first register. Each sampled
branch executes its actual X word on the second, initially zero register.
The finite sum denotes the branch mixture, not an enumeration algorithm. -/
noncomputable def hcListLoadingRecord {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w)
    (hn : 0<n) (a d h r : ℕ) : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ :=
  ∑ x : HCConfig G, ((hcListPreheatLaw G Ls hmem hn a d h r x).toReal : ℂ) •
    (outerProduct (Qatlib.Foundations.PureStateMath.Ket x.val) ⊗ₖ
      (finiteCodeWordMatrix n (hcBasisLoadWord x.val) * outerProduct (Qatlib.Foundations.PureStateMath.Ket (ZeroStr n)) *
        (finiteCodeWordMatrix n (hcBasisLoadWord x.val))ᴴ))

/-- Ordinary trace over every classical record, without conditioning on a
particular state or random-bit history. Thus no spurious loading coherence. -/
theorem hcListLoadingRecord_discard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w)
    (hn : 0<n) (a d h r : ℕ) :
    Matrix.traceLeft (hcListLoadingRecord G Ls hmem hn a d h r)=
      hcListLoadedDensity G Ls hmem hn a d h r := by
  ext p q
  simp only [hcListLoadingRecord,hcListLoadedDensity,Matrix.traceLeft,
    Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,Matrix.kroneckerMap_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [outerProduct,Qatlib.Foundations.PureStateMath.Ket]

private theorem load_embed_diagonal {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (μ : Fin N → ℝ) :
    hcEmbed G e (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal μ)=∑ i : Fin N, (μ i : ℂ) • outerProduct (Qatlib.Foundations.PureStateMath.Ket (e i).val) := by
  ext x y
  have hj (i : Fin N) : (hcCodeJ G e * Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal μ) x i=hcCodeJ G e x i*(μ i : ℂ) :=
    Matrix.mul_diagonal (fun i => (μ i : ℂ)) (hcCodeJ G e) x i
  change (∑ i, (hcCodeJ G e * Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal μ) x i * star (hcCodeJ G e y i))=_
  simp_rw [hj]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [hcCodeJ,Matrix.submatrix_apply,Matrix.one_apply,outerProduct,Qatlib.Foundations.PureStateMath.Ket]
  split_ifs <;> simp_all

/-- The actual list preheat and actual loading program produce exactly the
old prepared density. The numbering e is used only to identify the source. -/
theorem hcListLoadedDensity_eq {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (Ls : Fin n → List (Fin n))
    (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w) (hn : 0<n) (a d h r : ℕ) :
    hcListLoadedDensity G Ls hmem hn a d h r=hcFinitePreparedDensity G e hn a d h r := by
  simp only [hcListLoadedDensity,hcBasisLoadWord_density,hcFinitePreparedDensity]
  rw [load_embed_diagonal,← e.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [hcListPreheatLaw_eq_classical G e Ls hmem hn a d h r i]

/-- Full native graph/factory execution now starts with the actual list
preheat and actual X-word loading. There is no loading-error certificate.
Classical host/address and full initialization/reset/discard costs are separate. -/
theorem hcNativeListLoadedController_integer_budget {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w)
    (Δ u v epsNum epsDen : ℕ) (hdeg : ∀ w,G.degree w≤Δ)
    (hn : 0<n) (hu : 0<u) (hv : 0<v) (hslack : Δ*u<u+v)
    (hnum : 0<epsNum) (hden : 0<epsDen) :
    let k := hcIntegerStages n Δ u v epsNum epsDen
    let h := hcIntegerPrecision n Δ u v epsNum epsDen
    Matrix.traceNorm ((hcFullRun
      (fun _ => hcNativeFiniteQuantumChannel G hn Ls hmem u v h (by omega)) k).map
      (hcListLoadedDensity G Ls hmem hn u (u+v) h k)-
      outerProduct (hcRegisterQsample G ((u : ℝ)/v)))/2≤21*((epsNum : ℝ)/epsDen)/32 := by
  dsimp only
  rw [hcListLoadedDensity_eq G e]
  simp_rw [hcNativeFiniteQuantumChannel_eq]
  exact hcFiniteController_prepared_output G e Δ u v epsNum epsDen hdeg hn hu hv hslack hnum hden

end QuantumAlgorithmResearch.CouplingWarmStart
