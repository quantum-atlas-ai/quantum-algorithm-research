import QuantumAlgorithmResearch.CouplingWarmStart.BasisLoading
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.ReferenceError.MixturePaths

open QuantumAlgorithmResearch.CouplingWarmStart Matrix
open scoped BigOperators Kronecker ComplexOrder
set_option autoImplicit false
namespace CouplingWarmStartBasisLoadingRegression

/-- Physical wire labels are direct: an asymmetric source bitstring must
not be silently interpreted through the opposite integer bit order. -/
theorem asymmetric_literal_word : hcBasisLoadWord (![true,false,false] : Reg 3)=[.x 0] := by decide

theorem ascending_literal_word : hcBasisLoadWord (![true,false,true] : Reg 3)=[.x 0,.x 2] := by decide

theorem empty_register_word : hcBasisLoadWord (ZeroStr 0)=[] := rfl

private theorem literal_X_basis {n : ℕ} (w : Fin n) (x : Reg n) :
    Run (1 : Matrix (Reg n) (Reg n) ℂ) (finiteCodeCircuit n [.x w.val]) (Qatlib.Foundations.PureStateMath.Ket x)=
      Qatlib.Foundations.PureStateMath.Ket (Function.update x w (!(x w))) := by
  simp only [finiteCodeCircuit,List.map_cons,List.map_nil,finiteCodeMatrix,
    dite_eq_left w.isLt,run_gate,run_nil]
  rw [applyGate_wireGate_ket]
  cases hw : x w <;> simp [PauliX,permMatrix]

/-- Loading X words are unitaries, not resets. The zero-input requirement in
the preparation theorem is necessary; a dirty input is XOR-ed instead. -/
theorem dirty_input_xor :
    finiteCodeWordMatrix 3 (hcBasisLoadWord (![true,false,true] : Reg 3)) *ᵥ
      Qatlib.Foundations.PureStateMath.Ket (![true,true,false] : Reg 3)=Qatlib.Foundations.PureStateMath.Ket (![false,true,true] : Reg 3) := by
  change ApplyGate (finiteCodeWordMatrix 3 (hcBasisLoadWord (![true,false,true] : Reg 3)))
    (Qatlib.Foundations.PureStateMath.Ket (![true,true,false] : Reg 3))=_
  rw [ascending_literal_word,← finite_phase_word_run]
  change Run 1 (finiteCodeCircuit 3 [.x 2])
    (Run 1 (finiteCodeCircuit 3 [.x 0]) (Qatlib.Foundations.PureStateMath.Ket (![true,true,false] : Reg 3)))=_
  have h0 (z : Reg 3) :
      Run (1 : Matrix (Reg 3) (Reg 3) ℂ) (finiteCodeCircuit 3 [.x 0]) (Qatlib.Foundations.PureStateMath.Ket z)=
        Qatlib.Foundations.PureStateMath.Ket (Function.update z (0 : Fin 3) (!(z 0))) := by
    simpa using literal_X_basis (0 : Fin 3) z
  have h2 (z : Reg 3) :
      Run (1 : Matrix (Reg 3) (Reg 3) ℂ) (finiteCodeCircuit 3 [.x 2]) (Qatlib.Foundations.PureStateMath.Ket z)=
        Qatlib.Foundations.PureStateMath.Ket (Function.update z (2 : Fin 3) (!(z 2))) := by
    simpa using literal_X_basis (2 : Fin 3) z
  rw [h0,h2]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- All raw initialized coordinates, including n=0, have exact phase and no
assumed output-state or loading-error certificate. -/
theorem actual_zero_load {n : ℕ} (x : Reg n) :
    Run (1 : Matrix (Reg n) (Reg n) ℂ) (finiteCodeCircuit n (hcBasisLoadWord x))
      (Qatlib.Foundations.PureStateMath.Ket (ZeroStr n))=Qatlib.Foundations.PureStateMath.Ket x := by
  rw [finite_phase_word_run]
  exact hcBasisLoadWord_zero x

/-- Forgetting the entire classical record means ordinary partial trace of
the diagonal classical-control operator, not a coherent sum of amplitudes. -/
theorem ordinary_record_discard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w)
    (hn : 0<n) (a d h r : ℕ) :
    Matrix.traceLeft (Matrix.of (fun (p q : HCConfig G × Reg n) =>
      if p.1=q.1 then
        ((hcListPreheatLaw G Ls hmem hn a d h r p.1).toReal : ℂ)*
          (finiteCodeWordMatrix n (hcBasisLoadWord p.1.val)*outerProduct (Qatlib.Foundations.PureStateMath.Ket (ZeroStr n))*
            (finiteCodeWordMatrix n (hcBasisLoadWord p.1.val))ᴴ) p.2 q.2
      else 0))=hcListLoadedDensity G Ls hmem hn a d h r := by
  ext x y
  simp [Matrix.traceLeft,hcListLoadedDensity,Matrix.sum_apply,Matrix.smul_apply]

/-- The implementation's actual n-bit classical record is ordinarily
traced out in full, including configurations with different random histories. -/
theorem raw_actual_record_discard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w)
    (hn : 0<n) (a d h r : ℕ) :
    Matrix.traceLeft
      (∑ x : HCConfig G, ((hcListPreheatLaw G Ls hmem hn a d h r x).toReal : ℂ) •
        (outerProduct (Qatlib.Foundations.PureStateMath.Ket x.val) ⊗ₖ
          (finiteCodeWordMatrix n (hcBasisLoadWord x.val)*outerProduct (Qatlib.Foundations.PureStateMath.Ket (ZeroStr n))*
            (finiteCodeWordMatrix n (hcBasisLoadWord x.val))ᴴ)))=
      hcListLoadedDensity G Ls hmem hn a d h r := by
  exact hcListLoadingRecord_discard G Ls hmem hn a d h r

/-- Costs belong to the very word tested above; scanning the classical
bitstring and preparing the clean bank remain separate obligations. -/
theorem actual_load_counts {n : ℕ} (x : Reg n) :
    QueryCount (finiteCodeCircuit n (hcBasisLoadWord x))=0 ∧
      GateCount (finiteCodeCircuit n (hcBasisLoadWord x))≤n := hcBasisLoadWord_counts x

/-- Every actual preheat distribution loads a diagonal density. A loader
that prepares the coherent square-root superposition fails this consumer. -/
theorem actual_loaded_offdiagonal_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w)
    (hn : 0<n) (a d h r : ℕ) (x y : Reg n) (hxy : x≠y) :
    hcListLoadedDensity G Ls hmem hn a d h r x y=0 := by
  classical
  simp only [hcListLoadedDensity]
  simp_rw [hcBasisLoadWord_density]
  simp only [Matrix.sum_apply,Matrix.smul_apply,outerProduct,Qatlib.Foundations.PureStateMath.Ket,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hx : x=z.val
  · have hy : y≠z.val := by intro hy; exact hxy (hx.trans hy.symm)
    simp [hx,hy]
  · simp [hx]

/-- Literal nondegenerate n=1 coin example: loading its classical law
creates no false/true coherence. The independent classical tests establish
that the true branch has mass 1/8, so this is not a deterministic-law artifact. -/
theorem singleton_loaded_offdiagonal :
    hcListLoadedDensity (⊥ : SimpleGraph (Fin 1)) (fun _ => [])
      (by simp) (by decide) 1 5 3 1 (![false] : Reg 1) (![true] : Reg 1)=0 := by
  apply actual_loaded_offdiagonal_zero
  intro he
  have he0 := congrFun he 0
  contradiction

/-- The complete actual preheat, native X loading and native factory/graph
controller, with integer schedule written literally and no eta-load input. -/
theorem raw_actual_loaded_controller {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v w,w∈Ls v ↔ G.Adj v w)
    (Δ u v epsNum epsDen : ℕ) (hdeg : ∀ w,G.degree w≤Δ)
    (hn : 0<n) (hu : 0<u) (hv : 0<v) (hslack : Δ*u<u+v)
    (hnum : 0<epsNum) (hden : 0<epsDen) :
    let k := ((n*(u+v)) ⌈/⌉ (u+v-Δ*u))*Nat.clog 2 ((4*n*epsDen) ⌈/⌉ epsNum)
    let h := max 3 (Nat.clog 2 ((32*k*epsDen) ⌈/⌉ epsNum))
    Matrix.traceNorm ((hcFullRun
      (fun _ => hcNativeFiniteQuantumChannel G hn Ls hmem u v h (by omega)) k).map
      (∑ x : HCConfig G,
        ((((hcListPreheatRun G Ls hmem hn u (u+v) h k).map Prod.fst) x).toReal : ℂ) •
          (finiteCodeWordMatrix n (hcBasisLoadWord x.val)*outerProduct (Qatlib.Foundations.PureStateMath.Ket (ZeroStr n))*
            (finiteCodeWordMatrix n (hcBasisLoadWord x.val))ᴴ))-
      outerProduct (hcRegisterQsample G ((u : ℝ)/v)))/2≤21*((epsNum : ℝ)/epsDen)/32 := by
  exact hcNativeListLoadedController_integer_budget G e Ls hmem Δ u v epsNum epsDen
    hdeg hn hu hv hslack hnum hden

end CouplingWarmStartBasisLoadingRegression
