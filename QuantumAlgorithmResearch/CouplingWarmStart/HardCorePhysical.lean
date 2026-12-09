import QuantumAlgorithmResearch.CouplingWarmStart.HardCoreRegister
import QuantumAlgorithmResearch.CouplingWarmStart.HardCoreNeighbors
import QuantumAlgorithmResearch.CouplingWarmStart.HardCoreEndpoint
import QuantumAlgorithmResearch.CouplingWarmStart.PhysicalRun
import Qatlib.Concepts.CopyEvolution.Discriminate.ControlledCopyEvolution
import Qatlib.Concepts.MixedInstrument.Contraction.ChannelHelpers
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelHelpers
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
# The source algorithm on the full n-bit physical register

The physical map is prepared, conditionally swapped and discarded on `Reg n`.
Its definition contains no enumeration of legal configurations, `equivFin`,
Gibbs probability table or partition function. Legal-coordinate embeddings are
used only to prove the source identity and transport trace distance.
The perturbation endpoint quantifies over all full-register density matrices,
so approximate loading and channel errors need not remain in the legal subspace.
The swaps here are semantic matrix operations, not certified finite gate words.
-/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators ComplexOrder
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {n N : ℕ}

noncomputable def hcFullStep (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (q : Fin 2 → ℂ) : MatrixMap (Reg n) (Reg n) ℂ :=
  traceRightRegisterLM'.comp (MatrixMap.conj (hcFullDilation G v q))

@[simp] theorem hcFullStep_apply (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (q : Fin 2 → ℂ) (A : Matrix (Reg n) (Reg n) ℂ) :
    hcFullStep G v q A = Matrix.traceRight
      (hcFullDilation G v q * A * (hcFullDilation G v q)ᴴ) := by
  simp [hcFullStep, MatrixMap.conj, traceRightRegisterLM'_apply]

theorem hcFullStep_cp (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (q : Fin 2 → ℂ) : (hcFullStep G v q).IsCompletelyPositive :=
  (MatrixMap.conj_isCompletelyPositive _).comp (CPTPMap.traceRight).cp

theorem hcFullStep_tp (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (q : Fin 2 → ℂ) (hq : Qatlib.Foundations.PureStateMath.Normalized q) :
    (hcFullStep G v q).IsTracePreserving := by
  intro A
  rw [hcFullStep_apply, Matrix.traceRight_trace, Matrix.trace_mul_cycle]
  rw [show (hcFullDilation G v q)ᴴ * hcFullDilation G v q = 1 from
    hcFullDilation_isometry G v q hq, Matrix.one_mul]

noncomputable def hcFullChannel (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (q : Fin 2 → ℂ) (hq : Qatlib.Foundations.PureStateMath.Normalized q) : CPTPMap (Reg n) (Reg n) where
  toLinearMap := hcFullStep G v q
  cp := hcFullStep_cp G v q
  TP := hcFullStep_tp G v q hq

noncomputable def hcFullAverageMap (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q : Fin 2 → ℂ) : MatrixMap (Reg n) (Reg n) ℂ :=
  (1/(n : ℂ)) • ∑ v : Fin n, hcFullStep G v q

theorem hcFullAverageMap_cp (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q : Fin 2 → ℂ) : (hcFullAverageMap G q).IsCompletelyPositive := by
  apply MatrixMap.IsCompletelyPositive.smul
    (MatrixMap.IsCompletelyPositive.finset_sum (fun v => hcFullStep_cp G v q))
  have hR : (0 : ℝ) ≤ 1/(n : ℝ) := by positivity
  have hC : (0 : ℂ) ≤ ((1/(n : ℝ) : ℝ) : ℂ) := RCLike.ofReal_nonneg.mpr hR
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast] using hC

theorem hcFullAverageMap_tp (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q : Fin 2 → ℂ) (hq : Qatlib.Foundations.PureStateMath.Normalized q) (hn : 0 < n) :
    (hcFullAverageMap G q).IsTracePreserving := by
  intro A
  simp only [hcFullAverageMap, LinearMap.smul_apply, LinearMap.sum_apply,
    Matrix.trace_smul, Matrix.trace_sum]
  simp_rw [hcFullStep_tp G _ q hq A]
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp [hnC, nsmul_eq_mul]

/-- Uniform vertex choice with actual full-register environment handling. -/
noncomputable def hcFullAverageChannel (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q : Fin 2 → ℂ) (hq : Qatlib.Foundations.PureStateMath.Normalized q) (hn : 0 < n) : CPTPMap (Reg n) (Reg n) where
  toLinearMap := hcFullAverageMap G q
  cp := hcFullAverageMap_cp G q
  TP := hcFullAverageMap_tp G q hq hn

/-- Numeric labels are used only in a proof-coordinate inclusion, never by the
physical map. This is not a state preparation instruction. -/
noncomputable def hcCodeJ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) : Matrix (Reg n) (Fin N) ℂ :=
  (1 : Matrix (Reg n) (Reg n) ℂ).submatrix id (fun i => (e i).val)

noncomputable def hcEmbed (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (A : Operator N) : Matrix (Reg n) (Reg n) ℂ :=
  hcCodeJ G e * A * (hcCodeJ G e)ᴴ

theorem hcCodeJ_isometry (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) : (hcCodeJ G e).Isometry :=
  Matrix.submatrix_one_id_right_isometry (Subtype.val_injective.comp e.injective)

theorem hcEmbed_traceNorm (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (A : Operator N) :
    Matrix.traceNorm (hcEmbed G e A) = Matrix.traceNorm A := by
  rw [hcEmbed, Matrix.traceNorm_isometry_right (u := hcCodeJ G e) (by
    ext i j
    have h := congrFun (congrFun (hcCodeJ_isometry G e) i) j
    by_cases hij : i = j <;> simpa [Matrix.one_apply, hij] using h)]
  apply Matrix.traceNorm_isometry_left
  ext i j
  have h := congrFun (congrFun (hcCodeJ_isometry G e) i) j
  by_cases hij : i = j <;> simpa [Matrix.one_apply, hij] using h

theorem hcEmbed_sub (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (A B : Operator N) :
    hcEmbed G e (A-B) = hcEmbed G e A - hcEmbed G e B := by
  simp [hcEmbed, Matrix.mul_sub, Matrix.sub_mul]

/-- Transport through inclusion does not require a density or legal-coherence premise. -/
theorem hcEmbed_halfTrace (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (A B : Operator N) :
    Matrix.traceNorm (hcEmbed G e A - hcEmbed G e B)/2 = Matrix.traceNorm (A-B)/2 := by
  rw [← hcEmbed_sub, hcEmbed_traceNorm]

/-- The desired qsample on all n-bit basis labels. Illegal configurations
have amplitude zero. This is an output specification, not a preparation oracle. -/
noncomputable def hcRegisterQsample (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (lam : ℝ) (x : Reg n) : ℂ :=
  if h : hcLegal G x then (Real.sqrt (hcGibbs G lam ⟨x,h⟩) : ℂ) else 0

private theorem hcCodeJ_mulVec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (f : Fin N → ℂ) (x : Reg n) :
    (hcCodeJ G e *ᵥ f) x = if h : hcLegal G x then f (e.symm ⟨x,h⟩) else 0 := by
  change (∑ i, (if x = (e i).val then (1 : ℂ) else 0) * f i) = _
  by_cases hx : hcLegal G x
  · rw [dif_pos hx]
    let i := e.symm ⟨x,hx⟩
    have hxi : x = (e i).val := by simp [i]
    rw [Finset.sum_eq_single i]
    · simp only [if_pos hxi, one_mul]
      rfl
    · intro j _ hji
      have hxj : x ≠ (e j).val := by
        intro h
        apply hji
        apply e.injective
        apply Subtype.ext
        exact h.symm.trans hxi
      simp [hxj]
    · simp
  · rw [dif_neg hx]
    apply Finset.sum_eq_zero
    intro i _
    have hxi : x ≠ (e i).val := by
      intro h
      apply hx
      rw [h]
      exact (e i).property
    simp [hxi]

/-- Numeric proof labels disappear from the actual full-register target. -/
theorem hcEmbed_qsample (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (lam : ℝ) :
    hcEmbed G e (qsampleMatrix (hcGibbsCode G e lam)) = outerProduct (hcRegisterQsample G lam) := by
  have hvec : hcCodeJ G e *ᵥ stationaryAmplitude (hcGibbsCode G e lam) = hcRegisterQsample G lam := by
    funext x
    rw [hcCodeJ_mulVec]
    by_cases hx : hcLegal G x <;> simp [hcRegisterQsample, hx, stationaryAmplitude, hcGibbsCode]
  rw [hcEmbed, qsampleMatrix_eq_outerProduct]
  change hcCodeJ G e * Matrix.vecMulVec _ (star _) * (hcCodeJ G e)ᴴ = _
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, hvec]
  rfl

theorem hcEmbed_trace (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (A : Operator N) :
    Matrix.trace (hcEmbed G e A) = Matrix.trace A := by
  rw [hcEmbed, Matrix.trace_mul_cycle,
    show (hcCodeJ G e)ᴴ * hcCodeJ G e = 1 from hcCodeJ_isometry G e, Matrix.one_mul]

/-- Normalization is a mathematical statement about the specified target.
The finite equivalence in this proof is not executed by the physical channel. -/
theorem hcRegisterQsample_normalized (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (lam : ℝ) (hlam : 0 < lam) : Qatlib.Foundations.PureStateMath.Normalized (hcRegisterQsample G lam) := by
  let e := (Fintype.equivFin (HCConfig G)).symm
  have hnorm := stationaryAmplitude_normalized (hcGibbsCode G e lam)
    (fun i => (hcGibbsCode_pos G e lam hlam i).le) (hcGibbsCode_sum G e lam hlam)
  have htr : Matrix.trace (outerProduct (hcRegisterQsample G lam)) = 1 := by
    rw [← hcEmbed_qsample G e lam, hcEmbed_trace, qsampleMatrix_eq_outerProduct]
    exact (outerProduct_density hnorm).2
  rw [trace_outerProduct] at htr
  exact_mod_cast htr

private theorem hcEmbed_reindex (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (M : Matrix (HCConfig G) (HCConfig G) ℂ) :
    hcEmbed G e (M.submatrix e e) = hcPhysicalJ G * M * (hcPhysicalJ G)ᴴ := by
  have hj : hcCodeJ G e = (hcPhysicalJ G).submatrix id e := rfl
  rw [hcEmbed, hj, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rfl

/-- Full-space physical execution agrees with the coherent local model on
all operators supported on the legal subspace, without a density restriction. -/
theorem hcFullStep_on_legal (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (q : Fin 2 → ℂ) (A : Matrix (HCConfig G) (HCConfig G) ℂ) :
    hcFullStep G v q (hcPhysicalJ G * A * (hcPhysicalJ G)ᴴ) =
      hcPhysicalJ G *
        (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapMap q (A.submatrix (localSplit G v).symm (localSplit G v).symm)).submatrix
          (localSplit G v) (localSplit G v) * (hcPhysicalJ G)ᴴ := by
  rw [hcFullStep_apply, hcFullDilation_traceRight, hcLegalDilation_traceRight_eq]

/-- This is the same original source map in numeric proof coordinates; the
physical map on the left itself uses neither `e` nor the Gibbs table. -/
theorem hcFullStep_source (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam) (v : Fin n) (A : Operator N) :
    hcFullStep G v (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment (hcFugacityProbability lam)) (hcEmbed G e A) =
      hcEmbed G e (couplingLift (hcGibbsCode G e lam) (hcSiteCoupling G e lam v) A) := by
  let M := A.submatrix e.symm e.symm
  have he : M.submatrix e e = A := by ext i j; simp [M]
  have hin := hcEmbed_reindex G e M
  rw [he] at hin
  rw [hin, hcFullStep_on_legal, ← hcEmbed_reindex G e]
  congr 1
  rw [hcSiteLift_eq_localSwapMap G e lam hlam v]
  rfl

theorem hcFullAverage_source (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam) (A : Operator N) :
    hcFullAverageMap G (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment (hcFugacityProbability lam)) (hcEmbed G e A) =
      hcEmbed G e (couplingLift (hcGibbsCode G e lam)
        (hcCoupling G e (hcFugacityProbability lam)) A) := by
  simp only [hcFullAverageMap, LinearMap.smul_apply, LinearMap.sum_apply,
    hcFullStep_source G e lam hlam]
  rw [hcLift_eq_site_average]
  simp [hcEmbed, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- The actual physical channel on all bit strings, including the illegal sector. -/
noncomputable def hcPhysicalChannel (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (lam : ℝ) (hlam : 0 < lam) (hn : 0 < n) : CPTPMap (Reg n) (Reg n) :=
  hcFullAverageChannel G (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment (hcFugacityProbability lam))
    (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment_normalized _ (hcFugacityProbability_pos lam hlam).le
      (hcFugacityProbability_lt_one lam hlam).le) hn

theorem hcPhysicalRun_source (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam) (hn : 0 < n)
    (m : ℕ) (A : Operator N) :
    (hcFullRun (fun _ => hcPhysicalChannel G lam hlam hn) m).map (hcEmbed G e A) =
      hcEmbed G e (couplingIterate (hcGibbsCode G e lam)
        (hcCoupling G e (hcFugacityProbability lam)) m A) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [hcFullRun_succ_apply, ih, couplingIterate_succ]
    exact hcFullAverage_source G e lam hlam _

/-- The proved graph-input bound is preserved exactly on the n-bit register. -/
theorem hcPhysical_preheat_at_budget (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam)
    (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ) (hn : 0 < n)
    (hc : 0 < 1-(Δ : ℝ)*hcFugacityProbability lam)
    (ε : ℝ) (hε : 0 < ε) :
    let k := hcStageBudget n ((1-(Δ : ℝ)*hcFugacityProbability lam)/(n : ℝ)) ε
    Matrix.traceNorm
      ((hcFullRun (fun _ => hcPhysicalChannel G lam hlam hn) k).map
        (hcEmbed G e (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal (classicalRun
          (fun _ => hcMarginal G e (hcFugacityProbability lam))
          (classicalPointMass (e.symm (hcEmpty G))) k))) -
        outerProduct (hcRegisterQsample G lam)) / 2 ≤ ε/2 := by
  dsimp only
  rw [← hcEmbed_qsample G e lam, hcPhysicalRun_source, hcEmbed_halfTrace]
  exact hc_paid_preheat_at_budget G e lam hlam Δ hdeg hn hc ε hε _

private theorem hcSourceRun_constant (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam) (hn : 0 < n)
    (t : ℕ) (A : Operator N) :
    (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.implementedRun (fun _ => hcQuantumChannel G e lam hlam hn) t).map A =
      couplingIterate (hcGibbsCode G e lam) (hcCoupling G e (hcFugacityProbability lam)) t A := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.implementedRun_succ, ih, couplingIterate_succ]; rfl

/-- Arbitrary full-register loaded states and implemented calls are allowed;
there is no hypothesis that noise preserves the legal hard-core subspace. -/
theorem hcPhysical_implemented_at_budget (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam)
    (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ) (hn : 0 < n)
    (hc : 0 < 1-(Δ : ℝ)*hcFugacityProbability lam)
    (ε : ℝ) (hε : 0 < ε)
    (S : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (hS : ∀ j, S j ∈ Matrix.colStochastic ℝ (Fin N))
    (U : ℕ → CPTPMap (Reg n) (Reg n)) (ρ : Matrix (Reg n) (Reg n) ℂ)
    (hρ : ρ.PosSemidef) (htrρ : Matrix.trace ρ = 1) (ηP ηT ηload : ℝ)
    (hclassicalStep : ∀ j < hcStageBudget n ((1-(Δ : ℝ)*hcFugacityProbability lam)/(n : ℝ)) ε,
      ∀ y : Fin N, Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV (fun i => S j i y)
        (fun i => hcMarginal G e (hcFugacityProbability lam) i y) ≤ ηP)
    (hquantumStep : ∀ j < hcStageBudget n ((1-(Δ : ℝ)*hcFugacityProbability lam)/(n : ℝ)) ε,
      ∀ X : Matrix (Reg n) (Reg n) ℂ, X.PosSemidef → Matrix.trace X = 1 →
        Matrix.traceNorm ((U j).map X - (hcPhysicalChannel G lam hlam hn).map X)/2 ≤ ηT)
    (hload : Matrix.traceNorm (ρ - hcEmbed G e (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal
      (classicalRun S (classicalPointMass (e.symm (hcEmpty G)))
        (hcStageBudget n ((1-(Δ : ℝ)*hcFugacityProbability lam)/(n : ℝ)) ε))))/2 ≤ ηload) :
    let k := hcStageBudget n ((1-(Δ : ℝ)*hcFugacityProbability lam)/(n : ℝ)) ε
    Matrix.traceNorm ((hcFullRun U k).map ρ -
      outerProduct (hcRegisterQsample G lam))/2 ≤
        ε/2 + (k : ℝ)*ηP + (k : ℝ)*ηT + ηload := by
  let k := hcStageBudget n ((1-(Δ : ℝ)*hcFugacityProbability lam)/(n : ℝ)) ε
  let μ := classicalRun S (classicalPointMass (e.symm (hcEmpty G))) k
  have hμ := classicalRun_probability S hS (classicalPointMass (e.symm (hcEmpty G)))
    (classicalPointMass_probability (e.symm (hcEmpty G))).1
    (classicalPointMass_probability (e.symm (hcEmpty G))).2 k
  have hμD : IsDensityOperator (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal μ) := Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal_density μ hμ.1 hμ.2
  have href := hc_implemented_preheat_at_budget G e lam hlam Δ hdeg hn hc ε hε
    S hS (fun _ => hcQuantumChannel G e lam hlam hn) (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal μ) hμD ηP 0 0
    hclassicalStep (by intros; simp [hcQuantumChannel, grandChannel, couplingChannel, hcCoupling])
    (by simp [μ, k])
  dsimp only at href
  rw [hcSourceRun_constant] at href
  have hrefFull : Matrix.traceNorm
      ((hcFullRun (fun _ => hcPhysicalChannel G lam hlam hn) k).map (hcEmbed G e (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal μ)) -
        hcEmbed G e (qsampleMatrix (hcGibbsCode G e lam)))/2 ≤ ε/2+(k : ℝ)*ηP := by
    rw [hcPhysicalRun_source, hcEmbed_halfTrace]
    simpa only [mul_zero, add_zero] using href
  have hσ : (hcEmbed G e (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal μ)).PosSemidef :=
    hμD.1.mul_mul_conjTranspose_same (hcCodeJ G e)
  have he := hcFullRun_loaded_error (hcPhysicalChannel G lam hlam hn) U ηT ηload
    (ε/2+(k : ℝ)*ηP) k ρ (hcEmbed G e (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal μ))
    (hcEmbed G e (qsampleMatrix (hcGibbsCode G e lam))) hρ htrρ hσ hload hquantumStep hrefFull
  simpa only [hcEmbed_qsample] using he

/-- Input-list basis specification for the full coherent swap. The Boolean
scanner is not measured on a quantum input; this specifies the permutation to
be implemented by a future clean reversible neighborhood compiler. -/
def hcListedFullSwapBasis (L : List (Fin n)) (v : Fin n) (z : Reg n × Fin 2) : Reg n × Fin 2 :=
  if (hcNeighborScan z.1 L).1 then
    (Function.update z.1 v (boolEquivFin2.symm z.2), boolEquivFin2 (z.1 v)) else z

theorem hcListedFullSwapBasis_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (L : List (Fin n)) (hmem : ∀ u, u ∈ L ↔ G.Adj v u) :
    hcListedFullSwapBasis L v = hcFullSwapBasis G v := by
  funext z
  unfold hcListedFullSwapBasis hcFullSwapBasis
  rw [hcNeighborScan_eq_free G v L hmem]
  simp only [hcFreeBit, decide_eq_true_eq]

/-- Actual full-space matrix semantics indexed by the given adjacency list.
`permMatrix` is a semantic operator, not one counted elementary gate. -/
noncomputable def hcListedFullStep (L : List (Fin n)) (v : Fin n) (q : Fin 2 → ℂ) :
    MatrixMap (Reg n) (Reg n) ℂ :=
  traceRightRegisterLM'.comp
    (MatrixMap.conj (permMatrix (hcListedFullSwapBasis L v) * hcFullPrepare (n := n) q))

theorem hcListedFullStep_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (L : List (Fin n)) (hmem : ∀ u, u ∈ L ↔ G.Adj v u)
    (q : Fin 2 → ℂ) : hcListedFullStep L v q = hcFullStep G v q := by
  unfold hcListedFullStep hcFullStep hcFullDilation hcFullSwap
  rw [hcListedFullSwapBasis_eq G v L hmem]

end QuantumAlgorithmResearch.CouplingWarmStart
