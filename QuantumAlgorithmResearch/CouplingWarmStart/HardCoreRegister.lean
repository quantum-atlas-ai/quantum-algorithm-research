import QuantumAlgorithmResearch.CouplingWarmStart.HardCoreModel
import Qatlib.Concepts.TensorRegisters.RegisterModel.TensorRegisters
import QuantumInfo.ForMathlib.Isometry
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelHelpers
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TensorRegisters.RegisterModel

/-!
# The full n-bit conditional SWAP and the actual legal-subspace embedding

Frozen contract `SW-HC-REGISTER`: the physical basis is `Reg n × Fin 2`,
including illegal bit strings. If the selected vertex is free, swap its bit
with the environment; otherwise leave the entire pair unchanged. In particular,
a blocked illegal configuration with an occupied selected vertex is NOT cleared.
This actual full-space permutation is proved involutive and unitary.

The legal embedding is the coordinate injection `Subtype.val`, not a ranking
oracle. Its environment lift is `J ⊗ I`. The explicit preparation followed by
the full conditional SWAP intertwines with the already-proved local dilation,
for every environment vector, without a normalization or channel-equality
assumption. The final partial-trace diagram holds for every complex matrix,
including cross-coherences. It consumes the existing general theorem
`Qatlib.Concepts.TensorRegisters.RegisterModel.traceRight_local_kraus`.

These are full-register matrix semantics. No elementary gate word, adjacency-
list traversal cost, rotation compiler, random-bit budget, or state-enumeration
algorithm is claimed by this module.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace QuantumAlgorithmResearch.CouplingWarmStart

open Matrix
open scoped BigOperators Kronecker ComplexOrder

variable {n : ℕ}

/-- Append a known environment vector to the actual n-bit register. -/
def hcFullPrepare (q : Fin 2 → ℂ) : Matrix (Reg n × Fin 2) (Reg n) ℂ :=
  fun u x => if u.1 = x then q u.2 else 0

/-- Normalization is needed for isometry, not for the intertwining identity below. -/
theorem hcFullPrepare_isometry (q : Fin 2 → ℂ) (hq : Qatlib.Foundations.PureStateMath.Normalized q) :
    (hcFullPrepare (n := n) q).Isometry := by
  have hinner : (∑ b, star (q b) * q b) = (1 : ℂ) := by
    simpa only [Qatlib.Foundations.PureStateMath.Inner, dotProduct, Pi.star_apply] using (normalized_iff_inner_self q).mp hq
  change (hcFullPrepare q)ᴴ * hcFullPrepare q = 1
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · by_cases hxy : x = y
    · subst y
      simpa only [hcFullPrepare, ↓reduceIte, Matrix.one_apply, if_true] using hinner
    · simp [hcFullPrepare, hxy]
  · intro z _ hzx
    simp [hcFullPrepare, hzx]
  · simp

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The actual full-space swap. The blocked branch is identity, even on illegal input. -/
def hcFullSwapBasis (v : Fin n) (z : Reg n × Fin 2) : Reg n × Fin 2 :=
  if hcFree G v z.1 then
    (Function.update z.1 v (boolEquivFin2.symm z.2), boolEquivFin2 (z.1 v))
  else z

/-- No legality hypothesis may be added: illegal blocked inputs also remain unchanged. -/
theorem hcFullSwapBasis_of_blocked (v : Fin n) (x : Reg n) (b : Fin 2)
    (hf : ¬ hcFree G v x) : hcFullSwapBasis G v (x, b) = (x, b) := by
  simp [hcFullSwapBasis, hf]

/-- Updating the selected bit cannot change its neighborhood predicate. -/
theorem hcFullSwapBasis_involutive (v : Fin n) :
    Function.Involutive (hcFullSwapBasis G v) := by
  rintro ⟨x, b⟩
  by_cases hf : hcFree G v x
  · have hf' : hcFree G v (Function.update x v (boolEquivFin2.symm b)) :=
      (hcFree_update_iff G v x _).2 hf
    simp [hcFullSwapBasis, hf, hf']
  · simp [hcFullSwapBasis, hf]

/-- The full register's actual permutation matrix. -/
def hcFullSwap (v : Fin n) : Matrix (Reg n × Fin 2) (Reg n × Fin 2) ℂ :=
  permMatrix (hcFullSwapBasis G v)

theorem hcFullSwap_unitary (v : Fin n) :
    hcFullSwap G v ∈ Matrix.unitaryGroup (Reg n × Fin 2) ℂ :=
  permMatrix_unitary (hcFullSwapBasis_involutive G v)

/-- Direct injection of legal bit strings into all n-bit strings. -/
def hcPhysicalJ : Matrix (Reg n) (HCConfig G) ℂ :=
  (1 : Matrix (Reg n) (Reg n) ℂ).submatrix id Subtype.val

omit [DecidableRel G.Adj] in
@[simp] theorem hcPhysicalJ_apply (x : Reg n) (a : HCConfig G) :
    hcPhysicalJ G x a = if x = a.val then 1 else 0 := by
  simp [hcPhysicalJ, Matrix.one_apply]

omit [DecidableRel G.Adj] in
theorem hcPhysicalJ_isometry : (hcPhysicalJ G).Isometry :=
  Matrix.submatrix_one_id_right_isometry Subtype.val_injective

/-- The environment factor is untouched by the legal coordinate injection. -/
def hcPhysicalJenv : Matrix (Reg n × Fin 2) (HCConfig G × Fin 2) ℂ :=
  Matrix.kronecker (hcPhysicalJ G) (1 : Matrix (Fin 2) (Fin 2) ℂ)

private def hcEnvEmbed (z : HCConfig G × Fin 2) : Reg n × Fin 2 := (z.1.val, z.2)

omit [DecidableRel G.Adj] in
@[simp] private theorem hcPhysicalJenv_apply (u : Reg n × Fin 2) (z : HCConfig G × Fin 2) :
    hcPhysicalJenv G u z = if u = hcEnvEmbed G z then 1 else 0 := by
  rcases u with ⟨x, b⟩
  rcases z with ⟨a, c⟩
  by_cases hx : x = a.val <;> by_cases hb : b = c <;>
    simp [hcPhysicalJenv, hcPhysicalJ_apply, hcEnvEmbed, Prod.mk.injEq, hx, hb]

omit [DecidableRel G.Adj] in
theorem hcPhysicalJenv_isometry : (hcPhysicalJenv G).Isometry := by
  change ((hcPhysicalJ G) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ *
    ((hcPhysicalJ G) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  have hJ : (hcPhysicalJ G)ᴴ * hcPhysicalJ G = 1 := hcPhysicalJ_isometry G
  simp [hJ]

/-- Actual preparation followed by the full n-bit conditional SWAP. -/
noncomputable def hcFullDilation (v : Fin n) (q : Fin 2 → ℂ) : Matrix (Reg n × Fin 2) (Reg n) ℂ :=
  hcFullSwap G v * hcFullPrepare q

theorem hcFullDilation_isometry (v : Fin n) (q : Fin 2 → ℂ) (hq : Qatlib.Foundations.PureStateMath.Normalized q) :
    (hcFullDilation G v q).Isometry := by
  have hU : (hcFullSwap G v)ᴴ * hcFullSwap G v = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (hcFullSwap_unitary G v)
  change (hcFullSwap G v * hcFullPrepare (n := n) q)ᴴ *
    (hcFullSwap G v * hcFullPrepare (n := n) q) = 1
  rw [Matrix.conjTranspose_mul]
  calc
    (hcFullPrepare (n := n) q)ᴴ * (hcFullSwap G v)ᴴ *
        (hcFullSwap G v * hcFullPrepare (n := n) q) =
        (hcFullPrepare (n := n) q)ᴴ * ((hcFullSwap G v)ᴴ * hcFullSwap G v) *
          hcFullPrepare (n := n) q := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hU, Matrix.mul_one]; exact hcFullPrepare_isometry q hq

/-- The existing local decomposition on the legal system and the untouched environment. -/
def hcLocalEnvEquiv (v : Fin n) :
    HCConfig G × Fin 2 ≃ Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState (HCFreeContext G v) (HCBlockedContext G v) × Fin 2 :=
  Equiv.prodCongr (localSplit G v) (Equiv.refl (Fin 2))

/-- The already-proved source dilation in actual legal-configuration labels. -/
def hcLegalDilation (v : Fin n) (q : Fin 2 → ℂ) :
    Matrix (HCConfig G × Fin 2) (HCConfig G) ℂ :=
  (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapIsometry (F := HCFreeContext G v) (B := HCBlockedContext G v) q).submatrix
    (hcLocalEnvEquiv G v) (localSplit G v)

private def hcLegalSwapBasis (v : Fin n) (z : HCConfig G × Fin 2) : HCConfig G × Fin 2 :=
  (hcLocalEnvEquiv G v).symm (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapPermutation ((hcLocalEnvEquiv G v) z))

private def hcLegalSwap (v : Fin n) : Matrix (HCConfig G × Fin 2) (HCConfig G × Fin 2) ℂ :=
  permMatrix (hcLegalSwapBasis G v)

private def hcLegalPrepare (v : Fin n) (q : Fin 2 → ℂ) :
    Matrix (HCConfig G × Fin 2) (HCConfig G) ℂ :=
  (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.prepareLocalEnvironment (F := HCFreeContext G v) (B := HCBlockedContext G v) q).submatrix
    (hcLocalEnvEquiv G v) (localSplit G v)

private theorem hcLegalPrepare_apply (v : Fin n) (q : Fin 2 → ℂ)
    (z : HCConfig G × Fin 2) (a : HCConfig G) :
    hcLegalPrepare G v q z a = if z.1 = a then q z.2 else 0 := by
  simp [hcLegalPrepare, Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.prepareLocalEnvironment, hcLocalEnvEquiv]

private theorem hcLegalSwap_eq_local (v : Fin n) :
    hcLegalSwap G v =
      (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localConditionalSwap (F := HCFreeContext G v) (B := HCBlockedContext G v)).submatrix
        (hcLocalEnvEquiv G v) (hcLocalEnvEquiv G v) := by
  ext z w
  simp [hcLegalSwap, hcLegalSwapBasis, Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localConditionalSwap, permMatrix,
    Matrix.submatrix_apply, Equiv.eq_symm_apply]

/-- The raw full-space operation preserves exactly the embedded legal operation. -/
private theorem hcFullSwapBasis_embed (v : Fin n) (z : HCConfig G × Fin 2) :
    hcFullSwapBasis G v (hcEnvEmbed G z) = hcEnvEmbed G (hcLegalSwapBasis G v z) := by
  obtain ⟨⟨s, b⟩, rfl⟩ := (hcLocalEnvEquiv G v).symm.surjective z
  simp only [hcLegalSwapBasis, Equiv.apply_symm_apply]
  change hcFullSwapBasis G v (((localSplit G v).symm s).val, b) =
    (((localSplit G v).symm (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapPermutation (s, b)).1).val,
      (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapPermutation (s, b)).2)
  rcases s with ⟨z, a⟩ | z
  · have hf : hcFree G v (Function.update z.val.val v (boolEquivFin2.symm a)) :=
      (hcFree_update_iff G v z.val.val _).2 z.property.2
    simp [Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapPermutation, hcFullSwapBasis, hf]
  · simp [Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapPermutation, hcFullSwapBasis, z.property.2]

private theorem hcFullSwap_intertwine (v : Fin n) :
    hcFullSwap G v * hcPhysicalJenv G = hcPhysicalJenv G * hcLegalSwap G v := by
  ext u z
  simp [hcFullSwap, hcLegalSwap, permMatrix, Matrix.mul_apply,
    hcPhysicalJenv_apply, mul_ite, hcFullSwapBasis_embed]

private theorem hcFullPrepare_intertwine (v : Fin n) (q : Fin 2 → ℂ) :
    hcFullPrepare q * hcPhysicalJ G = hcPhysicalJenv G * hcLegalPrepare G v q := by
  ext u a
  rcases u with ⟨x, b⟩
  fin_cases b <;>
    simp [Matrix.mul_apply, hcFullPrepare, hcPhysicalJ_apply, hcPhysicalJenv_apply,
      hcEnvEmbed, hcLegalPrepare_apply, Fintype.sum_prod_type, mul_ite, ite_mul]

private theorem hcLegalSwap_mul_prepare (v : Fin n) (q : Fin 2 → ℂ) :
    hcLegalSwap G v * hcLegalPrepare G v q = hcLegalDilation G v q := by
  rw [hcLegalSwap_eq_local, hcLegalPrepare, Matrix.submatrix_mul_equiv,
    Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localConditionalSwap_mul_prepare]
  rfl

/-- Exact Stinespring intertwining for every environment vector, normalized or not. -/
theorem hcFullDilation_intertwine (v : Fin n) (q : Fin 2 → ℂ) :
    hcFullDilation G v q * hcPhysicalJ G = hcPhysicalJenv G * hcLegalDilation G v q := by
  change (hcFullSwap G v * hcFullPrepare q) * hcPhysicalJ G = _
  rw [Matrix.mul_assoc, hcFullPrepare_intertwine G v q,
    ← Matrix.mul_assoc, hcFullSwap_intertwine, Matrix.mul_assoc, hcLegalSwap_mul_prepare]

/-- The full register and the source legal subsystem have the same output on every complex matrix.
This directly consumes the existing general rectangular partial-trace theorem. -/
theorem hcFullDilation_traceRight (v : Fin n) (q : Fin 2 → ℂ)
    (A : Matrix (HCConfig G) (HCConfig G) ℂ) :
    Matrix.traceRight
      (hcFullDilation G v q * (hcPhysicalJ G * A * (hcPhysicalJ G)ᴴ) *
        (hcFullDilation G v q)ᴴ) =
      hcPhysicalJ G * Matrix.traceRight
        (hcLegalDilation G v q * A * (hcLegalDilation G v q)ᴴ) * (hcPhysicalJ G)ᴴ := by
  calc
    _ = Matrix.traceRight
        ((hcFullDilation G v q * hcPhysicalJ G) * A *
          (hcFullDilation G v q * hcPhysicalJ G)ᴴ) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Matrix.traceRight
        ((hcPhysicalJenv G * hcLegalDilation G v q) * A *
          (hcPhysicalJenv G * hcLegalDilation G v q)ᴴ) := by
      rw [hcFullDilation_intertwine]
    _ = Matrix.traceRight
        (hcPhysicalJenv G * (hcLegalDilation G v q * A * (hcLegalDilation G v q)ᴴ) *
          (hcPhysicalJenv G)ᴴ) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := Qatlib.Concepts.TensorRegisters.RegisterModel.traceRight_local_kraus (hcPhysicalJ G)
      (hcLegalDilation G v q * A * (hcLegalDilation G v q)ᴴ)

/-- Pulling back the existing local dilation commutes with discarding its unchanged environment.
The statement is independent of Gibbs weights and holds for every complex input. -/
theorem hcLegalDilation_traceRight_eq (v : Fin n) (q : Fin 2 → ℂ)
    (A : Matrix (HCConfig G) (HCConfig G) ℂ) :
    Matrix.traceRight (hcLegalDilation G v q * A * (hcLegalDilation G v q)ᴴ) =
      (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapMap q
        (A.submatrix (localSplit G v).symm (localSplit G v).symm)).submatrix
          (localSplit G v) (localSplit G v) := by
  let s := localSplit G v
  let se := hcLocalEnvEquiv G v
  let W := Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapIsometry (F := HCFreeContext G v) (B := HCBlockedContext G v) q
  let X := A.submatrix s.symm s.symm
  have hX : X.submatrix s s = A := by
    ext i j
    simp [X]
  have hprod : hcLegalDilation G v q * A * (hcLegalDilation G v q)ᴴ =
      (W * X * Wᴴ).submatrix se se := by
    change W.submatrix se s * A * (W.submatrix se s)ᴴ = _
    calc
      _ = W.submatrix se s * X.submatrix s s * Wᴴ.submatrix s se := by
        rw [hX, Matrix.conjTranspose_submatrix]
      _ = _ := by rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rw [hprod]
  change Matrix.traceRight ((W * X * Wᴴ).submatrix se se) =
    (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapMap q X).submatrix s s
  rw [Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapMap_eq_traceRight]
  rfl

end QuantumAlgorithmResearch.CouplingWarmStart
