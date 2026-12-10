module

public import QuantumAlgorithmResearch.MultivarNorm.CompactScalarHeightData
public import QuantumAlgorithmResearch.MultivarNorm.CompactCoordinateHeight

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Original-input polynomial widths for actual metric scalar subexpressions

All prefixes of the actual stored program are bounded from the original input.
Every matrix-vector/dot-product partial sum and removal sum is covered for every
finite subset, without assuming an evaluation order or a nonzero pivot. These
are value-level bounds; charged integer bit operations remain a separate theorem.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

theorem compact_metric_pair_trace_height {r : ℕ} (G : GaussianRationalTable r) (u v : CompactMetricVector r)
    (B : ℕ) (hB : 2 ≤ B) (hG : ∀ i j : Fin r, compactGaussianHeight G[i][j] ≤ B)
    (hu : ∀ i : Fin r, compactGaussianHeight u[i] ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B) :
    (∀ i j : Fin r, compactGaussianHeight (G[i][j]*v[j]) ≤ B^(compactMetricPairHeightExponent r)) ∧
    (∀ i : Fin r, ∀ S : Finset (Fin r), compactGaussianHeight (∑ j ∈ S, G[i][j]*v[j]) ≤ B^(compactMetricPairHeightExponent r)) ∧
    (∀ i : Fin r, compactGaussianHeight (star u[i]*(∑ j : Fin r, G[i][j]*v[j])) ≤ B^(compactMetricPairHeightExponent r)) ∧
    (∀ S : Finset (Fin r), compactGaussianHeight (∑ i ∈ S, star u[i]*(∑ j : Fin r, G[i][j]*v[j])) ≤ B^(compactMetricPairHeightExponent r)) := by
  have h20 : 2 ≤ B^20 := hB.trans (compact_gaussian_base_le_pow B 20 hB (by omega))
  have ht (i j : Fin r) : compactGaussianHeight (G[i][j]*v[j]) ≤ B^20 := compact_gaussian_mul_height _ _ B hB (hG i j) (hv j)
  have hr (i : Fin r) (S : Finset (Fin r)) :
      compactGaussianHeight (∑ j ∈ S, G[i][j]*v[j]) ≤ B^(120*(r+1)) := by
    have hh := compact_gaussian_finset_sum_height (fun j : Fin r => G[i][j]*v[j]) S (B^20) h20 (ht i)
    simpa only [Fintype.card_fin,← pow_mul,show 20*(6*(r+1))=120*(r+1) by ring] using hh
  have h120 : B ≤ B^(120*(r+1)) := compact_gaussian_base_le_pow B _ hB (by omega)
  have hm (i : Fin r) : compactGaussianHeight (star u[i]*(∑ j : Fin r, G[i][j]*v[j])) ≤ B^(2400*(r+1)) := by
    have hh := compact_gaussian_mul_height _ _ (B^(120*(r+1))) (hB.trans h120)
      (by rw [compact_gaussian_star_height]; exact (hu i).trans h120) (by simpa using hr i Finset.univ)
    simpa only [← pow_mul,show 120*(r+1)*20=2400*(r+1) by ring,
      Fin.getElem_fin] using hh
  have hs (S : Finset (Fin r)) :
      compactGaussianHeight (∑ i ∈ S, star u[i]*(∑ j : Fin r, G[i][j]*v[j])) ≤ B^(compactMetricPairHeightExponent r) := by
    have hh := compact_gaussian_finset_sum_height _ S (B^(2400*(r+1)))
      (hB.trans (compact_gaussian_base_le_pow B _ hB (by omega))) hm
    simpa only [Fintype.card_fin,← pow_mul,compactMetricPairHeightExponent,
      show 2400*(r+1)*(6*(r+1))=14400*(r+1)^2 by ring] using hh
  refine ⟨?_,?_,?_,hs⟩
  · intro i j
    exact (ht i j).trans (Nat.pow_le_pow_right (by omega) (by unfold compactMetricPairHeightExponent; nlinarith [Nat.one_le_pow 2 (r+1) (by omega)]))
  · intro i S
    exact (hr i S).trans (Nat.pow_le_pow_right (by omega) (by unfold compactMetricPairHeightExponent; nlinarith [Nat.one_le_pow 2 (r+1) (by omega)]))
  · intro i
    exact (hm i).trans (Nat.pow_le_pow_right (by omega) (by unfold compactMetricPairHeightExponent; nlinarith [Nat.one_le_pow 2 (r+1) (by omega)]))

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped ComplexOrder

private theorem compact_scalar_property_lift {r : ℕ} (G : GaussianRationalTable r) (u v : CompactMetricVector r)
    (P Q : GaussianRational → Prop) (h : ∀ z, P z → Q z)
    (hp : CompactMetricPairScalarProperty G u v P) : CompactMetricPairScalarProperty G u v Q := by
  exact ⟨fun i => h _ (hp.1 i),fun i j => h _ (hp.2.1 i j),
    fun i S => h _ (hp.2.2.1 i S),fun i => h _ (hp.2.2.2.1 i),fun S => h _ (hp.2.2.2.2 S)⟩

private theorem compact_scalar_pair_property {r : ℕ} (G : GaussianRationalTable r) (u v : CompactMetricVector r)
    (B : ℕ) (hB : 2 ≤ B) (hG : ∀ i j : Fin r, compactGaussianHeight G[i][j] ≤ B)
    (hu : ∀ i : Fin r, compactGaussianHeight u[i] ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B) :
    CompactMetricPairScalarProperty G u v (fun z => compactGaussianHeight z ≤ B^(compactMetricPairHeightExponent r)) := by
  refine ⟨?_,compact_metric_pair_trace_height G u v B hB hG hu hv⟩
  intro i
  rw [compact_gaussian_star_height]
  exact (hu i).trans (compact_gaussian_base_le_pow B _ hB (by unfold compactMetricPairHeightExponent; nlinarith [Nat.one_le_pow 2 (r+1) (by omega)]))

private theorem compact_scalar_pair_value {r : ℕ} (G : GaussianRationalTable r) (u v : CompactMetricVector r)
    (H : ℕ) (hp : CompactMetricPairScalarProperty G u v (fun z => compactGaussianHeight z ≤ H)) :
    compactGaussianHeight (compactMetricPair G u v) ≤ H := by
  simpa [compactMetricPair,Matrix.mulVec,dotProduct,gaussianRationalTableMatrix] using hp.2.2.2.2 Finset.univ

/-- All actual prefix scalar temporaries and summation subsets have polynomial bit widths. -/
theorem compact_metric_scalar_height :
∀ (r c : ℕ) (G : GaussianRationalTable r) (xs : Vector (CompactMetricVector r) c) (B : ℕ),
  2 ≤ B → (compactTailDecode G).PosSemidef →
  (∀ i j : Fin r, compactGaussianHeight G[i][j] ≤ B) →
  (∀ i : Fin c, ∀ j : Fin r, compactGaussianHeight xs[i][j] ≤ B) →
  ∀ (n : ℕ), n ≤ c → ∀ (v : CompactMetricVector r),
  (∀ j : Fin r, compactGaussianHeight v[j] ≤ B) →
  let us := compactMetricOrthogonalRun G xs n
  let ratios := fun i : Fin n => compactMetricPair G us[i] v/compactMetricPair G us[i] us[i]
  (∀ i : Fin n,
    CompactMetricPairScalarProperty G us[i] v (CompactMetricScalarBound r c B) ∧
    CompactMetricPairScalarProperty G us[i] us[i] (CompactMetricScalarBound r c B)) ∧
  (∀ i : Fin n, CompactMetricScalarBound r c B (ratios i)) ∧
  (∀ i : Fin n, ∀ j : Fin r, CompactMetricScalarBound r c B (ratios i*us[i][j])) ∧
  (∀ j : Fin r, ∀ S : Finset (Fin n), CompactMetricScalarBound r c B (∑ i ∈ S, ratios i*us[i][j])) ∧
  (∀ j : Fin r, CompactMetricScalarBound r c B (compactMetricRemove G us v)[j]) := by
  intro r c G xs B hB hG hGB hxB n hn v hvB
  dsimp only
  let us := compactMetricOrthogonalRun G xs n
  let L := B^(40*(r+c+2)^3)
  let V := L^(compactMetricPairHeightExponent r)
  let E := 25920*(c+1)
  have hBL : B ≤ L := compact_gaussian_base_le_pow B _ hB (by nlinarith [Nat.one_le_pow 3 (r+c+2) (by omega)])
  have hL : 2 ≤ L := hB.trans hBL
  have hLV : L ≤ V := compact_gaussian_base_le_pow L _ hL (by
    unfold compactMetricPairHeightExponent
    nlinarith [Nat.one_le_pow 2 (r+1) (by omega)])
  have hV : 2 ≤ V := hL.trans hLV
  have hE : 1 ≤ E := by dsimp [E]; omega
  have hu (i : Fin n) (j : Fin r) : compactGaussianHeight us[i][j] ≤ L := by
    dsimp only [us]
    rw [← compact_metric_original_prefix_get G xs hn i]
    exact compact_metric_column_height G xs B hB hG hGB hxB (i.castLE hn) j
  have hp (i : Fin n) :
      CompactMetricPairScalarProperty G us[i] v (fun z => compactGaussianHeight z ≤ V) ∧
      CompactMetricPairScalarProperty G us[i] us[i] (fun z => compactGaussianHeight z ≤ V) :=
    ⟨compact_scalar_pair_property G us[i] v L hL (fun i j => (hGB i j).trans hBL) (hu i) (fun j => (hvB j).trans hBL),
     compact_scalar_pair_property G us[i] us[i] L hL (fun i j => (hGB i j).trans hBL) (hu i) (hu i)⟩
  let ratios := fun i : Fin n => compactMetricPair G us[i] v/compactMetricPair G us[i] us[i]
  have hrat (i : Fin n) : compactGaussianHeight (ratios i) ≤ V^12 :=
    compact_gaussian_div_height _ _ V hV (compact_scalar_pair_value G _ _ V (hp i).1) (compact_scalar_pair_value G _ _ V (hp i).2)
  have hV12 : V ≤ V^12 := compact_gaussian_base_le_pow V _ hV (by omega)
  have hterm (i : Fin n) (j : Fin r) : compactGaussianHeight (ratios i*us[i][j]) ≤ V^240 := by
    have hh := compact_gaussian_mul_height _ _ (V^12) (hV.trans hV12) (hrat i) ((hu i j).trans (hLV.trans hV12))
    exact hh.trans_eq (pow_mul V 12 20).symm
  have hsum (j : Fin r) (S : Finset (Fin n)) :
      compactGaussianHeight (∑ i ∈ S, ratios i*us[i][j]) ≤ V^(1440*(n+1)) := by
    have hh := compact_gaussian_finset_sum_height _ S (V^240)
      (hV.trans (compact_gaussian_base_le_pow V _ hV (by omega))) (fun i => hterm i j)
    simpa only [Fintype.card_fin,← pow_mul,show 240*(6*(n+1))=1440*(n+1) by ring] using hh
  have hout (j : Fin r) : compactGaussianHeight (compactMetricRemove G us v)[j] ≤ V^E := by
    have hVE : V ≤ V^(1440*(n+1)) := compact_gaussian_base_le_pow V _ hV (by omega)
    have hh := compact_gaussian_sub_height v[j] (∑ i : Fin n, ratios i*us[i][j]) (V^(1440*(n+1)))
      (hV.trans hVE) ((hvB j).trans (hBL.trans (hLV.trans hVE))) (by simpa using hsum j Finset.univ)
    have he : 1440*(n+1)*18 ≤ E := by dsimp [E]; omega
    have hb : compactGaussianHeight (v[j]-∑ i : Fin n, ratios i*us[i][j]) ≤ V^E := hh.trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) he)
    simpa only [compactMetricRemove,Fin.getElem_fin,Vector.getElem_ofFn,ratios] using hb
  have hcap : V^E=compactMetricScalarHeightCap r c B := by
    simp only [V,L,E,compactMetricScalarHeightCap,compactMetricScalarHeightExponent,← pow_mul]
  have liftH (z : GaussianRational) (hz : compactGaussianHeight z ≤ V^E) : CompactMetricScalarBound r c B z := by
    rw [hcap] at hz
    exact ⟨hz,compact_gaussian_height_width _ B _ hz⟩
  have liftV (z : GaussianRational) (hz : compactGaussianHeight z ≤ V) : CompactMetricScalarBound r c B z :=
    liftH z (hz.trans (compact_gaussian_base_le_pow V E hV hE))
  refine ⟨?_,?_,?_,?_,fun j => liftH _ (hout j)⟩
  · intro i
    exact ⟨compact_scalar_property_lift G _ _ _ _ liftV (hp i).1,compact_scalar_property_lift G _ _ _ _ liftV (hp i).2⟩
  · intro i
    exact liftH _ ((hrat i).trans (Nat.pow_le_pow_right (by omega) (by dsimp [E]; omega)))
  · intro i j
    exact liftH _ ((hterm i j).trans (Nat.pow_le_pow_right (by omega) (by dsimp [E]; omega)))
  · intro j S
    exact liftH _ ((hsum j S).trans (Nat.pow_le_pow_right (by omega) (by dsimp [E]; omega)))

end QuantumAlgorithmResearch.MultivarNorm
