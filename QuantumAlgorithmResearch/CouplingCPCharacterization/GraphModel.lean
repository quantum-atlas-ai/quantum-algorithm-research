import QuantumAlgorithmResearch.CouplingWarmStart.HardCoreModel
import QuantumAlgorithmResearch.CouplingCPCharacterization.LocalTarget
set_option backward.isDefEq.respectTransparency false
/-! # The original coloured hard-core configuration space

Only the already published Boolean legality lemmas are reused from WARM.
The two occupied colours, source amplitudes and channel remain the CP problem's
own objects. No WARM coupling or preheating operation is substituted.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
open QuantumAlgorithmResearch.CouplingWarmStart
open LocalRecipe

abbrev SpinConfig (n : ℕ) := Fin n → Fin 3

def spinOccupied (j : Fin 3) : Bool := decide (j ≠ 2)
def colouredOccupancy {n : ℕ} (x : SpinConfig n) : Fin n → Bool := fun i => spinOccupied (x i)

def colouredLegal {n : ℕ} (G : SimpleGraph (Fin n)) (x : SpinConfig n) : Prop :=
  hcLegal G (colouredOccupancy x)

def colouredFree {n : ℕ} (G : SimpleGraph (Fin n)) (site : Fin n) (x : SpinConfig n) : Prop :=
  hcFree G site (colouredOccupancy x)

instance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : SpinConfig n) :
    Decidable (colouredLegal G x) := inferInstanceAs (Decidable (hcLegal G (colouredOccupancy x)))
instance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (site : Fin n) (x : SpinConfig n) :
    Decidable (colouredFree G site x) := inferInstanceAs (Decidable (hcFree G site (colouredOccupancy x)))

abbrev ColouredConfig {n : ℕ} (G : SimpleGraph (Fin n)) := {x : SpinConfig n // colouredLegal G x}

@[simp] theorem spinOccupied_false (j : Fin 3) : spinOccupied j = false ↔ j = 2 := by
  simp [spinOccupied]

theorem colouredFree_iff {n : ℕ} (G : SimpleGraph (Fin n)) (site : Fin n) (x : SpinConfig n) :
    colouredFree G site x ↔ ∀ j, G.Adj site j → x j = 2 := by
  simp only [colouredFree, hcFree, colouredOccupancy, spinOccupied_false]

theorem colouredOccupancy_update {n : ℕ} (x : SpinConfig n) (site : Fin n) (j : Fin 3) :
    colouredOccupancy (Function.update x site j) = Function.update (colouredOccupancy x) site (spinOccupied j) := by
  funext u
  by_cases hu : u = site <;> simp [colouredOccupancy, Function.update, hu]

theorem colouredLegal_set_of_free {n : ℕ} (G : SimpleGraph (Fin n)) (site : Fin n)
    (x : SpinConfig n) (hx : colouredLegal G x) (hf : colouredFree G site x) (j : Fin 3) :
    colouredLegal G (Function.update x site j) := by
  unfold colouredLegal
  rw [colouredOccupancy_update]
  exact hcLegal_set_of_free G site _ hx hf _

theorem colouredLegal_blocked_value {n : ℕ} (G : SimpleGraph (Fin n)) (site : Fin n)
    (x : SpinConfig n) (hx : colouredLegal G x) (hf : ¬ colouredFree G site x) : x site = 2 :=
  (spinOccupied_false _).mp (hcLegal_blocked_value G site _ hx hf)

def colourContext {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (site : Fin n) (x : SpinConfig n) : Fin 4 :=
  if colouredFree G site x then ⟨(x site).val, by have h := (x site).isLt; omega⟩ else 3

theorem colourContext_free {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (site : Fin n) (x : SpinConfig n) : contextFree (colourContext G site x) = decide (colouredFree G site x) := by
  unfold colourContext
  split_ifs <;> simp_all [contextFree, (x site).isLt]

theorem colourContext_spin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (site : Fin n) (x : ColouredConfig G) : contextSpin (colourContext G site x.val) = x.val site := by
  unfold colourContext
  split_ifs with hf
  · simp [contextSpin, (x.val site).isLt]
  · exact (colouredLegal_blocked_value G site x.val x.property hf).symm

/-- Mathematical legal output coordinate. In a blocked context only vacancy
has nonzero amplitude; the unused coordinates are totalized by the input.
This is a proof coordinate, not an extra physical branch or a free loader. -/
def colouredReplace {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (site : Fin n) (x : ColouredConfig G) (j : Fin 3) : ColouredConfig G :=
  if hf : colouredFree G site x.val then
    ⟨Function.update x.val site j, colouredLegal_set_of_free G site x.val x.property hf j⟩ else x

theorem colouredReplace_val_of_nonzero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (site : Fin n) (x : ColouredConfig G) (j : Fin 3) (r : Fin 8)
    (ha : positiveAmplitude (colourContext G site x.val) j r ≠ 0) :
    (colouredReplace G site x j).val = Function.update x.val site j := by
  by_cases hf : colouredFree G site x.val
  · simp [colouredReplace, hf]
  · have hj : j = 2 := by
      by_contra hj
      apply ha
      simp [colourContext, hf, positiveAmplitude, hj]
    subst j
    have hx := colouredLegal_blocked_value G site x.val x.property hf
    simp [colouredReplace, hf, ← hx]

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
