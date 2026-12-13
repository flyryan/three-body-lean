module

public import ThreeBody.DirectRange
public import ThreeBody.TraceLaunch

/-! # Complete range of the observed second derivative -/
@[expose] public section
noncomputable section
open Set
namespace ThreeBody.Trace
open Placement
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable (M : Masses) (x : Placement E)

def leastCurvature := 4 * leastEnergy M x + 2 * M.binding x.val

theorem leastCurvature_cont : Continuous (leastCurvature (E := E) M) :=
  (continuous_const.mul (leastEnergy_cont M)).add (continuous_const.mul (binding_cont M))

theorem curvature_range (b : E) (r : ℝ) :
    (∃ z, observed curvature M x.val b r z) ↔ leastCurvature M x ≤ r := by
  simp only [curvature_iff]
  rw [Prod.exists]
  rw [range_iff,leastCurvature]
  constructor <;> intro h <;> linarith only [h]

theorem ambiguous (b : E) {r : ℝ} (hr : r ∈ Ioo (leastCurvature M x) (2*M.binding x.val)) :
    ∃ t s V W, t < s ∧ V ≠ W ∧
      observed curvature M x.val b r (t,V) ∧ observed curvature M x.val b r (s,W) := by
  have hl := hr.1
  unfold leastCurvature at hl
  have hm : (r-2*M.binding x.val)/4 ∈ Ioo (leastEnergy M x) 0 :=
    ⟨by linarith only [hl],by linarith only [hr.2]⟩
  obtain ⟨t,s,V,W,ht,hs,hne,h₁,h₂,h₃,h₄⟩ := two_launches M x b hm
  exact ⟨t,s,V,W,ht.trans hs,hne,curvature_iff.mpr ⟨h₁,h₃⟩,curvature_iff.mpr ⟨h₂,h₄⟩⟩

end ThreeBody.Trace
